#!/usr/bin/env python3
"""Stage a standalone TeX file or ZIP on an unpublished Hexagon API draft."""

import argparse
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path, PurePosixPath

API_ROOT = "https://hexagonmath.org/api/v1/submissions"
TOKEN_ENV = "HEXAGON_SUBMISSION_TOKEN"
KEYCHAIN_SERVICE = "easyvibecoding.math.hexagon"
STATE_DIR = Path(__file__).resolve().parents[1] / ".hexagon" / "uploads"
MIB = 1024 * 1024
PART_SIZE = MIB


class UploadError(Exception):
    pass


class Hexagon:
    def __init__(self, token):
        self.token = token

    def request(self, path, method="GET", *, payload=None, part=None, key=None, read_result=False):
        headers = {"Accept": "application/json", "Authorization": f"Bearer {self.token}"}
        data = part
        if part is not None:
            headers["Content-Type"] = "application/octet-stream"
        elif payload is not None:
            headers["Content-Type"] = "application/json"
            data = json.dumps(payload).encode("utf-8")
        if key:
            headers["Idempotency-Key"] = key
        # Read the bearer header from stdin so it stays out of command arguments.
        # curl config files and redirects are disabled to keep it on the API host.
        command = ["curl", "-q", "--silent", "--show-error", "--proto", "=https",
                   "--max-time", "40", "--header", "@-", "--request", method,
                   "--write-out", "\n%{response_code}"]
        header_bytes = "".join(f"{name}: {value}\n" for name, value in headers.items()).encode("ascii")
        with tempfile.NamedTemporaryFile() as body:
            if data is not None:
                body.write(data)
                body.flush()
                command.extend(["--data-binary", f"@{body.name}"])
            response = subprocess.run([*command, API_ROOT + path], input=header_bytes,
                                      capture_output=True, check=False, timeout=45)
        raw, _, status = response.stdout.rpartition(b"\n")
        if response.returncode or not status.isdigit():
            raise UploadError(
                f"{method} {path or '/'} lost its response. Check the draft before retrying."
            )
        if not 200 <= int(status) < 300:
            raise UploadError(f"{method} {path or '/'} returned HTTP {int(status)}.")
        expects_json = read_result or method == "GET" or (method == "POST" and not path)
        return json_object(raw, "Hexagon response") if raw and expects_json else {}


def load_token():
    token = os.environ.get(TOKEN_ENV, "").strip()
    if not token and sys.platform == "darwin":
        result = subprocess.run(
            ["/usr/bin/security", "find-generic-password", "-a", "math-publisher",
             "-s", KEYCHAIN_SERVICE, "-w"],
            capture_output=True, text=True, check=False, timeout=20,
        )
        if result.returncode == 0:
            token = result.stdout.strip()
    if not token or not all("!" <= char <= "~" for char in token):
        raise UploadError(f"Hexagon credential unavailable. Use Keychain or inject {TOKEN_ENV}.")
    return token


def json_object(raw, label):
    try:
        value = json.loads(raw)
    except (UnicodeError, ValueError):
        raise UploadError(f"Expected a JSON object in {label}.") from None
    if not isinstance(value, dict):
        raise UploadError(f"Expected a JSON object in {label}.")
    return value


def identifier(value):
    if not isinstance(value, str) or not re.fullmatch(r"[A-Za-z0-9_-]{1,128}", value):
        raise UploadError("Expected a Hexagon draft or upload ID.")
    return value


def source_file(path, main):
    suffix = path.suffix.lower()
    if suffix == ".zip":
        entry = PurePosixPath(main or "")
        if (entry.suffix.lower() != ".tex" or entry.is_absolute()
                or ".." in entry.parts or "\\" in (main or "") or entry.parts[0] == "anc"):
            raise UploadError("For a ZIP, supply --main with the relative path to its main .tex.")
        kind, media, limit = "source-archive", "application/zip", 100 * MIB
    elif suffix == ".tex" and main is None:
        kind, media, limit = "source", "application/octet-stream", 4 * MIB
    else:
        raise UploadError("Supply a standalone .tex or a ZIP with --main.")
    if not path.is_file() or len(path.name) > 180:
        raise UploadError("Supply an existing file with a name of at most 180 characters.")
    with path.open("rb") as stream:
        contents = stream.read(limit + 1)
    if not 1 <= len(contents) <= limit:
        raise UploadError(f"The source must be nonempty and at most {limit // MIB} MiB.")
    details = {"filename": path.name, "relativePath": path.name, "contentType": media,
               "kind": kind, "sizeBytes": len(contents)}
    return details, contents


def find_upload(draft, relative_path):
    uploads = draft.get("uploads")
    if not isinstance(uploads, list):
        raise UploadError("The draft response did not contain an upload list.")
    matches = [item for item in uploads if item.get("relativePath") == relative_path]
    if len(matches) > 1:
        raise UploadError("Multiple uploads use the same path. Inspect the draft.")
    return matches[0] if matches else None


def save_state(path, state):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(state) + "\n", encoding="utf-8")
    temporary.replace(path)


def stage_upload(api, draft_id, path, main, state_dir=STATE_DIR):
    route = f"/{identifier(draft_id)}"
    details, contents = source_file(path, main)
    digest = hashlib.sha256(contents).hexdigest()
    local = state_dir / draft_id
    local.mkdir(mode=0o700, parents=True, exist_ok=True)
    path_key = hashlib.sha256(details["relativePath"].encode("utf-8")).hexdigest()
    checkpoint = local / f"{path_key}.json"

    with (local / "upload.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        draft = api.request(route)
        if draft.get("workIdentifier") or draft.get("receipt"):
            raise UploadError("This draft already has a submission receipt or record identifier.")
        upload = find_upload(draft, details["relativePath"])
        state = json_object(checkpoint.read_bytes(), "upload checkpoint") if checkpoint.exists() else {}
        if state and state.get("sha256") != digest:
            raise UploadError("The file bytes differ from the prior upload attempt for this draft path.")
        if upload is not None:
            if (upload.get("kind") != details["kind"] or
                    upload.get("expectedSizeBytes", upload.get("sizeBytes")) != len(contents)):
                raise UploadError("A different upload is already staged at that path. Inspect the draft.")
            if upload.get("sha256") and upload["sha256"] != digest:
                raise UploadError("Hexagon returned a different source checksum. Inspect the draft.")
            if not upload.get("sha256") and not state:
                raise UploadError("An upload is already staged without a local checkpoint or server checksum.")
        else:
            state = {"sha256": digest}
            save_state(checkpoint, state)
            api.request(f"{route}/uploads", "POST", payload=details)
            upload = find_upload(api.request(route), details["relativePath"])
            if upload is None:
                raise UploadError("Hexagon did not return the initialized upload on read-back.")

        upload_id = identifier(upload.get("id"))
        upload_route = f"{route}/uploads/{upload_id}"
        if upload.get("status") != "complete":
            for number, start in enumerate(range(0, len(contents), PART_SIZE), start=1):
                api.request(f"{upload_route}/parts/{number}", "PUT",
                            part=contents[start:start + PART_SIZE])
            save_state(checkpoint, {"sha256": digest, "sent_parts_for": upload_id})
            api.request(f"{upload_route}/complete", "POST")
        elif not upload.get("sha256") and state.get("sent_parts_for") != upload_id:
            raise UploadError("Hexagon has no checksum for this completed upload. Inspect the draft.")

        uploaded = find_upload(api.request(route), details["relativePath"])
        if (uploaded is None or uploaded.get("id") != upload_id
                or uploaded.get("status") != "complete" or uploaded.get("sizeBytes") != len(contents)):
            raise UploadError("Hexagon did not confirm the completed upload and byte count.")
        if uploaded.get("sha256") and uploaded["sha256"] != digest:
            raise UploadError("Hexagon returned a different checksum for the completed upload.")
        if main:
            api.request(f"{upload_route}/expand", "POST")
            api.request(f"{upload_route}/entry-point", "POST",
                        payload={"relativePath": PurePosixPath(main).as_posix()})
        return {"draftId": draft_id, "uploadId": upload_id, "status": "complete",
                "sizeBytes": len(contents), "localSha256": digest,
                "serverSha256": uploaded.get("sha256"), "main": main or path.name}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    create = commands.add_parser("create", help="create or resume a private API draft by key")
    create.add_argument("metadata", type=Path)
    create.add_argument("--idempotency-key", required=True)
    status = commands.add_parser("status", help="read a draft or its preview status")
    status.add_argument("draft")
    status.add_argument("--preview", action="store_true")
    upload = commands.add_parser("upload", help="stage or resume a source upload on a draft")
    upload.add_argument("draft")
    upload.add_argument("source", type=Path)
    upload.add_argument("--main", help="relative path of the main TeX file in a ZIP")
    args = parser.parse_args()

    try:
        api = Hexagon(load_token())
        if args.command == "create":
            if not re.fullmatch(r"[\x21-\x7e]{8,128}", args.idempotency_key):
                raise UploadError("Use an idempotency key of 8 to 128 visible ASCII characters.")
            payload = json_object(args.metadata.read_bytes(), "draft metadata")
            result = api.request("", "POST", payload=payload, key=args.idempotency_key)
            draft_id = identifier(result.get("draftId") or result.get("id"))
            answer = {"draftId": draft_id, "status": api.request(f"/{draft_id}").get("status")}
        elif args.command == "status":
            route = f"/{identifier(args.draft)}"
            if args.preview:
                answer = api.request(f"{route}/preview")
            else:
                draft = api.request(route)
                answer = {k: draft.get(k) for k in ("id", "status", "uploads", "workIdentifier")}
        else:
            answer = stage_upload(api, args.draft, args.source, args.main)
        print(json.dumps(answer, indent=2, ensure_ascii=False))
    except (UploadError, OSError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()

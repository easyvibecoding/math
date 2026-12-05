#!/usr/bin/env python3
"""Stage, publish, and verify a PDF-only Math preprint on Zenodo."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import date
from http.client import HTTPException
from pathlib import Path, PurePosixPath
from posixpath import commonpath
from urllib.error import HTTPError, URLError
from urllib.parse import quote, urlencode, urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener

REPO = "easyvibecoding/math"
RDM = "application/vnd.inveniordm.v1+json"
JSON = "application/json"
SERVICE = "easyvibecoding.math.zenodo"
ACCOUNT = "math-publisher"
OPEN = {"record": "public", "files": "public"}
PUBLISHER = "Zenodo"
RESERVED_RIGHTS = [{"title": {"en": "All rights reserved where applicable"}}]
RESERVED_RIGHTS_WITH_NOTICE = [{
    **RESERVED_RIGHTS[0],
    "description": {"en": "Copyright remains with the author. All rights reserved where applicable."},
}]
ID = re.compile(r"[1-9][0-9]*")
PDF_NAME = re.compile(r"[a-zA-Z0-9][a-zA-Z0-9_.-]*\.pdf")


class ReleaseError(Exception):
    pass


class ApiError(ReleaseError):
    def __init__(self, method, path, status):
        self.status = status
        super().__init__(f"{method} {path.split('?')[0]} returned HTTP {status}.")


class SameOriginReadRedirects(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        # Zenodo canonicalizes the latest-version read to the version ID.
        # Never repeat a write or forward credentials to another origin.
        source, target = map(urlsplit, (req.full_url, newurl))
        if (req.get_method() not in {"GET", "HEAD"}
                or source.scheme != "https" or target.scheme != source.scheme
                or source.netloc != target.netloc):
            return None
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def request(base, path, method="GET", *, accept=JSON, content_type=None, data=None, token=None):
    headers = {"Accept": accept, "User-Agent": f"Math-paper-release (https://github.com/{REPO})"}
    if content_type:
        headers["Content-Type"] = content_type
    if token:
        headers["Authorization"] = f"Bearer {token}"
    req = Request(base + path, data=data, headers=headers, method=method)
    for _ in range(3 if method in {"GET", "HEAD"} else 1):
        try:
            with build_opener(SameOriginReadRedirects()).open(req, timeout=35) as reply:
                return reply.read()
        except HTTPError as exc:
            exc.close()
            raise ApiError(method, path, exc.code) from None
        except (URLError, OSError, HTTPException):
            continue
    raise ReleaseError(
        f"{method} {path.split('?')[0]} lost its response. "
        "Inspect the existing draft or record before retrying any write."
    )


class Zenodo:
    def __init__(self, sandbox=False, token=None):
        self.base = "https://sandbox.zenodo.org" if sandbox else "https://zenodo.org"
        self.token = token
        self.doi_prefix = "10.5072" if sandbox else "10.5281"

    def json(self, path, method="GET", *, payload=None, files=False, public=False):
        media = JSON if files else RDM
        data = json.dumps(payload).encode("utf-8") if payload is not None else None
        result = request(self.base, path, method, accept=media,
                         content_type=JSON if data is not None else None, data=data,
                         token=None if public else self.token)
        return json.loads(result) if result else None

    def upload(self, path, data):
        request(self.base, path, "PUT", content_type="application/octet-stream",
                data=data, token=self.token)

    def download(self, path, *, public):
        return request(self.base, path, accept="*/*", token=None if public else self.token)


def load_token(sandbox):
    env = "ZENODO_SANDBOX_ACCESS_TOKEN" if sandbox else "ZENODO_ACCESS_TOKEN"
    token = os.environ.get(env, "").strip()
    if not token and sys.platform == "darwin":
        service = SERVICE + (".sandbox" if sandbox else "")
        result = subprocess.run(
            ["/usr/bin/security", "find-generic-password", "-a", ACCOUNT, "-s", service, "-w"],
            capture_output=True, text=True, timeout=25, check=False,
        )
        if result.returncode == 0:
            token = result.stdout.strip()
    if not token or any(char.isspace() for char in token):
        raise ReleaseError(f"Zenodo credential unavailable. Use Keychain or supply {env} securely.")
    return token


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def record_id(value):
    value = str(value)
    if not ID.fullmatch(value):
        raise ReleaseError("Expected a numeric Zenodo version or draft ID.")
    return value


def cli_id(value):
    try:
        return record_id(value)
    except ReleaseError:
        raise argparse.ArgumentTypeError("use a numeric draft or record ID") from None


def route(value):
    return f"/api/records/{record_id(value)}"


def creators_key(metadata):
    return [(entry["person_or_org"]["name"],
             sorted((item["scheme"], item["identifier"])
                    for item in entry["person_or_org"].get("identifiers", [])))
            for entry in metadata["creators"]]


def rights_key(metadata):
    return metadata.get("copyright"), metadata.get("rights") or []


class Paper:
    def __init__(self, manifest):
        if not isinstance(manifest, dict) or set(manifest) - {"commit", "pdfs", "metadata", "previous"}:
            raise ReleaseError("Expected a manifest with commit, pdfs, metadata, and optional previous.")
        self.commit = manifest["commit"]
        self.paths = manifest["pdfs"]
        self.previous = record_id(manifest["previous"]) if "previous" in manifest else None
        if not re.fullmatch(r"[a-f0-9]{40}", self.commit) or not self.paths:
            raise ReleaseError("Use a full Git commit and at least one PDF.")
        parents = set()
        for name, path in self.paths.items():
            pdf_path = PurePosixPath(path)
            parts = pdf_path.parts
            if (not PDF_NAME.fullmatch(name) or len(parts) < 3 or parts[0] != "research"
                    or ".." in parts or "\\" in path or pdf_path.as_posix() != path
                    or pdf_path.suffix != ".pdf"):
                raise ReleaseError("Use safe PDF names and canonical PDF paths under research.")
            parents.add(pdf_path.parent.as_posix())
        common = commonpath(parents)
        if len(PurePosixPath(common).parts) < 2:
            raise ReleaseError("Files must belong to the same research topic.")
        folder = quote(common, safe="/")
        self.source = f"https://github.com/{REPO}/tree/{self.commit}/{folder}"
        m = manifest["metadata"]
        required = {"title", "description", "version", "publication_date", "creators",
                    "resource_type", "copyright", "rights"}
        if set(m) != required:
            raise ReleaseError("Supply the documented metadata fields, including explicit rights.")
        copyright, rights = m["copyright"], m["rights"]
        keeps_copyright = (
            isinstance(copyright, str) and copyright.endswith("All rights reserved.") and rights == []
        )
        legacy_copyright = copyright is None or (
            isinstance(copyright, str) and copyright.endswith("All rights reserved where applicable.")
        )
        keeps_reserved_rights = (self.previous and legacy_copyright
                                 and rights in (RESERVED_RIGHTS, RESERVED_RIGHTS_WITH_NOTICE))
        if not (keeps_copyright or keeps_reserved_rights):
            raise ReleaseError("Supply the approved rights statement or preserve the prior version's rights.")
        if not all(m[k].strip() for k in ("title", "description", "version")) or not m["creators"]:
            raise ReleaseError("Supply the approved title, description, version, and creators.")
        date.fromisoformat(m["publication_date"])
        if m["resource_type"]["id"] not in {"publication-preprint", "publication-workingpaper"}:
            raise ReleaseError("This tool supports preprints and working papers.")
        for creator in m["creators"]:
            person = creator["person_or_org"]
            if person["type"] != "personal" or not person["name"].strip():
                raise ReleaseError("Supply the approved human creators using personal names.")
        if copyright is None:
            m = {key: value for key, value in m.items() if key != "copyright"}
        self.body = {"metadata": {**m, "publisher": PUBLISHER, "related_identifiers": [{
            "identifier": self.source, "scheme": "url",
            "relation_type": {"id": "issupplementedby"}, "resource_type": {"id": "software"},
        }]}, "access": OPEN, "files": {"enabled": True}}

    def fetch_pdfs(self):
        pdfs = {}
        for name, path in self.paths.items():
            blob = request("https://raw.githubusercontent.com",
                           f"/{REPO}/{self.commit}/{quote(path, safe='/')}", accept="application/pdf")
            if not blob.startswith(b"%PDF-"):
                raise ReleaseError(f"The public Git blob for {name} is not a PDF.")
            pdfs[name] = blob
        return pdfs

    def check_main(self):
        path = f"/repos/{REPO}/compare/{self.commit}...main?per_page=1"
        try:
            data = request("https://api.github.com", path)
        except ApiError as exc:
            if exc.status not in {403, 429}:
                raise
            try:
                result = subprocess.run(["gh", "api", "--hostname", "github.com", path[1:]],
                                        capture_output=True, timeout=30, check=False)
            except (OSError, subprocess.TimeoutExpired):
                raise exc from None
            if result.returncode:
                raise exc from None
            data = result.stdout
        comparison = json.loads(data)
        if comparison["merge_base_commit"]["sha"] != self.commit:
            raise ReleaseError("The source commit is not on public main.")

    def check_metadata(self, record, *, allow_missing_publisher=False):
        m, expected = record["metadata"], self.body["metadata"]
        for key in ("title", "version", "publication_date", "description"):
            if m.get(key) != expected[key]:
                raise ReleaseError(f"Zenodo metadata differs on {key}. Inspect the selected record.")
        publisher = m.get("publisher")
        if publisher != expected["publisher"] and not (allow_missing_publisher and publisher is None):
            raise ReleaseError("Zenodo metadata differs on publisher. Inspect the selected record.")
        if (m["resource_type"]["id"] != expected["resource_type"]["id"]
                or creators_key(m) != creators_key(expected) or rights_key(m) != rights_key(expected)):
            raise ReleaseError("Zenodo resource type, creators or license differ from the manifest.")
        if not any(item["identifier"] == self.source and item["scheme"] == "url"
                   and item["relation_type"]["id"] == "issupplementedby"
                   for item in m.get("related_identifiers", [])):
            raise ReleaseError("Zenodo does not link to the expected public evidence commit.")
        access = record["access"]
        if any(access.get(k) != v for k, v in OPEN.items()) or access.get("embargo", {}).get("active"):
            raise ReleaseError("Both the record and files must be public without embargo.")


def pdf_digests(pdfs):
    return {name: hashlib.sha256(data).hexdigest() for name, data in pdfs.items()}


def check_review(receipt, pdfs):
    if (receipt.get("scope") != "pdf-only" or receipt.get("verdict") != "pass"
            or receipt.get("pdf_sha256") != pdf_digests(pdfs)
            or not receipt.get("notes", "").strip()):
        raise ReleaseError("Need the independent passing PDF-only review for these exact PDF bytes.")


def listing(api, path, public):
    rows = api.json(path + "/files", files=True, public=public)["entries"]
    files = {row["key"]: row for row in rows}
    if len(files) != len(rows):
        raise ReleaseError("Zenodo returned duplicate filenames.")
    return files


def check_files(api, path, pdfs, *, public):
    files = listing(api, path, public)
    if files.keys() != pdfs.keys():
        raise ReleaseError("Zenodo file list must exactly match the PDF-only manifest.")
    for name, data in pdfs.items():
        expected_md5 = "md5:" + hashlib.md5(data, usedforsecurity=False).hexdigest()
        if (files[name].get("checksum") != expected_md5
                or api.download(f"{path}/files/{name}/content", public=public) != data):
            raise ReleaseError(f"Zenodo readback differs from the pinned PDF {name}.")


def public_record(api, identifier):
    try:
        return api.json(route(identifier), public=True)
    except ApiError as exc:
        if exc.status == 404:
            return None
        raise


def verify(api, paper, identifier, pdfs, record=None):
    path = route(identifier)
    record = api.json(path, public=True) if record is None else record
    if record_id(record["id"]) != record_id(identifier) or record["is_published"] is not True:
        raise ReleaseError("The requested version is not published.")
    paper.check_metadata(record)
    check_files(api, path, pdfs, public=True)
    doi = record["pids"]["doi"]["identifier"]
    if doi != f"{api.doi_prefix}/zenodo.{identifier}":
        raise ReleaseError("The DOI returned is not the expected version DOI.")
    return {"id": record_id(identifier), "doi": "https://doi.org/" + doi,
            "commit": paper.commit, "pdf_sha256": pdf_digests(pdfs)}


def owned_search(api, query):
    for page in range(1, 11):
        params = urlencode({"q": query, "size": 25, "page": page})
        response = api.json("/api/user/records?" + params)
        yield from response["hits"]["hits"]
        if not response.get("links", {}).get("next"):
            return
    raise ReleaseError("Too many account search results. Inspect drafts and select a specific ID.")


def stage(api, paper, pdfs, draft_id):
    metadata = paper.body["metadata"]
    prior = None
    if paper.previous:
        prior = api.json(route(paper.previous) + "/versions/latest", public=True)
        latest_id = record_id(prior["id"])
        if prior["metadata"].get("version") == metadata["version"]:
            return verify(api, paper, latest_id, pdfs, prior)
        if latest_id != paper.previous or prior["metadata"]["title"] != metadata["title"]:
            raise ReleaseError("Select the current version ID for the same paper.")
        if rights_key(prior["metadata"]) != rights_key(metadata):
            raise ReleaseError("The prior version's rights are not identical to the manifest.")
        if prior["metadata"].get("publisher") not in {None, PUBLISHER}:
            raise ReleaseError("The prior version has a different publisher. Inspect the selected record.")
    if draft_id:
        already = public_record(api, draft_id)
        if already:
            return verify(api, paper, draft_id, pdfs, already)
        path = route(draft_id) + "/draft"
        draft = api.json(path)
    else:
        query = "metadata.title:" + json.dumps(metadata["title"], ensure_ascii=False)
        matches = [row for row in owned_search(api, query)
                   if row["metadata"].get("title", "").casefold() == metadata["title"].casefold()]
        published = [row for row in matches if row["is_published"]
                     and row["metadata"].get("version") == metadata["version"]]
        if len(published) > 1:
            raise ReleaseError("Several published records match this title and version.")
        if published:
            return verify(api, paper, record_id(published[0]["id"]), pdfs)
        conflicts = [row for row in matches if not prior or not row["is_published"]
                     or row["parent"]["id"] != prior["parent"]["id"]]
        if conflicts:
            candidate = record_id(conflicts[0]["id"])
            raise ReleaseError(f"Same-title record or draft {candidate} exists. Inspect it first.")
        if prior:
            draft = api.json(route(paper.previous) + "/versions", "POST")
        else:
            draft = api.json("/api/records", "POST", payload=paper.body)
        draft_id = record_id(draft["id"])
        path = route(draft_id) + "/draft"
        print(f"Zenodo draft ID: {draft_id}", file=sys.stderr)
    if prior and draft["parent"]["id"] != prior["parent"]["id"]:
        raise ReleaseError("The selected draft belongs to another version series.")
    if draft["is_published"] or record_id(draft["id"]) != draft_id:
        raise ReleaseError("The API did not return the requested unpublished draft.")
    if prior and not draft["metadata"].get("version"):
        inherited = draft["metadata"]
        if (inherited.get("title") != metadata["title"]
                or rights_key(inherited) != rights_key(metadata) or listing(api, path, False)):
            raise ReleaseError("Inherited metadata or files need inspection before staging.")
        draft = api.json(path, "PUT", payload=paper.body)
    missing_publisher = draft["metadata"].get("publisher") is None
    paper.check_metadata(draft, allow_missing_publisher=missing_publisher)
    files = listing(api, path, False)
    if files.keys() - pdfs.keys():
        raise ReleaseError("Selected draft has extra files. Inspect the draft before changing anything.")
    for name, entry in files.items():
        if entry.get("status") == "completed" and api.download(
                f"{path}/files/{name}/content", public=False) != pdfs[name]:
            raise ReleaseError(f"Existing {name} has different bytes. Inspect the selected draft.")
    if missing_publisher:
        draft = api.json(path, "PUT", payload=paper.body)
        paper.check_metadata(draft)
    for name, data in pdfs.items():
        if name in files and files[name].get("status") == "completed":
            continue
        if name not in files:
            api.json(path + "/files", "POST", files=True, payload=[{"key": name}])
        api.upload(f"{path}/files/{name}/content", data)
        api.json(f"{path}/files/{name}/commit", "POST", files=True)
    check_files(api, path, pdfs, public=False)
    return {"draft": draft_id, "pdf_sha256": pdf_digests(pdfs)}


def publish(api, paper, draft_id, pdfs, receipt):
    already = public_record(api, draft_id)
    if already:
        return verify(api, paper, draft_id, pdfs, already)
    check_review(receipt, pdfs)
    path = route(draft_id) + "/draft"
    draft = api.json(path)
    if draft["is_published"] or record_id(draft["id"]) != draft_id:
        raise ReleaseError("The API did not return the requested unpublished draft.")
    if paper.previous:
        prior = api.json(route(paper.previous) + "/versions/latest", public=True)
        if (record_id(prior["id"]) != paper.previous or draft["parent"]["id"] != prior["parent"]["id"]
                or rights_key(prior["metadata"]) != rights_key(paper.body["metadata"])
                or prior["metadata"].get("publisher") not in {None, PUBLISHER}):
            raise ReleaseError("The prior version, publisher or rights no longer match.")
    paper.check_metadata(draft)
    check_files(api, path, pdfs, public=False)
    api.json(path + "/actions/publish", "POST")
    return verify(api, paper, draft_id, pdfs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sandbox", action="store_true", help="Use sandbox credentials and records.")
    commands = parser.add_subparsers(dest="command", required=True)
    auth = commands.add_parser("auth", help="Check token access to the account's records, read only.")
    auth.add_argument("--owned-record", type=cli_id)
    for name in ("stage", "publish", "verify"):
        commands.add_parser(name).add_argument("manifest", type=Path)
    commands.choices["stage"].add_argument("--draft", type=cli_id)
    commands.choices["publish"].add_argument("record", type=cli_id)
    commands.choices["publish"].add_argument("--review", type=Path, required=True)
    commands.choices["verify"].add_argument("record", type=cli_id)
    args = parser.parse_args()
    try:
        token = None if args.command == "verify" else load_token(args.sandbox)
        api = Zenodo(args.sandbox, token)
        if args.command == "auth":
            if args.owned_record:
                if not any(record_id(r["id"]) == args.owned_record
                           for r in owned_search(api, "id:" + args.owned_record)):
                    raise ReleaseError("The selected record was not found among this account's records.")
            else:
                api.json("/api/user/records?size=1")
            result = {"authenticated": True, "owned_record": args.owned_record, "host": api.base}
        else:
            paper = Paper(read_json(args.manifest))
            if args.command != "verify":
                paper.check_main()
            pdfs = paper.fetch_pdfs()
            if args.command == "stage":
                result = stage(api, paper, pdfs, args.draft)
            elif args.command == "publish":
                result = publish(api, paper, args.record, pdfs, read_json(args.review))
            else:
                result = verify(api, paper, args.record, pdfs)
        print(json.dumps(result, sort_keys=True))
        return 0
    except ReleaseError as exc:
        print(f"Zenodo: {exc}", file=sys.stderr)
    except (KeyError, AttributeError, TypeError, ValueError, OSError, subprocess.TimeoutExpired):
        print("Zenodo: could not read the expected manifest, review, credential, or API response.",
              file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())

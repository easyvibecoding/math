#!/usr/bin/env python3
"""Check one reviewed research integration and replay its pinned evidence."""

import argparse
from graphlib import CycleError, TopologicalSorter
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import subprocess
import sys
from time import perf_counter


ROOT = Path(__file__).resolve().parent.parent
EVIDENCE_KINDS = {"paper", "lean-local", "exact", "implementation", "review"}
ID = r"[a-z][a-z0-9-]*(?:\.[a-z][a-z0-9-]*)*"
HEX64 = r"[0-9a-f]{64}"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fields(value, keys, context):
    require(isinstance(value, dict) and set(value) == set(keys.split()),
            f"{context}: expected fields {keys}")


def read_json(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, f"duplicate JSON key: {key}")
            result[key] = value
        return result

    def invalid_number(value):
        raise ValueError(f"non-finite JSON number: {value}")

    return json.loads(data, object_pairs_hook=unique, parse_constant=invalid_number)


def words(value, context, *, allow_empty=False):
    require(isinstance(value, list) and (allow_empty or value)
            and all(isinstance(item, str) and item.strip() and "\0" not in item for item in value),
            f"{context}: expected a list of nonempty strings")
    require(len(set(value)) == len(value), f"{context}: duplicate entry")
    return value


def identifier(value, context):
    require(isinstance(value, str) and re.fullmatch(ID, value),
            f"{context}: invalid ID {value!r}")
    return value


def note(value, context):
    require(isinstance(value, str) and value.strip(), f"{context}: missing explanation")


def repo_path(path):
    require(isinstance(path, str) and path and not any(c in path for c in "\0\n\r\t\\"),
            f"invalid repository-relative path: {path!r}")
    relative = PurePosixPath(path)
    require(relative.parts and relative.as_posix() == path and not relative.is_absolute()
            and ".." not in relative.parts and not path.startswith("-"),
            f"invalid repository-relative path: {path}")
    return path


def git(root, *args):
    result = subprocess.run(["git", "--no-optional-locks", *args], cwd=root, capture_output=True)
    require(result.returncode == 0, f"git {args[0]}: {result.stderr.decode(errors='replace').strip()}")
    return result.stdout


def tree(root, revision, pins):
    # Literal pathspecs keep directory pins and individual paths unambiguous.
    records = git(root, "--literal-pathspecs", "ls-tree", "-r", "-z", revision, "--", *pins)
    result = {}
    for record in records.split(b"\0"):
        if not record:
            continue
        info, name = record.split(b"\t", 1)
        mode, kind, oid = info.decode().split()
        path = repo_path(name.decode())
        require(kind == "blob" and mode in {"100644", "100755"},
                f"unsupported baseline entry: {path} ({mode})")
        result[path] = oid
    for pin in pins:
        require(any(p == pin or p.startswith(pin + "/") for p in result),
                f"baseline pin not found: {pin}")
    return result


class Snapshot:
    """Read only repo files and compare selected bytes to one Git tree and fixture lock."""

    def __init__(self, root, lock):
        self.root = root.resolve()
        self.revision = lock["baseline"]
        require(isinstance(self.revision, str) and re.fullmatch(r"(?:[0-9a-f]{40}|[0-9a-f]{64})",
                                                                self.revision),
                "baseline must be a full Git commit ID")
        require(git(root, "cat-file", "-t", self.revision).strip() == b"commit",
                "baseline must name a commit")
        pins = [repo_path(p) for p in words(lock["baseline_paths"], "baseline paths")]
        self.blobs = tree(root, self.revision, pins)
        self.algo = "sha1" if len(self.revision) == 40 else "sha256"
        self.fixtures = lock["fixtures"]
        require(isinstance(self.fixtures, dict), "fixtures must map paths to SHA-256 values")
        for path, digest in self.fixtures.items():
            repo_path(path)
            require(path not in self.blobs and isinstance(digest, str) and re.fullmatch(HEX64, digest),
                    f"invalid or duplicate fixture pin: {path}")

    def read(self, path, *, baseline=False):
        path = repo_path(path)
        if baseline:
            require(path in self.blobs, f"not in reviewed baseline: {path}")
        else:
            require(path in self.blobs or path in self.fixtures, f"unpinned file: {path}")
        file = self.root / path
        require(file.resolve() == file and file.is_file(),
                f"version mismatch: missing or linked file: {path}")
        return file.read_bytes()

    def verify(self):
        for path, expected in self.blobs.items():
            data = self.read(path)
            digest = hashlib.new(self.algo, f"blob {len(data)}\0".encode() + data).hexdigest()
            require(digest == expected, f"version mismatch against {self.revision[:7]}: {path}")
        for path, expected in self.fixtures.items():
            require(hashlib.sha256(self.read(path)).hexdigest() == expected,
                    f"version mismatch against fixture lock: {path}")


def tex_label(source, label, context):
    require(isinstance(label, str) and re.fullmatch(r"[\w:.+-]+", label),
            f"{context}: invalid TeX label")
    require(source.count(r"\label{" + label + "}") == 1,
            f"{context}: missing or ambiguous TeX label {label}")


def statement_at(source, label):
    tex_label(source, label, "claim anchor")
    found = re.search(
        r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[[^\n]*\])?\s*"
        r"\\label\{" + re.escape(label) + r"\}(.*?)\\end\{\1\}", source, re.S)
    require(found is not None, f"claim anchor {label} must label a theorem-like environment at its start")
    return " ".join(found[2].split())


def validate_graph(manifest, lock, snap):
    reviewed = lock["dependencies"]
    require(isinstance(reviewed, dict) and reviewed, "missing locked dependency graph")
    required = set(reviewed)
    lemmas = manifest["lemmas"]
    require(isinstance(lemmas, dict), "lemmas must be keyed by ID")
    require(required <= set(lemmas), f"missing lemma(s): {', '.join(sorted(required - set(lemmas)))}")
    require(set(lemmas) <= required, f"unreviewed lemma(s): {', '.join(sorted(set(lemmas) - required))}")
    edges = {}
    for name, lemma in lemmas.items():
        identifier(name, "lemma")
        fields(lemma, "requires handoff evidence", f"lemma {name}")
        needs = set(words(lemma["requires"], f"{name} prerequisites", allow_empty=True))
        require(needs <= lemmas.keys(), f"{name}: missing lemma(s): {', '.join(sorted(needs - lemmas.keys()))}")
        edges[name] = needs
        note(lemma["handoff"], f"{name} handoff")
        refs = lemma["evidence"]
        require(isinstance(refs, list) and refs, f"{name}: missing evidence")
        kinds = set()
        for ref in refs:
            fields(ref, "kind path label coverage", f"{name} evidence")
            kind = ref["kind"]
            require(isinstance(kind, str) and kind in EVIDENCE_KINDS, f"{name}: unknown evidence kind")
            kinds.add(kind)
            note(ref["coverage"], f"{name} evidence coverage")
            path = repo_path(ref["path"])
            data = snap.read(path, baseline=True)
            if kind == "paper":
                require(path.endswith(".tex") and ref["label"] is not None,
                        f"{name}: written proof evidence needs a labeled TeX source")
            if kind == "lean-local":
                require(path.endswith(".lean"), f"{name}: expected a local Lean source")
            if ref["label"] is not None:
                tex_label(data.decode("utf-8"), ref["label"], name)
        require("paper" in kinds, f"{name}: written proof source is required for a lemma")
    try:
        tuple(TopologicalSorter(edges).static_order())
    except CycleError as error:
        raise ValueError(f"cyclic proof dependencies: {' -> '.join(error.args[1])}") from error

    for name, expected in reviewed.items():
        frozen = set(words(expected, f"{name} locked prerequisites", allow_empty=True))
        require(edges[name] == frozen, f"{name}: prerequisites differ from the locked graph")

    stages = manifest["stages"]
    require(isinstance(stages, list) and stages, "missing stage handoffs")
    ready, seen = set(), []
    for stage in stages:
        fields(stage, "id revision takes gives note", "stage")
        name = identifier(stage["id"], "stage")
        require(name not in seen, f"duplicate stage: {name}")
        seen.append(name)
        require(stage["revision"] == snap.revision, f"stage {name}: version mismatch")
        note(stage["note"], f"stage {name}")
        takes = set(words(stage["takes"], f"{name} takes", allow_empty=True))
        gives = set(words(stage["gives"], f"{name} gives"))
        require(gives <= edges.keys(), f"stage {name}: unknown lemma in gives")
        require(not gives & ready, f"stage {name}: lemma delivered twice")
        needed = set().union(*(edges[node] for node in gives)) - gives
        require(takes == needed, f"stage {name}: handoff inputs differ from lemma dependencies")
        require(takes <= ready, f"stage {name}: handoff input not yet delivered")
        ready.update(gives)
    require(ready == edges.keys(), f"undelivered lemma(s): {', '.join(sorted(edges.keys() - ready))}")

    assembly = manifest["assembly"]
    fields(assembly, "claim takes", "assembly")
    require(assembly["claim"] == lock["claim"]["id"], "assembly changes the locked claim")
    direct = set(words(assembly["takes"], "assembly inputs"))
    frozen = set(words(lock["assembly_inputs"], "locked assembly inputs"))
    require(direct == frozen, "assembly changed its locked inputs")
    require(direct <= ready, "assembly requires an undelivered lemma")
    reachable, pending = set(), list(direct)
    while pending:
        node = pending.pop()
        if node not in reachable:
            reachable.add(node)
            pending.extend(edges[node])
    require(reachable == ready,
            f"lemma(s) disconnected from assembly: {', '.join(sorted(ready - reachable))}")
    return seen


def verify_claim(manifest, lock, snap):
    anchor = lock["claim"]
    fields(anchor, "id source label limits", "claim lock")
    identifier(anchor["id"], "claim lock")
    limits = words(anchor["limits"], "claim limits")
    claim = manifest["claim"]
    fields(claim, "id statement limits", "claim")
    expected = statement_at(snap.read(anchor["source"], baseline=True).decode("utf-8"),
                            anchor["label"])
    require(claim["id"] == anchor["id"] and isinstance(claim["statement"], str)
            and " ".join(claim["statement"].split()) == expected and claim["limits"] == limits,
            "locked claim changed (ID, theorem statement or scope)")


def run_checks(acceptance, snap, full):
    checks = acceptance["checks"]
    require(isinstance(checks, dict) and any(isinstance(v, dict) and v.get("tier") == "core"
                                             for v in checks.values()), "no core acceptance checks")
    prepared = []
    for name, check in checks.items():
        identifier(name, "check")
        fields(check, "tier script args expect", name)
        require(check["tier"] in ("core", "full"), f"{name}: expected a core or full tier")
        script = repo_path(check["script"])
        require(script.endswith(".py"), f"{name}: expected a pinned Python script")
        snap.read(script, baseline=True)
        # A path is pinned. Flags are single literal tokens; no shell or string interpolation.
        args = check["args"]
        require(isinstance(args, list), f"{name}: args must be a list")
        for arg in args:
            require(isinstance(arg, str), f"{name}: expected a flag or pinned file argument")
            if not re.fullmatch(r"--[a-z][a-z0-9-]*", arg):
                snap.read(arg)
        expected = check["expect"]
        require(isinstance(expected, dict) and set(expected) in ({"file"}, {"json"}),
                f"{name}: expected one reference file or expected JSON value")
        target = (snap.read(expected["file"], baseline=True) if "file" in expected
                  else json.dumps(expected["json"], sort_keys=True))
        if full or check["tier"] == "core":
            prepared.append((name, [sys.executable, "-B", script, *args], target))
    results = []
    # The existing replays use assertions, including in their Python subprocesses.
    env = {key: value for key, value in os.environ.items()
           if key not in {"PYTHONOPTIMIZE", "PYTHONHOME", "PYTHONPATH"}}
    for name, argv, target in prepared:
        print(f"Replay {name}: {shlex.join(argv)}", file=sys.stderr, flush=True)
        start = perf_counter()
        result = subprocess.run(argv, cwd=snap.root, env=env, capture_output=True)
        require(result.returncode == 0,
                f"{name}: command exited {result.returncode}: {result.stderr.decode(errors='replace')[:4000]}")
        entry = {"id": name, "seconds": round(perf_counter() - start, 3)}
        if isinstance(target, bytes):
            require(result.stdout == target, f"{name}: stdout differs from the reviewed reference")
        else:
            actual = read_json(result.stdout)
            require(json.dumps(actual, sort_keys=True) == target,
                    f"{name}: unexpected JSON result: {actual!r}")
            entry["result"] = actual
        results.append(entry)
    return results


def integrate(root, manifest_path, lock_path, *, full=False):
    inputs = (manifest_path.read_bytes(), lock_path.read_bytes())
    manifest, lock = map(read_json, inputs)
    fields(manifest, "schema_version baseline claim lemmas stages assembly", "manifest")
    fields(lock, "schema_version baseline baseline_paths fixtures claim dependencies assembly_inputs acceptance",
           "claim lock")
    require(type(manifest["schema_version"]) is int and manifest["schema_version"] == 1
            and type(lock["schema_version"]) is int and lock["schema_version"] == 1,
            "unsupported schema version")
    require(manifest["baseline"] == lock["baseline"], "baseline version mismatch against claim lock")
    snap = Snapshot(root, lock)
    snap.verify()
    verify_claim(manifest, lock, snap)
    stages = validate_graph(manifest, lock, snap)
    acceptance = lock["acceptance"]
    fields(acceptance, "pdf review implementation checks", "acceptance")
    pdf_digest = hashlib.sha256(snap.read(acceptance["pdf"], baseline=True)).hexdigest()
    review = snap.read(acceptance["review"], baseline=True).decode("utf-8")
    declared = re.findall(r"(?m)^Final PDF SHA-256 \x60([0-9a-f]{64})\x60[.]?$", review)
    require(declared == [pdf_digest], "version mismatch: independent review does not name the pinned PDF hash")
    implementation_digest = hashlib.sha256(
        snap.read(acceptance["implementation"], baseline=True)).hexdigest()
    replays = run_checks(acceptance, snap, full)
    snap.verify()
    require(inputs == (manifest_path.read_bytes(), lock_path.read_bytes()),
            "version mismatch: manifest or claim lock changed during acceptance")
    return {"status": "PASS", "tier": "full" if full else "core",
            "baseline": snap.revision, "claim": lock["claim"]["id"], "stages": stages,
            "lemmas": len(manifest["lemmas"]), "pinned_files": len(snap.blobs) + len(snap.fixtures),
            "reviewed_pdf_sha256": pdf_digest, "implementation_sha256": implementation_digest,
            "manifest_sha256": hashlib.sha256(inputs[0]).hexdigest(),
            "claim_lock_sha256": hashlib.sha256(inputs[1]).hexdigest(),
            "checks": len(replays), "replays": replays}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--lock", type=Path, help="defaults to claim-lock.json beside MANIFEST")
    parser.add_argument("--full", action="store_true", help="include the longer pinned Python replays")
    args = parser.parse_args()
    try:
        result = integrate(ROOT, args.manifest, args.lock or args.manifest.with_name("claim-lock.json"),
                           full=args.full)
    except (ValueError, OSError) as error:
        parser.exit(1, f"Integration check failed: {error}\n")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

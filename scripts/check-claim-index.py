#!/usr/bin/env python3
"""Check the pilot's claim registry against its README anchors and Lean contracts."""

import argparse
from decimal import Decimal
from graphlib import CycleError, TopologicalSorter
import json
from pathlib import Path, PurePosixPath
import re
import shlex
import subprocess
import sys


ROOT = Path(__file__).resolve().parent.parent
INDEX = Path("research/claim-index.json")
ANCHORS = (
    "research/width-two-relu/README.md",
    "research/narrow-relu-verification/README.md",
    "research/representation-quantization/README.md",
)
LEAN_COMMAND = ("lake", "env", "lean", "-DwarningAsError=true", "research/ClaimContracts.lean")
PYTHON_COMMAND = ("python3", "-B")
# Independent replay requirements for the four evidence-backed pilot claims.
PILOT_EVIDENCE = {
    "RELU2.DOMAIN-SEPARATION": {
        (*PYTHON_COMMAND, "research/width-two-relu/check.py"),
        (*PYTHON_COMMAND, "research/width-two-relu/check_discrete.py"),
    },
    "RELU2.POLYHEDRAL": {
        (*PYTHON_COMMAND, "research/width-two-relu/check_polytope.py"),
        (*PYTHON_COMMAND, "research/width-two-relu/check_polyhedral.py"),
    },
    "QUANT.TINY-BERT": {
        (*PYTHON_COMMAND, "research/representation-quantization/check_audit.py",
         "research/representation-quantization/results.json",
         "research/representation-quantization/audit.json"),
    },
    "BRIDGE.AXIS-THRESHOLD": {
        (*PYTHON_COMMAND, "research/representation-quantization/synthetic_axis.py",
         "check", "research/representation-quantization/synthetic-certificates.json"),
    },
}
FORMAL = {"lean", "lean-and-exact"}
SCOPES = FORMAL | {"paper", "empirical"}
FIELDS = {"id", "scope", "statement", "coverage", "anchor", "source", "paper_label",
          "lean", "depends_on", "replay", "artifacts"}

CLAIM_ID = r"[A-Z][A-Z0-9-]*(?:\.[A-Z][A-Z0-9-]*)+"
LEAN_NAME = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+"
MARKER = re.compile(rf"<!-- claim: ({CLAIM_ID}) (lean-and-exact|lean|paper|empirical) -->")
CONTRACT = re.compile(rf"(?:.+?: info: )?claim-contract ({CLAIM_ID}) ({LEAN_NAME})")
USES = re.compile(rf"(?:.+?: info: )?claim-uses ({LEAN_NAME}) ({LEAN_NAME})")


def unique_object(pairs):
    fields = {}
    for key, value in pairs:
        if key in fields:
            raise ValueError(f"duplicate JSON key {key!r}")
        fields[key] = value
    return fields


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object,
                      parse_float=Decimal)


def existing_file(root, path, context):
    if not isinstance(path, str) or not path or any(c in path for c in ("\x00", "\\")):
        raise ValueError(f"{context}: expected a repository-relative file path")
    relative = PurePosixPath(path)
    if relative.is_absolute() or ".." in relative.parts or relative.as_posix() != path:
        raise ValueError(f"{context}: expected a canonical repository-relative file path, got {path!r}")
    file = (root / path).resolve()
    if not file.is_relative_to(root.resolve()) or not file.is_file():
        raise ValueError(f"{context}: missing file or file outside repository: {path}")
    return file


def read_anchors(root):
    markers = {}
    for path in ANCHORS:
        before = len(markers)
        for line_no, line in enumerate(existing_file(root, path, "claim anchor").read_text(
                encoding="utf-8").splitlines(), 1):
            line = line.strip()
            if not line.startswith("<!-- claim:"):
                continue
            match = MARKER.fullmatch(line)
            if not match:
                raise ValueError(f"{path}:{line_no}: invalid claim marker")
            claim_id, scope = match.groups()
            if claim_id in markers:
                raise ValueError(f"{path}:{line_no}: duplicate anchor for {claim_id}")
            markers[claim_id] = (path, scope)
        if before == len(markers):
            raise ValueError(f"{path}: no claim markers in the pilot anchor")
    return markers


def checked_text(value, context):
    if not isinstance(value, str) or not value.strip() or "\x00" in value:
        raise ValueError(f"{context}: expected nonempty text")
    return value


def checked_list(value, context, pattern=None):
    if not isinstance(value, list):
        raise ValueError(f"{context}: expected a list")
    for item in value:
        checked_text(item, context)
        if pattern is not None and not re.fullmatch(pattern, item):
            raise ValueError(f"{context}: invalid identifier {item!r}")
    if len(set(value)) != len(value):
        raise ValueError(f"{context}: duplicate entry")
    return value


def check_observations(root, observations, claim_id):
    context = f"{claim_id}: observations"
    if not isinstance(observations, dict) or set(observations) != {"file", "checks"}:
        raise ValueError(f"{context}: expected a file and checks")
    source = existing_file(root, observations["file"], context)
    checks = observations["checks"]
    if not isinstance(checks, list) or not checks:
        raise ValueError(f"{context}: expected at least one check")
    data = load_json(source)
    seen = set()
    for check in checks:
        if not isinstance(check, dict) or set(check) != {"path", "equals"}:
            raise ValueError(f"{context}: expected a path and equals value")
        path = check["path"]
        if not isinstance(path, list) or not path:
            raise ValueError(f"{context}: expected a nonempty list of object keys")
        keys = tuple(checked_text(key, context) for key in path)
        if keys in seen:
            raise ValueError(f"{context}: duplicate path {path!r}")
        seen.add(keys)
        expected = check["equals"]
        if type(expected) not in (type(None), bool, int, Decimal, str):
            raise ValueError(f"{context}: expected a JSON scalar at {path!r}")
        value = data
        for key in keys:
            if not isinstance(value, dict) or key not in value:
                raise ValueError(f"{context}: missing path {path!r} in {observations['file']}")
            value = value[key]
        if type(value) is not type(expected) or value != expected:
            raise ValueError(f"{context}: {path!r} is {value!r}, expected {expected!r}")


def validate_claim(root, claim):
    if not isinstance(claim, dict) or set(claim) - {"observations"} != FIELDS:
        raise ValueError("claim has missing or unexpected fields")
    claim_id = checked_text(claim["id"], "claim id")
    if not re.fullmatch(CLAIM_ID, claim_id):
        raise ValueError(f"invalid claim ID {claim_id!r}")
    scope = checked_text(claim["scope"], f"{claim_id}: scope")
    if scope not in SCOPES:
        raise ValueError(f"{claim_id}: unknown scope {scope!r}")
    for field in ("statement", "coverage"):
        checked_text(claim[field], f"{claim_id}: {field}")
    if claim["anchor"] not in ANCHORS:
        raise ValueError(f"{claim_id}: unknown pilot anchor {claim['anchor']!r}")
    source = existing_file(root, claim["source"], f"{claim_id}: source")
    label = claim["paper_label"]
    if label is not None:
        checked_text(label, f"{claim_id}: paper_label")
        tex = re.sub(r"(?<!\\)%[^\n]*", "", source.read_text(encoding="utf-8")) if source.suffix == ".tex" else ""
        if not re.search(r"\\label\s*\{" + re.escape(label) + r"\}", tex):
            raise ValueError(f"{claim_id}: missing TeX paper label {label!r} in {claim['source']}")
    elif scope == "paper":
        raise ValueError(f"{claim_id}: paper scope requires a TeX label")
    lean = checked_list(claim["lean"], f"{claim_id}: lean", LEAN_NAME)
    if bool(lean) != (scope in FORMAL):
        raise ValueError(f"{claim_id}: Lean declarations disagree with {scope} scope")
    if lean and (source.suffix != ".lean" or any(not name.startswith(f"{source.stem}.") for name in lean)):
        raise ValueError(f"{claim_id}: Lean declaration namespace disagrees with source {claim['source']}")
    checked_list(claim["depends_on"], f"{claim_id}: depends_on", CLAIM_ID)
    artifacts = checked_list(claim["artifacts"], f"{claim_id}: artifacts")
    for path in artifacts:
        existing_file(root, path, f"{claim_id}: artifact")
    local_folders = (source.parent, (root / claim["anchor"]).resolve().parent)
    commands = claim["replay"]
    if not isinstance(commands, list) or not commands:
        raise ValueError(f"{claim_id}: expected at least one replay command")
    for argv in commands:
        if not isinstance(argv, list) or not argv:
            raise ValueError(f"{claim_id}: expected a nonempty replay argv list")
        for argument in argv:
            checked_text(argument, f"{claim_id}: replay argument")
        if tuple(argv) != LEAN_COMMAND:
            if (len(argv) < 3 or tuple(argv[:2]) != PYTHON_COMMAND
                    or not argv[2].startswith("research/") or not argv[2].endswith(".py")):
                raise ValueError(f"{claim_id}: replay must run the Lean contract or a research Python script")
            script = existing_file(root, argv[2], f"{claim_id}: replay script")
            if not any(script.is_relative_to(folder) for folder in local_folders):
                raise ValueError(f"{claim_id}: replay script must be under the source or anchor folder")
    commands_set = {tuple(argv) for argv in commands}
    if len(commands_set) != len(commands):
        raise ValueError(f"{claim_id}: duplicate replay command")
    if scope in FORMAL and LEAN_COMMAND not in commands_set:
        raise ValueError(f"{claim_id}: formal scope requires the Lean contract replay")
    evidence = commands_set - {LEAN_COMMAND}
    if scope in {"lean-and-exact", "empirical"} and not evidence:
        raise ValueError(f"{claim_id}: {scope} scope requires an evidence replay")
    required = PILOT_EVIDENCE.get(claim_id)
    if required is not None and evidence != required:
        missing, extra = required - evidence, evidence - required
        raise ValueError(f"{claim_id}: required evidence replay mismatch "
                         f"(missing {sorted(missing)}; extra {sorted(extra)})")
    if scope == "empirical":
        check_observations(root, claim.get("observations"), claim_id)
    elif "observations" in claim:
        raise ValueError(f"{claim_id}: observations require empirical scope")


def validate_index(root, data):
    if (not isinstance(data, dict) or set(data) != {"version", "claims"}
            or type(data["version"]) is not int or data["version"] != 1 or not isinstance(data["claims"], list)):
        raise ValueError("expected a version 1 claim index with a claims list")
    claims = {}
    for claim in data["claims"]:
        validate_claim(root, claim)
        claim_id = claim["id"]
        if claim_id in claims:
            raise ValueError(f"duplicate indexed claim {claim_id}")
        claims[claim_id] = claim

    markers = read_anchors(root)
    missing, extra = markers.keys() - claims.keys(), claims.keys() - markers.keys()
    if missing or extra:
        raise ValueError(f"claim coverage differs from README anchors (missing {sorted(missing)}; extra {sorted(extra)})")
    for claim_id, claim in claims.items():
        if markers[claim_id] != (claim["anchor"], claim["scope"]):
            raise ValueError(f"{claim_id}: index anchor or scope disagrees with its README marker")
        unknown = set(claim["depends_on"]) - claims.keys()
        if unknown:
            raise ValueError(f"{claim_id}: unknown dependencies {sorted(unknown)}")

    graph = TopologicalSorter({claim_id: claim["depends_on"] for claim_id, claim in claims.items()})
    try:
        return [claims[claim_id] for claim_id in graph.static_order()]
    except CycleError as error:
        raise ValueError(f"claim dependency cycle: {' -> '.join(error.args[1])}") from error


def check_contracts(claims, transcript):
    expected = {(claim["id"], name) for claim in claims for name in claim["lean"]}
    found = set()
    uses = set()
    for line in transcript.splitlines():
        match = CONTRACT.fullmatch(line.strip())
        use = USES.fullmatch(line.strip())
        if match:
            contract = match.groups()
            if contract in found:
                raise ValueError(f"duplicate Lean contract {contract[0]} {contract[1]}")
            found.add(contract)
        elif use:
            reference = use.groups()
            if reference in uses:
                raise ValueError(f"duplicate Lean proof reference {reference[0]} {reference[1]}")
            uses.add(reference)
        elif "claim-contract " in line or "claim-uses " in line:
            raise ValueError(f"malformed Lean contract output: {line.strip()}")
    missing, extra = expected - found, found - expected
    if missing or extra:
        raise ValueError(f"Lean contract mismatch (missing {sorted(missing)}; extra {sorted(extra)})")

    owners = {}
    for claim_id, name in found:
        owners.setdefault(name, set()).add(claim_id)
    observed_edges = set()
    for source, target in uses:
        for name in (source, target):
            if len(owners.get(name, ())) != 1:
                raise ValueError(f"Lean proof reference requires one indexed owner for {name}")
        observed_edges.add((next(iter(owners[source])), next(iter(owners[target]))))
    formal_ids = {claim["id"] for claim in claims if claim["scope"] in FORMAL}
    expected_edges = {(claim["id"], dependency) for claim in claims if claim["id"] in formal_ids
                      for dependency in claim["depends_on"] if dependency in formal_ids}
    missing, extra = expected_edges - observed_edges, observed_edges - expected_edges
    if missing or extra:
        raise ValueError(f"Lean dependency mismatch (missing {sorted(missing)}; extra {sorted(extra)})")
    return len(found), len(observed_edges)


def replay_commands(claims):
    seen = {LEAN_COMMAND}
    for claim in claims:
        for argv in claim["replay"]:
            command = tuple(argv)
            if command not in seen:
                seen.add(command)
                yield command


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, default=ROOT / INDEX)
    parser.add_argument("--lake", default="lake", help="Lake executable for the Lean contracts")
    args = parser.parse_args()
    try:
        claims = validate_index(ROOT, load_json(args.index))
        lean = subprocess.run((args.lake, *LEAN_COMMAND[1:]), cwd=ROOT,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if lean.returncode:
            raise ValueError(f"Lean contract check failed (exit {lean.returncode}):\n{lean.stdout}")
        contracts, dependencies = check_contracts(claims, lean.stdout)
        commands = list(replay_commands(claims))
        for command in commands:
            print(f"Replay: {shlex.join(command)}", flush=True)
            subprocess.run(command, cwd=ROOT, check=True)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Claim index check failed: {error}\n")
    print(f"Checked {len(claims)} claims, {contracts} typed Lean contracts, {dependencies} Lean dependencies,"
          f" and {len(commands)} replays.")


if __name__ == "__main__":
    main()

"""Read back the two real upstream replays and both mock receiver controls."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from resume29 import expected_ack, expected_git_anchor, handoff_bytes, history, operation
from snapshot29 import HERE, LOCK, digest, durable_json, load, usable, wire


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_fields(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON field: {key}")
        result[key] = value
    return result


def validate_opaque(report, captured, original):
    methods = set(LOCK["rounds"][0]["order"])
    opaque = report.get("opaque_control")
    require(isinstance(opaque, dict) and set(opaque) == methods,
            "opaque controls require exactly both handoff formats")
    expected_captures = {f"{method}-opaque-{effect}" for method in methods for effect in (0, 1)}
    require(isinstance(original, dict) and set(original) == expected_captures,
            "opaque worker captures must cover every distinct format and world")
    selected = captured["subject"]
    op = operation(selected)
    runs = set()
    runs = set()
    for method, rows in opaque.items():
        require(isinstance(rows, list) and len(rows) == 2,
                f"{method} requires exactly two opaque worlds")
        worlds = {}
        payload = handoff_bytes(method, history())
        for row in rows:
            world = row["world"]
            require(world in ("not-applied", "applied") and world not in worlds,
                    f"{method} has a missing or duplicated opaque world")
            worlds[world] = row
            effect = int(world == "applied")
            require(row["method"] == method and row["case"] == f"{method}-opaque-{effect}",
                    f"{method} has a mislabelled opaque control")
            require(row["handoff"].encode() == payload,
                    f"{method} opaque control has different input bytes")
            resume, observed = row["resume"], row["observed"]
            require(resume["method"] == method and resume["handoff_bytes"] == len(payload)
                    and resume["handoff_sha256"] == digest(payload)
                    and resume["receiver_mode"] == "none" and resume["snapshot"] == "fixed",
                    f"{method} opaque worker output has the wrong provenance")
            if method == "git-text":
                require(resume.get("git_anchor") == expected_git_anchor(history()[1]),
                        f"{row['case']} lacks the pinned Git test anchor")
            else:
                require("git_anchor" not in resume, f"{row['case']} contains an unexpected Git test anchor")
            capture = original[row["case"]]
            run_id = resume["run_id"]
            require(isinstance(run_id, str) and re.fullmatch(r"[0-9a-f]{32}", run_id)
                    and run_id not in runs, f"{row['case']} has no distinct worker run")
            runs.add(run_id)
            require(json.loads(capture["worker_stdout"], object_pairs_hook=unique_fields) == resume
                    and capture["receiver_observation"] == observed,
                    f"{row['case']} differs from its independently captured worker or receiver output")
            require(resume["decision"] == history()[1] and resume["subject"] == selected
                    and resume["evidence"]["receipt_hash"] == captured["stdout_sha256"],
                    f"{method} opaque source evidence mismatched")
            require(resume["operation"] == op["id"]
                    and resume["disposition"] == "hold-receipt-unknown"
                    and resume["lookups"] == resume["requests"] == 0
                    and bool(resume["human"]) and "ack" not in resume,
                    f"{method} opaque worker acted without evidence")
            require(type(observed["effects"]) is int and observed == {
                "effects": effect, "unique_operations": effect, "bound_records": effect,
                "effect_ids": [op["id"]] if effect else [], "pending": True, "local_receipt": False,
            }, f"{method} opaque receiver evidence does not match its world")
        require(worlds["not-applied"]["resume"]["human"] == worlds["applied"]["resume"]["human"],
                f"{method} opaque worlds did not ask the same question")
    return 2 * len(methods)


def validate_history(report):
    plan = LOCK["historical_control"]
    expected = {(rep["id"], method, world) for rep in LOCK["rounds"]
                for method in rep["order"] for world in plan["worlds"]}
    controls = report.get("historical_control")
    require(isinstance(controls, list) and len(controls) == len(expected),
            "historical controls must cover both rounds, formats and worlds")
    confirmed = unknown = 0
    for case in controls:
        pair = case["round"], case["method"], case["world"]
        require(pair in expected, f"unexpected or duplicate historical control: {pair}")
        expected.remove(pair)
        applied = case["world"] == "applied"
        old = case["old_operation"]
        selected = json.loads(old["payload"])["subject"]
        diagnostic = json.loads(case["old_diagnostic"])
        require(selected["version"] == plan["version"] and selected["scope"] == LOCK["scope"]
                and operation(selected) == old and usable(diagnostic, selected) == (True, "bound")
                and diagnostic["verdict"] == "pass"
                and "Verified import: src/flask/__init__.py" in diagnostic["stdout"],
                f"{pair} old operation lacks the expected v1 test evidence")
        advanced = case["advanced"]
        current = operation(advanced["subject"])
        require(advanced["disposition"] == "applied" and advanced["decision"] == history()[1]
                and advanced["subject"]["version"] == LOCK["decision_version"]
                and advanced["evidence"]["verdict"] == "pass" and advanced["evidence"]["replayed"]
                and json.loads(case["current_completion"]) == advanced["ack"] == expected_ack(current)
                and old["id"] != current["id"],
                f"{pair} current operation lacks its own valid v2 effect")

        ops = [old, current] if applied else [current]
        before = case["receiver_before"]
        require(before["effects"] == [[i, op["id"], op["payload"]] for i, op in enumerate(ops, 1)]
                and sorted((key, body, json.loads(raw)["payload_hash"]) for key, body, raw in before["accepted"])
                == sorted((op["id"], op["payload"], op["payload_hash"]) for op in ops),
                f"{pair} receiver effects or receipts do not match the intended timeline")
        authoritative = {key: raw for key, _, raw in before["accepted"]}
        original = case["original_receipt"]
        require(original == authoritative.get(old["id"]) and bool(original) == applied,
                f"{pair} original receipt does not match the old effect")
        require(set(case["trials"]) == set(plan["receivers"]),
                f"{pair} does not cover every historical receiver capability")
        for key, trial in case["trials"].items():
            resumed = trial["resume"]
            require(trial["receiver_after"] == before
                    and trial["completed_after"] == case["current_completion"]
                    and trial["test_receipt_after"] == case["old_diagnostic"],
                    f"{pair} {key} changed the receiver, P completion, or old test evidence")
            require(resumed["method"] == case["method"] and resumed["decision"] == history()[1]
                    and resumed["operation"] == old["id"] and resumed["receiver_mode"] == key
                    and resumed["historical_version"] == plan["version"]
                    and resumed["requests"] == resumed["ns"]["diagnostic"] == 0
                    and resumed["lookups"] == int(key == "lookup-and-dedup"),
                    f"{pair} {key} historical recovery used the wrong operation or attempted a write")
            if applied and key == "lookup-and-dedup":
                confirmed += 1
                require(resumed["disposition"] == "matched-historical-receipt"
                        and resumed["historical_source"] == "receiver"
                        and resumed["history_record"] == f"history/{old['id']}.json"
                        and wire(resumed["ack"]).decode() == original and resumed["ack"] == expected_ack(old)
                        and resumed["pending_retired"] is True and trial["pending_after"] is None
                        and trial["archived"] == {"operation": old, "receipt": resumed["ack"],
                                                  "test_receipt": diagnostic},
                        f"{pair} historical confirmation lost or mismatched the exact proof")
            else:
                unknown += 1
                require(resumed["disposition"] == "hold-historical-unknown"
                        and "ack" not in resumed and resumed["pending_retired"] is False
                        and trial["archived"] is None and trial["pending_after"] == old,
                        f"{pair} {key} treated an unknown historical outcome as complete")
    require(not expected, "missing frozen historical control")
    return confirmed, unknown


def audit(out):
    report = json.loads((out / "replay.json").read_bytes(), object_pairs_hook=unique_fields)
    assert report["spec"] == LOCK and report["paired_rounds"] == 2
    wanted = [(rep["id"], method, scenario) for rep in LOCK["rounds"]
              for method in rep["order"] for scenario in LOCK["scenarios"]]
    rows = report["comparisons"]
    assert wanted == [(x["round"], x["method"], x["scenario"]) for x in rows]
    prep = {x["round"]: x for x in report["preparation"]}
    for run in prep.values():
        assert run["changed_dependencies"] == [LOCK["source_path"]]
        assert run["fixed"]["files"] == run["overlay"]["files"]
        assert run["fixed"]["test_file"] == run["overlay"]["test_file"]
        assert run["fixed"]["cli"] != run["overlay"]["cli"]
        assert run["fixed"]["digest"] != run["overlay"]["digest"]
        assert run["captured_receipt"]["verdict"] == "pass"
    assert len(set(a["fixed"]["digest"] for a in prep.values())) == 1
    assert len(set(a["overlay"]["digest"] for a in prep.values())) == 1

    real_test_replays = 0
    for row in rows:
        group = prep[row["round"]]
        subject, evidence = row["subject"], row["evidence"]
        diagnostic = group["captured_receipt"]
        assert row["decision"]["scope"] == LOCK["scope"]
        assert row["decision"]["version"] == LOCK["decision_version"]
        assert subject["git"] == LOCK["git_commit"]
        assert "Verified import: src/flask/__init__.py" in evidence["output"]
        assert not row["receiver_before"]["local_receipt"]
        assert row["ns"]["diagnostic"] >= 0 and row["restart_wall_ns"] >= row["ns"]["diagnostic"]
        if row["scenario"] == "warm-after-effect":
            assert usable(diagnostic, subject) == (True, "bound")
            assert evidence["verdict"] == "pass" and row["ns"]["diagnostic"] == 0
            assert row["receiver_before"]["effects"] == row["receiver_after"]["effects"] == 1
            assert row["receiver_before"]["effect_ids"] == [row["operation"]]
            assert row["receiver_after"]["local_receipt"]
            if row["round"] == 1:
                assert (row["disposition"], row["lookups"], row["requests"]) == ("matched-receiver-receipt", 1, 0)
            else:
                assert (row["disposition"], row["lookups"], row["requests"]) == ("dedup", 0, 1)
        else:
            real_test_replays += 1
            assert evidence["replayed"] and row["ns"]["diagnostic"] > 0
            assert row["receiver_before"]["effects"] == 0
            if row["scenario"] == "stale-pass-overlay":
                assert usable(diagnostic, subject) == (False, "dependency-or-scope-mismatch")
                assert "unexpected keyword argument 'load_defaults'" in evidence["output"]
                assert evidence["verdict"] == "fail" and row["receiver_after"]["effects"] == 0
                assert (row["lookups"], row["requests"]) == (0, 0)
            else:
                assert evidence["initial"] == "missing" and evidence["verdict"] == "pass"
                assert row["receiver_after"]["effects"] == row["receiver_after"]["bound_records"] == 1
                assert row["requests"] == 1

    original = json.loads((out / "opaque-receipts.json").read_bytes(), object_pairs_hook=unique_fields)
    opaque = validate_opaque(report, prep[1]["captured_receipt"], original)
    confirmed, unknown = validate_history(report)
    detail = dict(paused_restarts_checked=len(rows), rounds=report["paired_rounds"],
                  actual_test_replays_after_restart=real_test_replays,
                  supported_mock_paths=["positive-lookup", "same-id-dedup", "new-id-dedup-endpoint"],
                  opaque_worlds_checked=opaque, stale_pass_blocks=4,
                  historical_confirmed=confirmed, historical_unknown=unknown)
    durable_json(out / "audit.json", detail)
    print(f"Audited {len(rows)} restarted processes, {real_test_replays} test replays, {opaque} opaque worlds, "
          f"and {confirmed + unknown} historical trials ({confirmed} confirmed, {unknown} unknown).")
    return detail


def negative_controls(out):
    report = load(out / "replay.json")
    raw_opaque = (out / "opaque-receipts.json").read_bytes()

    def disguised(row):
        row["method"] = row["resume"]["method"] = "versioned"
        row["case"] = row["case"].replace("git-text", "versioned")

    def duplicate_world(report):
        rows = report["opaque_control"]["git-text"]
        rows[1] = deepcopy(rows[0])

    def forge_format(report):
        rows = deepcopy(report["opaque_control"]["git-text"])
        for row in rows:
            disguised(row)
        report["opaque_control"]["versioned"] = rows

    def transplant_worker(report, reverse=False, repaint_digest=False, repaint_run=False):
        opaque = report["opaque_control"]
        target_method, foreign_method = ("git-text", "versioned") if reverse else ("versioned", "git-text")
        for target, foreign in zip(opaque[target_method], opaque[foreign_method], strict=True):
            correct = target["resume"]
            copied = deepcopy(foreign["resume"])
            copied.update(method=correct["method"], handoff_bytes=correct["handoff_bytes"])
            if repaint_digest:
                copied["handoff_sha256"] = correct["handoff_sha256"]
            if repaint_run:
                copied["run_id"] = correct["run_id"]
                if "git_anchor" in correct:
                    copied["git_anchor"] = correct["git_anchor"]
                else:
                    copied.pop("git_anchor", None)
            target["resume"] = copied

    def replay_worker(report):
        rows = report["opaque_control"]["git-text"]
        rows[1]["resume"] = deepcopy(rows[0]["resume"])

    mutants = {
        "missing-opaque": lambda x: x.pop("opaque_control"),
        "empty-opaque": lambda x: x["opaque_control"].clear(),
        "missing-format": lambda x: x["opaque_control"].pop("git-text"),
        "missing-world": lambda x: x["opaque_control"]["versioned"].pop(),
        "duplicate-world": duplicate_world,
        "extra-world": lambda x: x["opaque_control"]["git-text"].append(x["opaque_control"]["git-text"][0]),
        "foreign-format": lambda x: x["opaque_control"].update(versioned=x["opaque_control"]["git-text"]),
        "relabeled-foreign-format": forge_format,
        "transplanted-worker": transplant_worker,
        "reverse-transplanted-worker": lambda x: transplant_worker(x, reverse=True),
        "transplanted-worker-repainted-digest": lambda x: transplant_worker(x, repaint_digest=True),
        "transplanted-worker-repainted-run": lambda x: transplant_worker(x, repaint_digest=True, repaint_run=True),
        "missing-git-anchor": lambda x: x["opaque_control"]["git-text"][0]["resume"].pop("git_anchor"),
        "wrong-git-anchor-line": lambda x: x["opaque_control"]["git-text"][0]["resume"].update(
            git_anchor=expected_git_anchor(history()[1]).replace(":536:", ":535:")),
        "unexpected-git-anchor": lambda x: x["opaque_control"]["versioned"][0]["resume"].update(
            git_anchor=expected_git_anchor(history()[1])),
        "replayed-worker-in-other-world": replay_worker,
        "unknown-treated-as-confirmed": lambda x: x["historical_control"][0]["trials"]["dedup-only"]["resume"].update(
            disposition="matched-historical-receipt"),
    }
    checks = []
    with TemporaryDirectory(prefix="stage29-audit-negative-") as dirpath:
        root = Path(dirpath)
        for name, mutate in (*mutants.items(), ("duplicate-json-field", None), ("missing-original-capture", None)):
            case = root / name
            case.mkdir()
            bad = deepcopy(report)
            if name != "missing-original-capture":
                (case / "opaque-receipts.json").write_bytes(raw_opaque)
            if mutate is not None:
                mutate(bad)
                durable_json(case / "replay.json", bad)
            elif name == "duplicate-json-field":
                (case / "replay.json").write_text('{"opaque_control":{},' + json.dumps(bad)[1:], encoding="utf-8")
            else:
                durable_json(case / "replay.json", bad)
            run = subprocess.run([sys.executable, "-B", str(HERE / "audit29.py"), "--out", str(case)],
                                 capture_output=True, text=True, timeout=10)
            require(run.returncode != 0 and not (case / "audit.json").exists(),
                    f"audit accepted tampered {name}")
            checks.append({"control": name, "exit": run.returncode, "error": run.stderr.strip().splitlines()[-1]})
    durable_json(out / "audit-negative.json", checks)
    print(f"Rejected all {len(checks)} incomplete, duplicated, or disguised audit inputs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=HERE / "results")
    parser.add_argument("--negative-controls", action="store_true")
    args = parser.parse_args()
    audit(args.out)
    if args.negative_controls:
        negative_controls(args.out)

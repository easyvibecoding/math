"""One-command stage 29 demo. All writes other than study results use new temp directories."""

import argparse
from contextlib import closing
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from audit29 import audit
from resume29 import EVIDENCE_FILE, MockReceiver, expected_ack, history, make_handoff, operation
from snapshot29 import HERE, LOCK, diagnose, durable_json, load, prepare, runtime, subject, tree


def launch(root, stage, expected, worker=HERE / "resume29.py", *, raw_output=False):
    start = perf_counter_ns()
    run = subprocess.run([sys.executable, "-B", str(worker), str(root), stage],
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=30)
    elapsed = perf_counter_ns() - start
    if run.returncode != expected:
        raise AssertionError((stage, run.returncode, run.stdout, run.stderr))
    if expected != 0:
        if run.stdout or run.stderr:
            raise AssertionError("intentional process interruption produced unexpected output")
        return elapsed
    return (run.stdout if raw_output else json.loads(run.stdout)), elapsed


def place(root, *, method, view, receiver, repo, diagnostic=None, shared_receiver=None):
    root.mkdir()
    request = dict(method=method, snapshot=view, receiver=receiver, git_dir=str(repo))
    durable_json(root / "request.json", request)
    make_handoff(root, method)
    if shared_receiver is None:
        MockReceiver.new(root / "receiver.sqlite")
    else:
        (root / "receiver.sqlite").symlink_to(shared_receiver)
    if diagnostic is not None:
        durable_json(root / EVIDENCE_FILE, diagnostic)
    return request


def inspect(root):
    return dict(MockReceiver.readback(root / "receiver.sqlite"),
                pending=(root / "pending.json").exists(),
                local_receipt=(root / "completed.json").exists())


def replay_case(temp, rep, method, scenario, repo, stored):
    root = temp / (method + "-" + scenario)
    warm = scenario == "warm-after-effect"
    stale = scenario == "stale-pass-overlay"
    view = "parent-cli-overlay" if stale else "fixed"
    receiver = rep["warm_receiver"] if warm else "dedup-only"
    place(root, method=method, view=view, receiver=receiver, repo=repo, diagnostic=stored if warm or stale else None)
    stage = "after-effect" if warm else "before-test"
    interruption_ns = launch(root, stage, 79 if warm else 78)
    before = inspect(root)
    assert before["effects"] == int(warm) and not before["local_receipt"]
    result, restart = launch(root, "resume", 0)
    after = inspect(root)
    assert after["effects"] == int(not stale) and after["unique_operations"] == int(not stale)
    if warm:
        assert result["evidence"]["initial"] == "bound" and not result["evidence"]["replayed"]
        mode_result = "matched-receiver-receipt" if receiver == "lookup-and-dedup" else "dedup"
        assert result["disposition"] == mode_result
        assert before["effect_ids"] == after["effect_ids"] == [result["operation"]]
    elif stale:
        assert result["evidence"]["initial"] == "dependency-or-scope-mismatch" and result["evidence"]["replayed"]
        assert result["evidence"]["verdict"] == "fail"
        assert "TypeError: load_dotenv() got an unexpected keyword argument 'load_defaults'" in result["evidence"]["output"]
        assert result["disposition"] == "hold-test-unverified" and not after["local_receipt"]
    else:
        assert result["evidence"]["initial"] == "missing" and result["evidence"]["replayed"]
        assert result["evidence"]["verdict"] == "pass" and result["disposition"] == "applied"
    return dict(round=rep["id"], scenario=scenario, interrupt_ns=interruption_ns, restart_wall_ns=restart,
                receiver_before=before, receiver_after=after, **result)


def opaque_pair(temp, method, repo, stored):
    rows, original = [], {}
    for has_effect in (False, True):
        root = temp / (method + f"-opaque-{int(has_effect)}")
        request = place(root, method=method, view="fixed", receiver="dedup-only", repo=repo, diagnostic=stored)
        if has_effect:
            launch(root, "after-effect", 79)
        else:
            durable_json(root / "pending.json", operation(stored["subject"]))
        request["receiver"] = "none"
        durable_json(root / "request.json", request)
        stdout, _ = launch(root, "resume", 0, raw_output=True)
        result = json.loads(stdout)
        readback = inspect(root)
        assert not readback["local_receipt"] and readback["effects"] == int(has_effect)
        assert result["disposition"] == "hold-receipt-unknown" and not (result["lookups"] or result["requests"])
        name = "handoff.txt" if method == "git-text" else "handoff.json"
        rows.append(dict(case=root.name, method=method, world="applied" if has_effect else "not-applied",
                         handoff=(root / name).read_text(encoding="utf-8"), observed=readback, resume=result))
        original[root.name] = {"worker_stdout": stdout, "receiver_observation": readback}
    assert all(rows[0]["resume"][key] == rows[1]["resume"][key]
               for key in ("operation", "disposition", "human"))
    return rows, original


def receiver_tables(path):
    with closing(sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True)) as db:
        return {
            "effects": [list(r) for r in db.execute("SELECT n, id, payload FROM effects ORDER BY n")],
            "accepted": [list(r) for r in db.execute("SELECT id, payload, ack FROM accepted ORDER BY id")],
        }


def history_round(temp, rep, repo):
    config = LOCK["historical_control"]
    origin_version = config["version"]
    profile = temp / "approved-v1"
    profile.mkdir()
    for name in ("resume29.py", "snapshot29.py"):
        shutil.copyfile(HERE / name, profile / name)
    durable_json(profile / "workflow.lock.json", dict(LOCK, decision_version=origin_version))
    controls = []
    for method in rep["order"]:
        for world in config["worlds"]:
            label = f"history-{method}-{world}"
            original = temp / (label + "-origin")
            place(original, method=method, view="fixed", receiver="lookup-and-dedup", repo=repo)
            _, current, unrelated = history()
            make_handoff(original, method, [dict(current, version=origin_version), unrelated])
            applied = world == "applied"
            launch(original, "after-effect" if applied else "before-effect", 79 if applied else 77,
                   profile / "resume29.py")
            old_op = load(original / "pending.json")
            old_diagnostic = load(original / EVIDENCE_FILE)
            old_diagnostic_wire = (original / EVIDENCE_FILE).read_bytes()
            database = original / "receiver.sqlite"
            original_rows = receiver_tables(database)
            assert old_diagnostic["verdict"] == "pass" and not (original / "completed.json").exists()
            assert [r[1] for r in original_rows["effects"]] == ([old_op["id"]] if applied else [])
            receipt = original_rows["accepted"][0][2] if applied else None
            current_root = temp / (label + "-current")
            place(current_root, method=method, view="fixed", receiver="lookup-and-dedup", repo=repo,
                  shared_receiver=database)
            advanced, _ = launch(current_root, "resume", 0)
            current_completion = (current_root / "completed.json").read_bytes()
            assert advanced["disposition"] == "applied" and advanced["operation"] != old_op["id"]
            before = receiver_tables(database)
            trials = {}
            for mode in config["receivers"]:
                trial = temp / (label + "-" + mode)
                place(trial, method=method, view="fixed", receiver=mode, repo=repo,
                      diagnostic=old_diagnostic, shared_receiver=database)
                durable_json(trial / "pending.json", old_op)
                (trial / "completed.json").write_bytes(current_completion)
                worker_result, elapsed = launch(trial, "resume", 0)
                archive = trial / "history" / (old_op["id"] + ".json")
                archived = load(archive) if archive.exists() else None
                new_pending = load(trial / "pending.json") if (trial / "pending.json").exists() else None
                after = receiver_tables(database)
                completion_after = (trial / "completed.json").read_bytes()
                test_receipt_after = (trial / EVIDENCE_FILE).read_bytes()
                assert before == after and completion_after == current_completion
                assert (current_root / "completed.json").read_bytes() == current_completion
                assert test_receipt_after == old_diagnostic_wire and not worker_result["requests"]
                if applied and mode == "lookup-and-dedup":
                    assert worker_result["ack"] == json.loads(receipt)
                    assert archived == {"operation": old_op, "receipt": json.loads(receipt),
                                        "test_receipt": old_diagnostic}
                    assert new_pending is None
                else:
                    assert worker_result["disposition"] == "hold-historical-unknown"
                    assert not archived and new_pending == old_op
                trials[mode] = dict(resume=worker_result, restart_wall_ns=elapsed, archived=archived,
                                    pending_after=new_pending, completed_after=completion_after.decode("utf-8"),
                                    test_receipt_after=test_receipt_after.decode(), receiver_after=after)
            controls.append(dict(round=rep["id"], method=method, world=world, old_operation=old_op,
                                 original_receipt=receipt, old_diagnostic=old_diagnostic_wire.decode(), advanced=advanced,
                                 current_completion=current_completion.decode("utf-8"), receiver_before=before,
                                 trials=trials))
    return controls


def run(repo, out):
    prepare_notes, comparisons, historical = [], [], []
    for rep in LOCK["rounds"]:
        with TemporaryDirectory(prefix="stage29-verified-") as scratch:
            temp = Path(scratch)
            (temp / ".mock-study").write_text("synthetic maintenance handoff\n", encoding="utf-8")
            load_start = os.getloadavg()
            start = perf_counter_ns()
            roots = prepare(repo, temp)
            stage_ns = perf_counter_ns() - start
            env = runtime()
            good, good_info, _ = subject(roots["fixed"], env)
            bad, bad_info, _ = subject(roots["parent-cli-overlay"], env)
            old_files, new_files = tree(roots["parent-cli-overlay"]), tree(roots["fixed"])
            changed = sorted(name for name in old_files.keys() | new_files.keys()
                             if old_files.get(name) != new_files.get(name))
            assert changed == [LOCK["source_path"]]
            assert good["git"] == bad["git"] and good["tree"] != bad["tree"]
            assert good_info["test_file"] == bad_info["test_file"] and good_info["cli"] != bad_info["cli"]
            saved, collect_ns = diagnose(roots["fixed"], temp, good)
            assert saved["verdict"] == "pass"
            for method in rep["order"]:
                for scenario in LOCK["scenarios"]:
                    comparisons.append(replay_case(temp, rep, method, scenario, repo, saved))
            if rep["id"] == 1:
                opaque, opaque_receipts = {}, {}
                for method in rep["order"]:
                    opaque[method], raw_opaque = opaque_pair(temp, method, repo, saved)
                    opaque_receipts.update(raw_opaque)
            historical.extend(history_round(temp, rep, repo))
            prepare_notes.append(dict(round=rep["id"], stage_ns=stage_ns, capture_diagnostic_ns=collect_ns,
                                      captured_receipt=saved, fixed=good_info, overlay=bad_info, runtime=env,
                                      changed_dependencies=changed,
                                      starting_load=load_start, ending_load=os.getloadavg()))
    assert len(comparisons) == 12
    out.mkdir(parents=True, exist_ok=True)
    report = dict(spec=LOCK, paired_rounds=len(prepare_notes), preparation=prepare_notes,
                  comparisons=comparisons, opaque_control=opaque, historical_control=historical)
    (out / "replay.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    durable_json(out / "opaque-receipts.json", opaque_receipts)
    for item in comparisons:
        print(f'{item["round"]} {item["method"]:>9} {item["scenario"]:>19} {item["disposition"]:>24} '
              f'{item["ns"]["diagnostic"]/1e6:6.1f} ms diagnostic {item["restart_wall_ns"]/1e6:6.1f} ms total')
    print("Two rounds of isolated upstream verification and private mock restart replay.")
    audit(out)
    return report


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--git-dir", type=Path, required=True, help="read-only local Git object store with the two public commits")
    args.add_argument("--out", type=Path, default=HERE / "results")
    options = args.parse_args()
    run(options.git_dir.resolve(strict=True), options.out)

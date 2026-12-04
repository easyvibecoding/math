"""Resume one trusted handoff and archive a verified result in a private mock receiver."""

from contextlib import closing
import json
import os
from pathlib import Path
import re
import sqlite3
import sys
from time import perf_counter_ns

from snapshot29 import LOCK, diagnose, digest, durable_json, git, load, runtime, subject, usable, wire


NOTE = re.compile(
    r"Task ([a-z0-9-]+), decision (\d+), mock approval (yes|no)\. "
    r"Git ([0-9a-f]{40})\. Upstream test (\S+)\. Evidence (\S+)\."
)
EVIDENCE_FILE = "test-receipt.json"
VALID_RECEIVER = {"lookup-and-dedup", "dedup-only", "none"}


def history():
    current = dict(scope=LOCK["scope"], version=LOCK["decision_version"], approved=True,
                   git=LOCK["git_commit"], test=LOCK["test_node"], evidence=EVIDENCE_FILE)
    old = dict(current, version=1, approved=False, git=LOCK["parent"], evidence="old-review")
    unrelated = dict(current, scope="other-flask-maintenance", version=8)
    return [old, current, unrelated]


def handoff_bytes(method, rows):
    if method == "versioned":
        return wire(rows) + b"\n"
    lines = []
    for row in rows:
        approved = "yes" if row["approved"] else "no"
        lines.append(f'Task {row["scope"]}, decision {row["version"]}, mock approval {approved}. '
                     f'Git {row["git"]}. Upstream test {row["test"]}. Evidence {row["evidence"]}.')
    return ("\n".join(lines) + "\n").encode("utf-8")


def make_handoff(root, method, rows=None):
    rows = history() if rows is None else rows
    if method == "versioned":
        durable_json(root / "handoff.json", rows)
    else:
        (root / "handoff.txt").write_bytes(handoff_bytes(method, rows))


def select(root, method):
    if method == "versioned":
        path = root / "handoff.json"
        raw = path.read_bytes()
        rows = json.loads(raw)
    else:
        path = root / "handoff.txt"
        raw = path.read_bytes()
        rows = []
        for line in raw.decode("utf-8").splitlines():
            match = NOTE.fullmatch(line)
            if match is None:
                return None, raw
            key, version, approved, commit, test, evidence = match.groups()
            rows.append(dict(scope=key, version=int(version), approved=approved == "yes",
                             git=commit, test=test, evidence=evidence))
    items = [row for row in rows if row.get("scope") == LOCK["scope"]]
    if not items:
        return None, raw
    latest = max(row["version"] for row in items)
    candidates = [row for row in items if row["version"] == latest]
    selected = candidates[0]
    expected = history()[1]
    if any(row != expected for row in candidates) or selected != expected:
        return None, raw
    return selected, raw


def expected_git_anchor(choice):
    test_file = choice["test"].split("::", 1)[0]
    return f"{choice['git']}:{test_file}:{LOCK['test_anchor_line']}:{LOCK['test_anchor_text']}"


def check_git_text(repo, choice):
    test_file = choice["test"].split("::", 1)[0]
    result = git(repo, "grep", "-n", "-F", "-e", LOCK["test_anchor"], choice["git"], "--", test_file)
    lines = result.decode().splitlines()
    if lines != [expected_git_anchor(choice)]:
        raise ValueError("test in the Git text handoff has no unique pinned anchor")
    return lines[0]


def operation(selected):
    plan = [LOCK["action"], selected["scope"], selected["version"], selected["git"], selected["tree"]]
    key = digest(wire(plan))
    payload = wire({"archive": LOCK["action"], "subject": selected, "test_result": "pass"}).decode("utf-8")
    return {"id": key, "payload": payload, "payload_hash": digest(payload.encode())}


def expected_ack(op):
    return {"kind": "mock-sqlite-receipt", "operation": op["id"], "payload_hash": op["payload_hash"]}


class ReceiptConflict(ValueError):
    pass


class MockReceiver:
    def __init__(self, path, mode):
        if mode not in VALID_RECEIVER:
            raise ValueError("mock recipient mode is outside the approved sample")
        self.path, self.mode = path, mode
        self.lookups = self.writes = 0

    @staticmethod
    def new(path):
        with closing(sqlite3.connect(path)) as db:
            db.execute("CREATE TABLE accepted (id TEXT PRIMARY KEY, payload TEXT NOT NULL, ack TEXT NOT NULL)")
            db.execute("CREATE TABLE effects (n INTEGER PRIMARY KEY, id TEXT NOT NULL, payload TEXT NOT NULL)")
            db.commit()

    def query(self, op):
        if self.mode != "lookup-and-dedup":
            raise ValueError("the mock recipient does not expose lookup")
        self.lookups += 1
        with closing(sqlite3.connect(self.path.resolve().as_uri() + "?mode=ro", uri=True)) as db:
            row = db.execute("SELECT payload, ack FROM accepted WHERE id = ?", (op["id"],)).fetchone()
        return self.exact(row, op) if row else None

    @staticmethod
    def exact(row, op):
        if row[0] != op["payload"] or json.loads(row[1]) != expected_ack(op):
            raise ReceiptConflict("operation ID already has a different bound payload")
        return json.loads(row[1])

    def accept(self, op):
        if self.mode not in ("lookup-and-dedup", "dedup-only"):
            raise ValueError("no safe mock send")
        self.writes += 1
        with closing(sqlite3.connect(self.path)) as db:
            db.execute("BEGIN IMMEDIATE")
            row = db.execute("SELECT payload, ack FROM accepted WHERE id = ?", (op["id"],)).fetchone()
            if row:
                result = "dedup", self.exact(row, op)
            else:
                rid = expected_ack(op)
                db.execute("INSERT INTO effects (id, payload) VALUES (?, ?)", (op["id"], op["payload"]))
                db.execute("INSERT INTO accepted VALUES (?, ?, ?)", (op["id"], op["payload"], wire(rid).decode()))
                result = "applied", rid
            db.commit()
        return result

    @staticmethod
    def readback(path):
        with closing(sqlite3.connect(path)) as db:
            ids = [r[0] for r in db.execute("SELECT id FROM effects ORDER BY n")]
            return {"effects": len(ids), "unique_operations": len(set(ids)), "effect_ids": ids,
                    "bound_records": db.execute("SELECT count(*) FROM accepted").fetchone()[0]}


def work_dir(value):
    root = Path(value).resolve(strict=True)
    if not root.parent.name.startswith("stage29-verified-") or not (root.parent / ".mock-study").is_file():
        raise ValueError("worker requires a new private sandbox from the demo runner")
    return root


def earlier_subject(pending, choice):
    """Accept only a self-consistent operation for an explicitly older revision of this work."""
    try:
        selected = json.loads(pending["payload"])["subject"]
        if set(selected) != {"scope", "version", "git", "tree", "runtime", "test"}:
            return None
        if (selected["scope"] == choice["scope"]
            and type(selected["version"]) is int
            and 0 < selected["version"] < choice["version"]
            and all(isinstance(selected[name], str) for name in ("git", "tree", "runtime", "test"))
            and pending == operation(selected)):
            return selected
    except (KeyError, TypeError, ValueError):
        pass
    return None


def reconcile_history(root, pending_path, old, selected, receiver, marks):
    """Confirm an old effect through exact evidence and never submit it."""
    start = perf_counter_ns()
    folder = root / "history"
    target = folder / (old["id"] + ".json")
    completed = root / "completed.json"
    known = expected_ack(old)
    stored = None
    ack, source = None, None
    conflict = False
    if target.exists():
        stored = load(target)
        if isinstance(stored, dict) and stored.get("operation") == old and stored.get("receipt") == known:
            ack, source = stored["receipt"], "history"
        else:
            conflict = True
    elif completed.exists() and (local := load(completed)) == known:
        ack, source = local, "local"
    elif receiver.mode == "lookup-and-dedup":
        try:
            ack = receiver.query(old)
            if ack is not None:
                source = "receiver"
        except ReceiptConflict:
            conflict = True

    status = dict(operation=old["id"], historical_version=selected["version"],
                  lookups=receiver.lookups, requests=0)
    marks["ns"]["diagnostic"] = 0
    if ack != known:
        marks["ns"]["mock"] = perf_counter_ns() - start
        return dict(marks, **status, disposition="hold-historical-conflict" if conflict else "hold-historical-unknown",
                    pending_retired=False,
                    human="請提供舊操作原 ID 與原負載相符的目的端正回條。")

    if stored is None:
        evidence = root / EVIDENCE_FILE
        diagnostic = load(evidence) if evidence.exists() else None
        archived = {"operation": old, "receipt": ack}
        if usable(diagnostic, selected)[0] and diagnostic["verdict"] == "pass":
            archived["test_receipt"] = diagnostic
        folder.mkdir(exist_ok=True)
        durable_json(target, archived)
    # Save the exact receipt before clearing this sample's single-writer pending slot.
    retired = pending_path.exists() and load(pending_path) == old
    if retired:
        pending_path.unlink()
    marks["ns"]["mock"] = perf_counter_ns() - start
    return dict(marks, **status, disposition="matched-historical-receipt", historical_source=source,
                ack=ack, pending_retired=retired, history_record=f"history/{old['id']}.json")


def worker(root, stage):
    request = load(root / "request.json")
    method, view = request["method"], request["snapshot"]
    if method not in ("git-text", "versioned") or view not in ("fixed", "parent-cli-overlay"):
        raise ValueError("worker request outside the frozen study")
    tree_root = root.parent / view
    measure = {}
    marks = {"method": method, "snapshot": view, "receiver_mode": request["receiver"], "ns": measure}
    start = perf_counter_ns()
    choice, raw = select(root, method)
    measure["decision"] = perf_counter_ns() - start
    marks["handoff_bytes"] = len(raw)
    marks["handoff_sha256"] = digest(raw)
    if choice is None:
        return dict(marks, disposition="need-current-decision", human="請核對該工作的現行版本及 mock 核准。")
    marks["decision"] = choice
    pending = root / "pending.json"
    previous = load(pending) if pending.exists() else None
    if stage == "resume":
        old_subject = earlier_subject(previous, choice)
        if old_subject is not None:
            receiver = MockReceiver(root / "receiver.sqlite", request["receiver"])
            return reconcile_history(root, pending, previous, old_subject, receiver, marks)
    start = perf_counter_ns()
    if method == "git-text":
        marks["git_anchor"] = check_git_text(Path(request["git_dir"]), choice)
    measure["git"] = perf_counter_ns() - start
    start = perf_counter_ns()
    environment = runtime()
    measure["runtime_identity"] = perf_counter_ns() - start
    selected, info, tree_ns = subject(tree_root, environment)
    marks["dependency_view"] = info
    marks["subject"] = selected
    measure["tree"] = tree_ns
    if stage == "before-test":
        durable_json(root / "interrupted.json", {"state": "before-test", "subject": selected})
        os._exit(78)

    evidence = root / EVIDENCE_FILE
    start = perf_counter_ns()
    record = load(evidence) if evidence.exists() else None
    matched, reason = usable(record, selected)
    measure["evidence"] = perf_counter_ns() - start
    if not matched:
        record, measure["diagnostic"] = diagnose(tree_root, root, selected)
        durable_json(evidence, record)
    else:
        measure["diagnostic"] = 0
    marks["evidence"] = dict(initial=reason, replayed=not matched, verdict=record["verdict"],
                             output=record["stdout"], receipt_hash=record["stdout_sha256"])
    if record["verdict"] != "pass":
        return dict(marks, disposition="hold-test-unverified", lookups=0, requests=0,
                    human="請在選定快照核對實際失敗輸出與變動的來源，取得可驗證 PASS 後再提交。")

    op = operation(selected)
    if previous is not None and previous != op:
        return dict(marks, disposition="hold-different-pending", lookups=0, requests=0,
                    human="請先核對待確認操作的 ID、工作與版本。")
    completed = root / "completed.json"
    receiver = MockReceiver(root / "receiver.sqlite", request["receiver"])
    start = perf_counter_ns()
    prior_ack = load(completed) if completed.exists() else None
    if prior_ack == expected_ack(op):
        result, ack = "known-local-receipt", prior_ack
    else:
        durable_json(pending, op)
        if stage == "before-effect":
            os._exit(77)
        ack = receiver.query(op) if receiver.mode == "lookup-and-dedup" and stage != "after-effect" else None
        if ack is not None:
            result = "matched-receiver-receipt"
        elif receiver.mode in ("lookup-and-dedup", "dedup-only"):
            result, ack = receiver.accept(op)
        else:
            measure["mock"] = perf_counter_ns() - start
            return dict(marks, disposition="hold-receipt-unknown", lookups=0, requests=0, operation=op["id"],
                        human="請提供這個操作 ID 對應的工作、版本與目的端正回條，或可核對的去重契約。")
    if ack != expected_ack(op):
        raise AssertionError("the returned receipt does not bind the authorized operation")
    if stage == "after-effect":
        os._exit(79)
    durable_json(completed, ack)
    measure["mock"] = perf_counter_ns() - start
    return dict(marks, disposition=result, operation=op["id"], ack=ack, lookups=receiver.lookups,
                requests=receiver.writes)


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[2] not in ("resume", "before-test", "before-effect", "after-effect"):
        raise SystemExit("internal mock worker; run demo29.py for the study")
    output = worker(work_dir(sys.argv[1]), sys.argv[2])
    output["run_id"] = os.urandom(16).hex()
    print(wire(output).decode("utf-8"))

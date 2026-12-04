"""Small checks for the evidence and mock-receiver boundaries."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from resume29 import MockReceiver, earlier_subject, expected_ack, history, make_handoff, operation, select, worker
from snapshot29 import LOCK, digest, durable_json, load, receipt, usable


class HandoffTemplateTest(unittest.TestCase):
    def setUp(self):
        self.subject = dict(scope=LOCK["scope"], version=LOCK["decision_version"], git=LOCK["git_commit"],
                            tree="tree-of-sample", runtime="runtime-of-sample", test=LOCK["test_node"])

    def test_both_formats_select_the_approved_revision(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            for method in ("git-text", "versioned"):
                make_handoff(root, method)
                result, data = select(root, method)
                self.assertEqual(result, history()[1])
                self.assertGreater(len(data), 0)

    def test_ambiguous_same_revision_fails_closed(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            rows = history()
            durable_json(root / "handoff.json", [*rows, dict(rows[1], approved=False)])
            self.assertIsNone(select(root, "versioned")[0])
            make_handoff(root, "git-text")
            path = root / "handoff.txt"
            data = path.read_text()
            row = data.splitlines()[1]
            path.write_text(data + row.replace("approval yes", "approval no") + "\n")
            self.assertIsNone(select(root, "git-text")[0])

    def test_stale_or_tampered_pass_is_rejected(self):
        passing = receipt(self.subject, "pass", 0, "1 passed in 0.1s\n")
        self.assertEqual(usable(passing, self.subject), (True, "bound"))
        changed = dict(self.subject, tree="different")
        self.assertEqual(usable(passing, changed), (False, "dependency-or-scope-mismatch"))
        bad_stdout = dict(passing, stdout="changed")
        self.assertEqual(usable(bad_stdout, self.subject), (False, "bad-stdout-digest"))
        skipped = receipt(self.subject, "pass", 0, "1 skipped in 0.1s\n")
        self.assertEqual(usable(skipped, self.subject), (False, "no-verifiable-test-outcome"))

    def test_stable_key_is_bound_to_exact_effect(self):
        with TemporaryDirectory() as temp:
            path = Path(temp) / "mock.sqlite"
            MockReceiver.new(path)
            op = operation(self.subject)
            receiver = MockReceiver(path, "lookup-and-dedup")
            self.assertIsNone(receiver.query(op))
            self.assertEqual(receiver.accept(op), ("applied", expected_ack(op)))
            other = MockReceiver(path, "dedup-only")
            self.assertEqual(other.accept(op), ("dedup", expected_ack(op)))
            unsafe = dict(op, payload="different", payload_hash=digest(b"different"))
            with self.assertRaisesRegex(ValueError, "different bound payload"):
                other.accept(unsafe)
            self.assertEqual(MockReceiver.readback(path)["effects"], 1)

    def test_opaque_recipient_has_no_send_or_query(self):
        with TemporaryDirectory() as temp:
            path = Path(temp) / "mock.sqlite"
            MockReceiver.new(path)
            receiver = MockReceiver(path, "none")
            op = operation(self.subject)
            with self.assertRaises(ValueError):
                receiver.query(op)
            with self.assertRaises(ValueError):
                receiver.accept(op)
            self.assertEqual(MockReceiver.readback(path)["effects"], 0)


    def historical_fixture(self, root, receiver):
        durable_json(root / "request.json", {"method": "versioned", "snapshot": "fixed",
                                            "receiver": receiver, "git_dir": "not-needed-by-history"})
        make_handoff(root, "versioned")
        old_subject = dict(self.subject, version=1)
        old = operation(old_subject)
        current = operation(self.subject)
        durable_json(root / "pending.json", old)
        durable_json(root / "completed.json", expected_ack(current))
        durable_json(root / "test-receipt.json", receipt(old_subject, "pass", 0, "1 passed in 0.1s\n"))
        path = root / "receiver.sqlite"
        MockReceiver.new(path)
        return old, current, MockReceiver(path, "dedup-only")

    def test_historical_archive_survives_exit_before_clearing_pending(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            old, current, receiver = self.historical_fixture(root, "lookup-and-dedup")
            receiver.accept(old)
            receiver.accept(current)
            first = worker(root, "resume")
            self.assertEqual((first["historical_source"], first["lookups"], first["requests"]), ("receiver", 1, 0))
            archive = root / first["history_record"]
            self.assertEqual(load(archive)["receipt"], expected_ack(old))
            self.assertEqual(load(archive)["test_receipt"], load(root / "test-receipt.json"))
            self.assertFalse((root / "pending.json").exists())
            # Restart with the durable archive and the original pending slot still present.
            durable_json(root / "pending.json", old)
            durable_json(root / "request.json", dict(load(root / "request.json"), receiver="none"))
            second = worker(root, "resume")
            self.assertEqual((second["historical_source"], second["lookups"], second["requests"]), ("history", 0, 0))
            self.assertTrue(second["pending_retired"])
            self.assertEqual(first["ack"], second["ack"])
            self.assertEqual(load(root / "completed.json"), expected_ack(current))
            self.assertEqual(MockReceiver.readback(receiver.path)["effects"], 2)

    def test_historical_same_id_different_payload_does_not_confirm(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            old, current, receiver = self.historical_fixture(root, "lookup-and-dedup")
            receiver.accept(dict(old, payload="different", payload_hash=digest(b"different")))
            receiver.accept(current)
            outcome = worker(root, "resume")
            self.assertEqual(outcome["disposition"], "hold-historical-conflict")
            self.assertEqual((outcome["lookups"], outcome["requests"]), (1, 0))
            self.assertEqual(load(root / "pending.json"), old)
            self.assertEqual(load(root / "completed.json"), expected_ack(current))
            self.assertFalse((root / "history").exists())
            self.assertEqual(MockReceiver.readback(receiver.path)["effects"], 2)

    def test_only_an_exact_earlier_operation_in_scope_enters_history(self):
        choice = history()[1]
        valid_subject = dict(self.subject, version=1)
        self.assertEqual(earlier_subject(operation(valid_subject), choice), valid_subject)
        self.assertIsNone(earlier_subject(operation(self.subject), choice))
        self.assertIsNone(earlier_subject(operation(dict(valid_subject, scope="different-work")), choice))
        fake = dict(operation(valid_subject), id="different-ID")
        self.assertIsNone(earlier_subject(fake, choice))


if __name__ == "__main__":
    unittest.main()

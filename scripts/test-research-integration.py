#!/usr/bin/env python3
"""Exercise the public integration gate against the real rank-four case and rejected changes."""

import copy
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parent.parent
GATE = ROOT / "scripts/check-research-integration.py"
CASE = ROOT / "research/rank-four-segment-orders/integration"


def dump(path, value):
    path.write_text(json.dumps(value), encoding="utf-8")


def gate(root, tool, manifest, lock=None):
    argv = [sys.executable, "-B", str(tool), str(manifest)]
    if lock is not None:
        argv.extend(["--lock", str(lock)])
    return subprocess.run(argv, cwd=root, capture_output=True, text=True, timeout=30)


class RankFourGateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = json.loads((CASE / "manifest.json").read_text())
        cls.lock = json.loads((CASE / "claim-lock.json").read_text())

    def candidates(self):
        return copy.deepcopy(self.manifest), copy.deepcopy(self.lock)

    def reject(self, manifest, lock, diagnostic, *, runs_replay=False):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            changed, gate_lock = folder / "manifest.json", folder / "claim-lock.json"
            dump(changed, manifest)
            dump(gate_lock, lock)
            result = gate(ROOT, GATE, changed)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn(diagnostic, result.stderr)
        self.assertEqual("Replay " in result.stderr, runs_replay)
        self.assertEqual(result.stdout, "")

    def test_real_case_runs_both_hypergraph_decisions_and_sign_replay(self):
        result = gate(ROOT, GATE, CASE / "manifest.json")
        self.assertEqual(result.returncode, 0, result.stderr)
        accepted = json.loads(result.stdout)
        self.assertEqual(accepted["status"], "PASS")
        self.assertEqual(accepted["checks"], 3)
        self.assertEqual(accepted["baseline"], self.lock["baseline"])
        self.assertEqual(accepted["stages"], ["normalize", "sparse-and-dense", "high-cuts",
                                              "low-cuts", "combine"])
        replays = {row["id"]: row for row in accepted["replays"]}
        self.assertEqual(replays["positive-cli"]["result"],
                         {"branch": "dense_essential_4_cut", "realizable": True})
        self.assertEqual(replays["negative-cli"]["result"],
                         {"branch": "seven_support_obstruction", "realizable": False})
        self.assertIn("seven-lines-independent-signs", replays)

    def test_missing_lemma_even_if_manifest_references_removed(self):
        m, lock = self.candidates()
        removed = "one-contact-deletion"
        del m["lemmas"][removed]
        for lemma in m["lemmas"].values():
            lemma["requires"] = [name for name in lemma["requires"] if name != removed]
        for stage in m["stages"]:
            for field in ("takes", "gives"):
                stage[field] = [name for name in stage[field] if name != removed]
        self.reject(m, lock, f"missing lemma(s): {removed}")

    def test_missing_direct_dependency(self):
        m, lock = self.candidates()
        m["lemmas"]["four-cut-gluing"]["requires"].remove("one-contact-deletion")
        self.reject(m, lock, "four-cut-gluing: prerequisites differ from the locked graph")

    def test_cycle(self):
        m, lock = self.candidates()
        m["lemmas"]["model-equivalence"]["requires"].append("decision-time")
        self.reject(m, lock, "cyclic proof dependencies")

    def test_wrong_baseline(self):
        m, lock = self.candidates()
        m["baseline"] = "0" * 40
        self.reject(m, lock, "baseline version mismatch")

    def test_stale_stage(self):
        m, lock = self.candidates()
        m["stages"][3]["revision"] = "0" * 40
        self.reject(m, lock, "stage low-cuts: version mismatch")

    def test_stage_before_prerequisite(self):
        m, lock = self.candidates()
        m["stages"][2], m["stages"][3] = m["stages"][3], m["stages"][2]
        self.reject(m, lock, "handoff input not yet delivered")

    def test_replaced_theorem(self):
        m, lock = self.candidates()
        m["claim"]["statement"] = m["claim"]["statement"].replace("rank at most four", "rank at most five")
        self.reject(m, lock, "locked claim changed")

    def test_erased_scope_boundary(self):
        m, lock = self.candidates()
        m["claim"]["limits"].pop()
        self.reject(m, lock, "locked claim changed")

    def test_assembly_drops_input(self):
        m, lock = self.candidates()
        m["assembly"]["takes"].remove("four-cut-gluing")
        self.reject(m, lock, "assembly changed its locked inputs")

    def test_finite_results_cannot_supply_a_written_lemma(self):
        m, lock = self.candidates()
        only = next(ref for ref in m["lemmas"]["four-cut-gluing"]["evidence"] if ref["kind"] == "exact")
        only["kind"] = "paper"
        m["lemmas"]["four-cut-gluing"]["evidence"] = [only]
        self.reject(m, lock, "written proof evidence needs a labeled TeX source")

    def test_review_for_another_pdf(self):
        m, lock = self.candidates()
        lock["acceptance"]["review"] = (
            "research/rank-four-segment-orders/laman-directions/low-private-trail/REVIEW.md")
        self.reject(m, lock, "independent review does not name the pinned PDF hash")

    def test_unpinned_script_not_executed(self):
        m, lock = self.candidates()
        lock["acceptance"]["checks"]["positive-cli"]["script"] = "scripts/test-claim-index.py"
        self.reject(m, lock, "not in reviewed baseline: scripts/test-claim-index.py")

    def test_failed_replay_is_not_a_pass(self):
        m, lock = self.candidates()
        lock["acceptance"]["checks"]["positive-cli"]["expect"]["json"]["realizable"] = False
        self.reject(m, lock, "positive-cli: unexpected JSON result", runs_replay=True)


class SnapshotTests(unittest.TestCase):
    def test_modified_baseline_bytes_are_rejected_without_changing_the_case_repo(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            tool = root / GATE.name
            shutil.copyfile(GATE, tool)
            # Only a structural fixture. The actual proof artifacts are exercised above.
            paper = r"\begin{theorem}\label{thm:fixture}" "\n1 + 1 = 2.\n" r"\end{theorem}" "\n"
            pdf = b"hash control"
            (root / "paper.tex").write_text(paper)
            (root / "paper.pdf").write_bytes(pdf)
            (root / "review.md").write_text(f"Final PDF SHA-256 \x60{hashlib.sha256(pdf).hexdigest()}\x60.\n")
            (root / "decide.py").write_text('print("{\\"answer\\": true}")\n')
            git = ["git", "-c", "core.hooksPath=/dev/null",
                   "-c", "user.name=Workflow Test", "-c", "user.email=workflow-test@example.invalid"]
            subprocess.run([*git, "init", "-q"], cwd=root, check=True, capture_output=True)
            subprocess.run([*git, "add", "paper.tex", "paper.pdf", "review.md", "decide.py"],
                           cwd=root, check=True)
            subprocess.run([*git, "commit", "-qm", "test fixture"], cwd=root, check=True)
            baseline = subprocess.check_output([*git, "rev-parse", "HEAD"], cwd=root, text=True).strip()
            lock = {"schema_version": 1, "baseline": baseline,
                    "baseline_paths": ["paper.tex", "paper.pdf", "review.md", "decide.py"], "fixtures": {},
                    "claim": {"id": "fixture.test", "source": "paper.tex", "label": "thm:fixture",
                              "limits": ["Hash control only."]},
                    "dependencies": {"addition": []}, "assembly_inputs": ["addition"],
                    "acceptance": {"pdf": "paper.pdf", "review": "review.md", "implementation": "decide.py",
                                   "checks": {"addition": {"tier": "core", "script": "decide.py", "args": [],
                                                           "expect": {"json": {"answer": True}}}}}}
            m = {"schema_version": 1, "baseline": baseline,
                 "claim": {"id": "fixture.test", "statement": "1 + 1 = 2.", "limits": ["Hash control only."]},
                 "lemmas": {"addition": {"requires": [], "handoff": "The fixture result.",
                                         "evidence": [{"path": "paper.tex", "kind": "paper",
                                                       "label": "thm:fixture", "coverage": "Fixture only."}]}},
                 "stages": [{"id": "add", "revision": baseline, "takes": [], "gives": ["addition"],
                             "note": "Fixture stage."}],
                 "assembly": {"claim": "fixture.test", "takes": ["addition"]}}
            manifest, lock_path = root / "manifest.json", root / "claim-lock.json"
            dump(manifest, m)
            dump(lock_path, lock)
            # The reusable command takes its repo root relative to scripts/.
            (root / "scripts").mkdir()
            tool = tool.rename(root / "scripts" / tool.name)
            valid = gate(root, tool, manifest)
            self.assertEqual(valid.returncode, 0, valid.stderr)
            (root / "paper.pdf").write_bytes(b"another version")
            drifted = gate(root, tool, manifest)
            self.assertEqual(drifted.returncode, 1)
            self.assertIn("version mismatch against", drifted.stderr)
            self.assertIn("paper.pdf", drifted.stderr)
            self.assertNotIn("Replay ", drifted.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)

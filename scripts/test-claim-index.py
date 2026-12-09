#!/usr/bin/env python3
"""Regression controls for claim scope, completeness and executable evidence."""

import importlib.util
from decimal import Decimal
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest


spec = importlib.util.spec_from_file_location(
    "check_claim_index", Path(__file__).with_name("check-claim-index.py"))
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


RELU_ANCHOR = "research/width-two-relu/README.md"
NARROW_ANCHOR = "research/narrow-relu-verification/README.md"
QUANT_ANCHOR = "research/representation-quantization/README.md"


class ClaimIndexTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        fixture_markers = {
            RELU_ANCHOR: "<!-- claim: RELU2.PROOF lean -->\n<!-- claim: RELU2.PAPER paper -->\n",
            NARROW_ANCHOR: "<!-- claim: NARROW.PAPER paper -->\n",
            QUANT_ANCHOR: "<!-- claim: QUANT.REPLAY empirical -->\n<!-- claim: BRIDGE.PROOF lean-and-exact -->\n",
        }
        for anchor in checker.ANCHORS:
            path = self.root / anchor
            path.parent.mkdir(parents=True)
            path.write_text(fixture_markers[anchor], encoding="utf-8")
            (path.parent / "paper.tex").write_text(
                "\\begin{theorem}\\label{thm:fixture}\n% \\label{thm:commented}\n",
                encoding="utf-8",
            )
            (path.parent / "Test.lean").touch()
            (path.parent / "Other.lean").touch()
            (path.parent / "evidence.py").touch()
        (self.root / "research/fixture.json").write_text(
            '{"counts":{"test_n":908,"complete":true},"metric":0.123456789012345678901}',
            encoding="utf-8",
        )
        self.data = {"version": 1, "claims": [
            self.claim("RELU2.PAPER", "paper", depends_on=["RELU2.PROOF"]),
            self.claim("QUANT.REPLAY", "empirical", anchor=QUANT_ANCHOR, observations={
                "file": "research/fixture.json", "checks": [
                    {"path": ["counts", "test_n"], "equals": 908},
                    {"path": ["counts", "complete"], "equals": True},
                    {"path": ["metric"], "equals": Decimal("0.123456789012345678901")},
                ],
            }),
            self.claim("RELU2.PROOF", "lean", lean=["Test.reused"]),
            self.claim("BRIDGE.PROOF", "lean-and-exact", anchor=QUANT_ANCHOR,
                       lean=["Test.specialization"], depends_on=["RELU2.PROOF"]),
            self.claim("NARROW.PAPER", "paper", anchor=NARROW_ANCHOR,
                       depends_on=["RELU2.PAPER"]),
        ]}
        self.output = (
            "research/ClaimContracts.lean:20:0: info: claim-contract RELU2.PROOF Test.reused\n"
            "claim-contract BRIDGE.PROOF Test.specialization\n"
            "claim-uses Test.specialization Test.reused\n"
        )

    def claim(self, claim_id, scope, anchor=RELU_ANCHOR, **overrides):
        folder = Path(anchor).parent
        evidence = ["python3", "-B", str(folder / "evidence.py")]
        source = folder / "paper.tex"
        label = "thm:fixture"
        if scope == "lean-and-exact":
            evidence.extend(["check", "research/fixture.json"])
        replay = [evidence]
        if scope in checker.FORMAL:
            source = folder / "Test.lean"
            label = None
            replay.insert(0, list(checker.LEAN_COMMAND))
        return {
            "id": claim_id, "scope": scope, "anchor": anchor,
            "statement": "Explicit claim", "coverage": "Restricted coverage",
            "source": str(source), "paper_label": label,
            "lean": [], "depends_on": [],
            "replay": replay, "artifacts": ["research/fixture.json"],
            **overrides,
        }

    def validated(self):
        return checker.validate_index(self.root, self.data)

    def test_valid_index_orders_dependencies_and_deduplicates_replays(self):
        claims = self.validated()
        ids = [claim["id"] for claim in claims]
        self.assertLess(ids.index("RELU2.PROOF"), ids.index("RELU2.PAPER"))
        self.assertEqual(checker.check_contracts(claims, self.output), (2, 1))
        commands = list(checker.replay_commands(claims))
        self.assertEqual(len(commands), 4)
        self.assertEqual(commands.count(tuple(self.data["claims"][0]["replay"][0])), 1)

    def test_missing_claim(self):
        del self.data["claims"][1]
        with self.assertRaisesRegex(ValueError, r"missing \['QUANT\.REPLAY'\]"):
            self.validated()

    def test_unanchored_claim(self):
        self.data["claims"].append(self.claim("RELU2.EXTRA", "lean", lean=["Test.extra"]))
        with self.assertRaisesRegex(ValueError, r"extra \['RELU2\.EXTRA'\]"):
            self.validated()

    def test_duplicate_claim_or_anchor(self):
        self.data["claims"].append(self.data["claims"][0])
        with self.assertRaisesRegex(ValueError, "duplicate indexed claim"):
            self.validated()
        self.data["claims"].pop()
        file = self.root / QUANT_ANCHOR
        file.write_text(file.read_text() + "<!-- claim: RELU2.PROOF lean -->\n")
        with self.assertRaisesRegex(ValueError, "duplicate anchor"):
            self.validated()

    def test_empirical_cannot_be_relabelled_as_lean(self):
        self.data["claims"][1] = self.claim("QUANT.REPLAY", "lean", anchor=QUANT_ANCHOR,
                                          lean=["Test.reused"])
        with self.assertRaisesRegex(ValueError, "scope disagrees"):
            self.validated()
        self.data["claims"][1].update(scope="empirical")
        with self.assertRaisesRegex(ValueError, "Lean declarations disagree"):
            self.validated()

    def test_wrong_empirical_observation(self):
        observations = self.data["claims"][1]["observations"]["checks"]
        for index, wrong_value in ((0, 909), (1, 1), (2, Decimal("0.123456789012345678902"))):
            with self.subTest(index=index):
                saved = observations[index]["equals"]
                observations[index]["equals"] = wrong_value
                with self.assertRaisesRegex(ValueError, "observations: .* expected"):
                    self.validated()
                observations[index]["equals"] = saved

    def test_missing_and_misplaced_empirical_observations(self):
        observations = self.data["claims"][1].pop("observations")
        with self.assertRaisesRegex(ValueError, "observations: expected a file and checks"):
            self.validated()
        self.data["claims"][1]["observations"] = observations
        self.data["claims"][0]["observations"] = observations
        with self.assertRaisesRegex(ValueError, "observations require empirical scope"):
            self.validated()

    def test_wrong_anchor(self):
        self.data["claims"][0]["anchor"] = QUANT_ANCHOR
        with self.assertRaisesRegex(ValueError, "anchor or scope disagrees"):
            self.validated()

    def test_nonexistent_or_commented_tex_label(self):
        for label in ("thm:bad", "thm:commented"):
            with self.subTest(label=label):
                self.data["claims"][0]["paper_label"] = label
                with self.assertRaisesRegex(ValueError, "missing TeX paper label"):
                    self.validated()

    def test_wrong_repository_path(self):
        self.data["claims"][0]["artifacts"] = ["research/../README.md"]
        with self.assertRaisesRegex(ValueError, "canonical repository-relative file path"):
            self.validated()

    def test_unknown_dependency_and_cycle(self):
        self.data["claims"][2]["depends_on"] = ["RELU2.UNKNOWN"]
        with self.assertRaisesRegex(ValueError, "unknown dependencies"):
            self.validated()
        self.data["claims"][2]["depends_on"] = ["RELU2.PAPER"]
        with self.assertRaisesRegex(ValueError, "claim dependency cycle"):
            self.validated()

    def test_wrong_existing_lean_declaration(self):
        self.data["claims"][2]["lean"] = ["Test.specialization"]
        with self.assertRaisesRegex(ValueError, "Lean contract mismatch"):
            checker.check_contracts(self.validated(), self.output)

    def test_wrong_lean_source(self):
        proof = self.data["claims"][2]
        proof["source"] = str(Path(proof["source"]).with_name("Other.lean"))
        with self.assertRaisesRegex(ValueError, "Lean declaration namespace disagrees with source"):
            self.validated()

    def test_omitted_lean_dependency(self):
        self.data["claims"][3]["depends_on"] = []
        with self.assertRaisesRegex(ValueError, r"Lean dependency mismatch.*extra .*BRIDGE\.PROOF"):
            checker.check_contracts(self.validated(), self.output)

    def test_unverified_lean_dependency(self):
        self.data["claims"][3]["depends_on"] = []
        self.data["claims"][2]["depends_on"] = ["BRIDGE.PROOF"]
        with self.assertRaisesRegex(ValueError, r"Lean dependency mismatch.*missing .*RELU2\.PROOF"):
            checker.check_contracts(self.validated(), self.output)

    def test_incomplete_duplicate_and_malformed_lean_output(self):
        claims = self.validated()
        for transcript, error in (
                ("", "Lean contract mismatch"),
                (self.output * 2, "duplicate Lean contract"),
                (self.output + "info: claim-contract malformed\n", "malformed Lean contract")):
            with self.subTest(error=error):
                with self.assertRaisesRegex(ValueError, error):
                    checker.check_contracts(claims, transcript)

    def test_empty_replay(self):
        self.data["claims"][0]["replay"] = []
        with self.assertRaisesRegex(ValueError, "at least one replay command"):
            self.validated()

    def test_unscoped_replay(self):
        for argv in (["python3", "-c", "pass"], ["python3", "-B", "/tmp/evidence.py"],
                     ["python3", "-B", "research/../scripts/evidence.py"]):
            with self.subTest(argv=argv):
                self.data["claims"][0]["replay"] = [argv]
                with self.assertRaisesRegex(ValueError, "replay (must run|script)"):
                    self.validated()

    def test_replay_must_cover_claim_scope(self):
        proof = self.data["claims"][2]
        proof["replay"] = self.data["claims"][0]["replay"]
        with self.assertRaisesRegex(ValueError, "formal scope requires the Lean contract replay"):
            self.validated()
        proof["scope"] = "lean-and-exact"
        proof["replay"] = [list(checker.LEAN_COMMAND)]
        with self.assertRaisesRegex(ValueError, "lean-and-exact scope requires an evidence replay"):
            self.validated()

    def test_cross_topic_replay_cannot_replace_exact_evidence(self):
        bridge = self.data["claims"][3]
        bridge["replay"][1] = self.data["claims"][0]["replay"][0]
        with self.assertRaisesRegex(ValueError, "replay script must be under the source or anchor folder"):
            self.validated()

class PilotReplayTests(unittest.TestCase):
    def setUp(self):
        self.data = checker.load_json(checker.ROOT / checker.INDEX)

    def claim(self, claim_id):
        return next(claim for claim in self.data["claims"] if claim["id"] == claim_id)

    def test_losing_discrete_replay_rejected(self):
        replay = self.claim("RELU2.DOMAIN-SEPARATION")["replay"]
        replay.remove(["python3", "-B", "research/width-two-relu/check_discrete.py"])
        with self.assertRaisesRegex(ValueError, "required evidence replay mismatch.*check_discrete.py"):
            checker.validate_index(checker.ROOT, self.data)

    def test_overwriting_instead_of_checking_certificate_rejected(self):
        self.claim("BRIDGE.AXIS-THRESHOLD")["replay"][1][3] = "generate"
        with self.assertRaisesRegex(ValueError, "required evidence replay mismatch.*generate"):
            checker.validate_index(checker.ROOT, self.data)


if __name__ == "__main__":
    unittest.main()

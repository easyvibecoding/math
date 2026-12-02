from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check import DEMOS, examine, read_case
from replacements import Query, make_plan
from runtime import BertRuntime, SEQUENCE_LENGTH


class ReplacementTests(unittest.TestCase):
    def test_spans_and_duplicates(self):
        query = Query.parse("A\tb  c.", {"3": ["new phrase", ""], "1": ["a", "A", "a"]})
        self.assertEqual(query.counts_by_distance(), [1, 3, 2])
        candidates = list(make_plan(query, "exhaustive").candidates())
        self.assertEqual([len(candidate.edits) for candidate in candidates], [0, 1, 1, 1, 2, 2])
        self.assertEqual(candidates[-2].text, "a\tb  new phrase")
        self.assertEqual(candidates[-1].text, "a\tb  ")

    def test_case_partition_covers_the_product_with_minimum_representatives(self):
        query = Query.parse("Good film.", {"1": ["GOOD", "bad", "BAD"], "2": ["FILM.", "movie."]})
        raw = list(make_plan(query, "exhaustive").candidates())
        plan = make_plan(query, "auto")
        self.assertEqual(plan.method, "case-partition")
        self.assertEqual(plan.representatives, 4)
        self.assertEqual(sum(item.size for item in plan.candidates()), len(raw))
        for candidate in plan.candidates():
            items = [item for item in raw if item.text.lower() == candidate.text.lower()]
            self.assertEqual(candidate.size, len(items))
            self.assertEqual(len(candidate.edits), min(len(item.edits) for item in items))

    def test_unsupported_domain_goes_to_exhaustive(self):
        for sentence, alternative in (("Café good.", "CAFE"), ("[MASK] good.", "[mask]"),
                                      ("Good film.", "[MASK]"), ("Good\tfilm.", "GOOD")):
            with self.subTest(sentence=sentence, alternative=alternative):
                query = Query.parse(sentence, {"1": [alternative]})
                self.assertEqual(make_plan(query, "auto").reason, "outside_ascii_case_domain")

    def test_reject_invalid_position_and_type(self):
        for replacements in ({"0": ["film"]}, {"9": ["film"]}, {"2": "film"}, {"2": [42]}):
            with self.subTest(replacements=replacements), self.assertRaises(ValueError):
                Query.parse("Good stuff", replacements)

    def test_json_cannot_silently_drop_duplicate_positions(self):
        with TemporaryDirectory() as folder:
            file = Path(folder) / "case.json"
            file.write_text(
                '{"sentence":"Good stuff","replacements":{"1":["Bad"],"1":["Fine"]}}',
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "重複"):
                read_case(file)


class RealModelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runtime = BertRuntime()

    def demo(self, key, **settings):
        sentence, alternatives, budget = DEMOS[key]
        return examine(Query.parse(sentence, alternatives), self.runtime, budget=budget, **settings)

    def test_stable_checks_every_assignment(self):
        result = self.demo("stable")
        self.assertEqual(result["status"], "stable")
        self.assertEqual(result["coverage"]["checked_assignments"], 27)
        self.assertGreater(result["lowest_checked_margin_for_original_label"], 0)

    def test_flip_requires_two_changes(self):
        result = self.demo("flip")
        self.assertEqual(result["status"], "flip")
        self.assertEqual(result["original"]["label"], "POSITIVE")
        witness = result["witness"]
        self.assertEqual(witness["text"], "The movie was uneven and slow.")
        self.assertEqual(witness["score"]["label"], "NEGATIVE")
        self.assertEqual(witness["minimum_changed_positions"], 2)
        self.assertEqual(witness["smaller_assignments_verified"], 3)
        singles, _ = self.runtime.score(["The movie was uneven and fun.", "The movie was good and slow."])
        self.assertTrue(all(score.label == "POSITIVE" for score in singles))

    def test_budget_unknown_even_with_a_flip_outside_its_prefix(self):
        result = self.demo("unknown")
        self.assertEqual(result["status"], "unknown")
        self.assertEqual(result["coverage"]["checked_assignments"], 2)
        self.assertEqual(result["coverage"]["total_assignments"], 4)
        self.assertIsNone(result["witness"])

    def test_case_only_family_can_close_on_original_inference(self):
        query = Query.parse("Great film!", {"1": ["GREAT", "great"], "2": ["FILM!", "Film!"]})
        result = examine(query, self.runtime, budget=0)
        self.assertEqual(result["status"], "stable")
        self.assertEqual(result["coverage"]["checked_assignments"], 9)
        self.assertEqual(result["coverage"]["checked_representatives"], 1)
        distinct = examine(query, self.runtime, budget=0, method="exhaustive")
        self.assertEqual(distinct["status"], "unknown")
        self.assertEqual(distinct["coverage"]["checked_assignments"], 1)

    def test_encoder_case_equivalence_and_batch_context(self):
        texts = [f"{first} was {second}." for first, second in product(
            ("The movie", "THE MOVIE", "the MOVIE"), ("good", "GOOD", "Good")
        )]
        rows = self.runtime.encode(texts)
        self.assertTrue(all(row == rows[0] for row in rows))
        scores, _ = self.runtime.score(texts)
        shifted, _ = self.runtime.score(["Bad!", *texts, "It was only okay.", "The movie was terrible."])
        self.assertTrue(all(score == scores[0] for score in scores + shifted[1:-2]))

    def test_long_input_is_rejected_before_truncation(self):
        with self.assertRaises(ValueError):
            self.runtime.encode(["good " * SEQUENCE_LENGTH])


if __name__ == "__main__":
    unittest.main()

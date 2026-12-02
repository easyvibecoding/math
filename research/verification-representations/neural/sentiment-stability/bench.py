"""Compare full enumeration and exact case partition on identical text families."""

import argparse
import json
import platform
from pathlib import Path
from statistics import median
from time import perf_counter

from check import DEMOS, SCAN_WINDOW, examine
from replacements import Query
from runtime import BertRuntime, DEFAULT_MODEL_DIR


SENTENCE = DEMOS["stable"][0]
DISTINCT = {
    "1": ["This", "That", "Our"],
    "2": ["film", "feature", "picture"],
    "4": ["wonderful", "outstanding", "brilliant"],
    "6": ["really", "truly", "thoroughly"],
}
CASE_RICH = {
    "1": ["THE", "the", "This", "THIS", "this"],
    "2": ["MOVIE", "Movie", "film", "FILM", "Film"],
    "4": ["EXCELLENT", "Excellent", "wonderful", "WONDERFUL", "Wonderful"],
    "6": ["GENUINELY", "Genuinely", "really", "REALLY", "Really"],
}
CASES = {
    **DEMOS,
    "distinct-256": (SENTENCE, DISTINCT, None),
    "case-rich-1296": (SENTENCE, CASE_RICH, None),
    "case-rich-budget15": (SENTENCE, CASE_RICH, 15),
}
EXPECTED = {
    "stable": ("stable", 27, "stable", 27),
    "flip": ("flip", 4, "flip", 4),
    "unknown": ("unknown", 2, "unknown", 2),
    "distinct-256": ("stable", 256, "stable", 256),
    "case-rich-1296": ("stable", 1296, "stable", 1296),
    "case-rich-budget15": ("unknown", 16, "stable", 1296),
}
METHODS = {
    "exhaustive": {"method": "exhaustive"},
    "packed_exhaustive": {"method": "exhaustive", "packed": True},
    "case_partition_when_eligible": {"method": "auto"},
}


def measure(query, runtime, budget, repeats, *, reverse=False):
    names = tuple(reversed(METHODS)) if reverse else tuple(METHODS)
    snapshots = {}
    times = {name: [] for name in names}
    for repetition in range(-1, repeats):
        offset = repetition % len(names)
        order = names[offset:] + names[:offset]
        for name in order:
            start = perf_counter()
            result = examine(query, runtime, budget=budget, complete=True, **METHODS[name])
            elapsed = (perf_counter() - start) * 1000
            if repetition >= 0:
                times[name].append(elapsed)
            if snapshots.setdefault(name, result) != result:
                raise RuntimeError(f"{name} gave inconsistent decisions or logits across repeats")
    return {
        name: {
            **snapshots[name],
            "milliseconds": times[name],
            "median_ms": median(times[name]),
            "mad_ms": median(abs(x - median(times[name])) for x in times[name]),
        }
        for name in names
    }


def readback(name, results):
    base = results["exhaustive"]
    packed = results["packed_exhaustive"]
    auto = results["case_partition_when_eligible"]
    actual = (base["status"], base["coverage"]["checked_assignments"],
              auto["status"], auto["coverage"]["checked_assignments"])
    if actual != EXPECTED[name]:
        raise RuntimeError(f"{name} decisions or coverage changed: {actual!r}")
    witnesses = [value["witness"] for value in results.values()]
    if name == "flip" and not all(item and item["minimum_changed_positions"] == 2 for item in witnesses):
        raise RuntimeError("flip fixture ceased to have minimum distance two")
    if (packed["status"] != base["status"] or
            packed["coverage"]["checked_assignments"] != base["coverage"]["checked_assignments"]):
        raise RuntimeError(f"{name} packed batching disagrees with the canonical-slot baseline")
    if auto["status"] == base["status"] and (
        auto["original"] != base["original"] or
        auto["witness"] != base["witness"] or
        auto["lowest_checked_margin_for_original_label"] != base["lowest_checked_margin_for_original_label"]
    ):
        raise RuntimeError(f"{name} exact case partition changed a verified result")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model-dir", type=Path, default=DEFAULT_MODEL_DIR)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    start = perf_counter()
    runtime = BertRuntime(args.model_dir)
    startup_ms = (perf_counter() - start) * 1000
    runtime.score(["The movie was good."])
    report = {
        "environment": {
            "platform": platform.platform(), "python": platform.python_version(),
            "runtime": runtime.describe(),
        },
        "protocol": {
            "repeats": args.repeats, "model_startup_ms_excluding_interpreter": startup_ms,
            "scan_window": SCAN_WINDOW,
            "method_order": "one full warmup per method, then cyclic rotation; alternating base order by case",
            "timed": "plan, candidate generation, tokenization, fixed-shape CPU inference and result assembly",
            "full_scan_within_budget": True,
            "packed_schedule": "reference with dense fixed-size batches and no canonical slot routing",
        },
        "cases": {},
    }
    for index, (name, (sentence, replacements, budget)) in enumerate(CASES.items()):
        query = Query.parse(sentence, replacements)
        results = measure(query, runtime, budget, args.repeats, reverse=bool(index % 2))
        readback(name, results)
        report["cases"][name] = results
    output = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.write_text(output, encoding="utf-8")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()

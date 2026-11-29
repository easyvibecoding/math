"""Render manuscript tables and plot coordinates from the archived timing runs."""

import json
from math import ceil
from pathlib import Path
from statistics import mean


HERE = Path(__file__).resolve().parent
SEEDS = (117031, 117089)


def lookup(dataset, workload, overrides):
    return next(item for item in dataset["rows"]
                if item["workload"] == workload and item["overrides"] == overrides)


def fastest(row, *, amps=False):
    return min(value for method, value in row["p50_us"].items()
               if (method.startswith("amps_") if amps else method != "template"))


def interval(values, digits=1):
    low, high = (f"{x:.{digits}f}" for x in (min(values), max(values)))
    return low if low == high else f"{low}--{high}"


def command(name, value):
    print("\\newcommand{\\" + name + "}{" + value + "}")


def main():
    runs = [json.loads((HERE / f"amps-run-{seed}.json").read_text()) for seed in SEEDS]
    pg1 = [run["datasets"]["ibmpg1"] for run in runs]
    pg2 = [run["datasets"]["ibmpg2"] for run in runs]
    cases = (0, 4, 16, 32, 64)
    for suffix, overrides in (("Zero", 0), ("Four", 4)):
        rows = [lookup(d, "shared-scale", overrides) for d in pg2]
        command(f"PGTwo{suffix}Speed", interval(
            [fastest(row) / row["p50_us"]["template"] for row in rows], 2
        ))
        command(f"PGTwo{suffix}BreakEven", interval([
            ceil(d["setup_seconds"]["template"] * 1e6 /
                 (mean(row["timings_us"]["patch_refactor"]) - mean(row["timings_us"]["template"])))
            for d, row in zip(pg2, rows)
        ], 0))
    for suffix, data in (("One", pg1), ("Two", pg2)):
        rows = [lookup(data[0], "shared-scale", n) for n in cases]
        command(f"PG{suffix}Curve", " ".join(
            f"({j},{fastest(row) / row['p50_us']['template']:.4f})" for j, row in enumerate(rows)
        ))

    print(r"\newcommand{\PGTwoRows}{%")
    for n in cases:
        rows = [lookup(d, "shared-scale", n) for d in pg2]
        fields = [
            str(n), interval([row["p50_us"]["template"] for row in rows]),
            interval([row["p95_us"]["template"] for row in rows]),
            interval([fastest(row) for row in rows]),
            interval([fastest(row, amps=True) for row in rows], 0),
            interval([fastest(row) / row["p50_us"]["template"] for row in rows], 2),
        ]
        print(" & ".join(fields) + r" \\")
    print("}")


if __name__ == "__main__":
    main()

"""Render LaTeX macros and rows from the recorded benchmark and verifier."""

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
LABELS = {"ibmpg1": "IBM PG1", "ibmpg2": "IBM PG2", "belgium_osm": "Belgium"}


def read(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"))


def results(data):
    return data["workloads"]["all"]["methods"]


def interval(entries, decimals):
    low, high = (f"{end:,.{decimals}f}" for end in (min(entries), max(entries)))
    return low if low == high else f"{low}--{high}"


def macro(name, value):
    return f"\\newcommand{{\\{name}}}{{{value}}}"


def ratios(partition):
    return [
        results(row)[row["fastest_single_reference"]]["mean_us"] / results(row)["hybrid"]["mean_us"]
        for row in partition
    ]


def main():
    first = read("hybrid-results.json")
    repeat = read("hybrid-repeat.json")
    verified = read("hybrid-verification.json")
    screen = read("hybrid-screening.json")["runs"]
    fast = [r["native_comparison"] for r in read("fast-decisions.json")["runs"]]
    records = [data for report in (first, repeat) for data in report["datasets"].values()]
    pg2 = [report["datasets"]["ibmpg2"] for report in (first, repeat)]
    belgium = [report["datasets"]["belgium_osm"] for report in (first, repeat)]
    pg2_single_profile = [
        min(results(row)[m]["mean_us"] for m in ("floor_route", "modal_route"))
        / results(row)["hybrid"]["mean_us"] for row in pg2
    ]
    maximum_full = max(check["scaled_error"] for row in records for check in row["full_refactor_checks"])
    symbols = {
        "PGSpeed": interval(ratios(pg2), 2),
        "BelgiumSpeed": interval(ratios(belgium), 2),
        "PGSingleProfileSpeed": interval(pg2_single_profile, 2),
        "PGColdBreakEven": interval([r["hybrid_break_even_queries_vs_fastest_fixed"] for r in pg2], 0),
        "PGWarmBreakEven": interval([r["hybrid_break_even_queries_vs_nominal_route"] for r in pg2], 0),
        "PGOneRefTime": interval([results(r)["nominal_route"]["mean_us"] for r in pg2], 1),
        "PGHybridTime": interval([results(r)["hybrid"]["mean_us"] for r in pg2], 1),
        "PrunedMedian": interval([r["hybrid_selection_us"]["pruned"]["p50"] for r in records], 1),
        "PrunedMedianSavings": interval([
            r["hybrid_selection_us"]["scan"]["p50"] - r["hybrid_selection_us"]["pruned"]["p50"]
            for r in records
        ], 2),
        "Queries": str(sum(r["workloads"]["all"]["queries"] for r in records)),
        "FullChecks": str(sum(len(r["full_refactor_checks"]) for r in records)),
        "RationalCases": str(verified["rational_full_solves"]["cases"]),
        "ScreenRejects": interval([r["counts"]["all"]["50"]["above_limit"] for r in screen], 0),
        "ScreenQueries": str(screen[0]["queries"]),
        "ScreenTotalQueries": str(sum(r["queries"] for r in screen)),
        "ScreenLatency": interval([r["box_check_and_interval_p50_us"] for r in screen], 1),
        "ScreenMeanPenalty": interval([
            r["median_calibrated_limit_mean_decision_us"]["screen_then_solve"]
            - r["median_calibrated_limit_mean_decision_us"]["solve_each"] for r in screen
        ], 1),
    }
    for name, method, statistic in (
        ("ScanChoiceMean", "scan_choice", "mean_us"),
        ("PackedChoiceMean", "packed_choice", "mean_us"),
        ("PythonScreenMean", "python_screen", "mean_us"),
        ("NativeScreenMean", "native_screen", "mean_us"),
        ("PackedSolveMean", "packed_solve", "mean_us"),
        ("PackedScreenMean", "packed_plus_native_screen", "mean_us"),
        ("PackedSolveTail", "packed_solve", "p95_us"),
        ("PackedScreenTail", "packed_plus_native_screen", "p95_us"),
    ):
        symbols[name] = interval([r["timings"][method][statistic] for r in fast], 1)
    symbols["PackedRouteChecks"] = str(sum(r["route_equivalence_cases"] for r in fast))
    symbols["NativeScreenChecks"] = str(sum(r["screen_equivalence_cases_times_limits"] for r in fast))
    mantissa, exponent = f"{maximum_full:.2e}".split("e")
    symbols["LargestFullError"] = rf"{mantissa}\times 10^{{{int(exponent)}}}"
    for name, value in symbols.items():
        print(macro(name, value))

    chart_case = pg2[0]["workloads"]
    for group, text in (("independent", "Independent"), ("floor_family", "Floor"),
                        ("modal_family", "Modal")):
        methods = chart_case[group]["methods"]
        print(macro(f"{text}Baseline", f'{methods["nominal_route"]["mean_us"]:.2f}'))
        print(macro(f"{text}Hybrid", f'{methods["hybrid"]["mean_us"]:.2f}'))

    print(r"\newcommand{\HybridRows}{%")
    for label, name in LABELS.items():
        data = first["datasets"][label]
        methods = results(data)
        values = [name, f'{data["vertices"]:,}', str(data["cutoff"])]
        values += [f'{methods[method]["mean_us"]:.1f}' for method in
                   ("refactor", "nominal_route", "floor_route", "modal_route", "hybrid")]
        values.append(interval(ratios([data, repeat["datasets"][label]]), 2))
        print("  " + " & ".join(values) + r" \\")
    print("}")

    print(r"\newcommand{\TailRows}{%")
    for label, name in LABELS.items():
        records = [report["datasets"][label] for report in (first, repeat)]
        values = [
            name,
            interval([results(row)[row["fastest_single_reference"]]["p95_us"] for row in records], 1),
            interval([results(row)["hybrid"]["p95_us"] for row in records], 1),
            interval([row["hybrid_break_even_queries_vs_fastest_fixed"] for row in records], 0),
            interval([row["hybrid_break_even_queries_vs_nominal_route"] for row in records], 0),
        ]
        print("  " + " & ".join(values) + r" \\")
    print("}")


if __name__ == "__main__":
    main()

"""Calibrate and compare patch solvers on separate, generated workload traces."""

import argparse
from collections import Counter
from math import ceil
import json
import os
from pathlib import Path
import platform
from time import perf_counter_ns

import numpy as np
import scipy

from benchmark_patches import patch_in_largest_component
from benchmark_scenarios import (CholmodUpdates, PreparedWoodbury, resistor_topology,
                                 road_topology, scaled_error)
from hybrid_patches import HybridPatch, family_references
from intervention_rank import Components
from patch_scenarios import PatchScenarios
from path_solver import grounded_laplacian

GROUPS = ("independent", "floor_family", "modal_family")
ALL_REFERENCES = ("floor", "modal", "nominal")


def elapsed_us(start):
    return (perf_counter_ns() - start) / 1_000


def declared_family(nominal, candidates, rng):
    common = rng.choice(candidates, size=min(256, len(candidates) // 2), replace=False)
    low = nominal.copy()
    high = nominal.copy()
    low[common] *= rng.choice([0.0, 0.35], size=len(common))
    high[common] *= 1.75
    floor, modal = family_references(np.stack((low, high, high)))
    return floor, modal, len(common)


def workload(nominal, floor, modal, candidates, instruments, trials, seed):
    rng = np.random.default_rng(seed)
    independent = (1, 8, 32, 64, 128, 256, 512, 768)
    variants = (0, 1, 2, 4, 8, 16, 32, 192)
    cases = []
    for position in range(trials):
        for name in GROUPS:
            counts = independent if name == "independent" else variants
            k = min(counts[position % len(counts)], len(candidates))
            edges = rng.choice(candidates, size=k, replace=False)
            if name == "independent":
                weights = nominal.copy()
                weights[edges] = nominal[edges] * rng.choice([0.0, 0.35, 1.75, 3.0], size=k)
            elif name == "floor_family":
                weights = floor.copy()
                weights[edges] = 2.0 * nominal[edges]
            else:
                weights = modal.copy()
                weights[edges] = np.maximum(floor[edges], modal[edges] * 0.8)
            changed = np.flatnonzero(weights != nominal)
            sources = rng.choice(instruments, size=min(4, len(instruments)), replace=False)
            targets = rng.choice(instruments, size=min(8, len(instruments)), replace=False)
            values = rng.choice([-1.0, 1.0], size=len(sources))
            cases.append((name, changed, weights[changed], sources, values, targets))
    return [cases[i] for i in rng.permutation(len(cases))]


def calibrate(hybrid, candidates, instruments, seed):
    rng = np.random.default_rng(seed)
    rows = []
    cutoff = 0
    for k in (1, 4, 16, 32, 64, 96, 128, 192, 256):
        if k > len(candidates):
            break
        raw = []
        for _ in range(5):
            changed = rng.choice(candidates, size=k, replace=False)
            revised = hybrid.patch.weights[changed] * rng.choice([0.35, 1.75, 3.0], size=k)
            sources = rng.choice(instruments, size=min(4, len(instruments)), replace=False)
            targets = rng.choice(instruments, size=min(8, len(instruments)), replace=False)
            raw.append((changed, revised, sources, np.ones(len(sources)), targets))
        samples = {"nominal": [], "refactor": []}
        for pass_number in range(3):
            order = ["nominal", "refactor"] if pass_number % 2 == 0 else ["refactor", "nominal"]
            for name in order:
                for changed, revised, sources, values, targets in raw:
                    start = perf_counter_ns()
                    weights = hybrid.absolute_weights(changed, revised)
                    update = hybrid.choose(weights, len(candidates), ("nominal",)) if name == "nominal" else None
                    hybrid.apply(weights, sources, values, targets, update)
                    samples[name].append(elapsed_us(start))
        measured = {name: float(np.median(times)) for name, times in samples.items()}
        # Reserve 10% for evaluation-time route selection and timing variability.
        rows.append({"edits": k, "p50_us": measured})
        if measured["nominal"] > 0.9 * measured["refactor"]:
            break
        cutoff = k
    return cutoff, rows


def full_reference(adjacency, ground, patch, library, case):
    _, changed, revised, sources, values, targets = case
    u, v = patch.edit_edges[changed].T
    exact_weights = adjacency.copy()
    if len(changed):
        exact_weights[u, v] = revised
        exact_weights[v, u] = revised
    factor = CholmodUpdates(library, grounded_laplacian(exact_weights, ground))
    try:
        return factor.solve_prepared(patch.vertices[sources], values, patch.vertices[targets])
    finally:
        factor.close()


def measure(adjacency, library, seed, trials, passes, size):
    ground = float(0.015 * np.median(adjacency.data))
    start = perf_counter_ns()
    interior = patch_in_largest_component(adjacency, size)
    patch = PatchScenarios(adjacency, ground, interior, library=library)
    shared_setup_us = elapsed_us(start)
    prep_rng = np.random.default_rng(91073)
    candidates = np.linspace(0, len(patch.weights) - 1, min(768, len(patch.weights)), dtype=np.int64)
    instruments = prep_rng.choice(len(patch.vertices), size=min(36, len(patch.vertices)), replace=False)
    start = perf_counter_ns()
    floor, modal, common_count = declared_family(patch.weights, candidates, prep_rng)
    hybrid = HybridPatch(patch, library, floor=floor, modal=modal)
    cholmod = hybrid.factors["nominal"].version
    reference_setup_us = elapsed_us(start)
    start = perf_counter_ns()
    cutoff, calibration = calibrate(hybrid, candidates, instruments, 91074)
    calibration_us = elapsed_us(start)

    cases = workload(patch.weights, floor, modal, candidates, instruments, trials, seed)
    start = perf_counter_ns()
    woodbury = PreparedWoodbury.from_matrix(
        patch.baseline_matrix(), np.column_stack((patch._u, patch._v)), instruments)
    woodbury_setup_us = elapsed_us(start)
    maximum = len(patch.weights)
    policies = {
        "refactor": ((), 0),
        "nominal_update": (("nominal",), maximum),
        "nominal_route": (("nominal",), cutoff),
        "floor_route": (("floor", "nominal"), cutoff),
        "modal_route": (("modal", "nominal"), cutoff),
        "hybrid_scan": (ALL_REFERENCES, cutoff),
        "hybrid": (ALL_REFERENCES, cutoff),
    }
    methods = [*policies, "woodbury_route"]

    def solve(method, case):
        _, changed, revised, sources, values, targets = case
        weights = hybrid.absolute_weights(changed, revised)
        if method == "woodbury_route":
            update = hybrid.choose(weights, min(cutoff, 32), ("nominal",))
            if update is not None:
                answer = woodbury.solve(update.indices, update.delta, sources, values, targets)
                if np.isfinite(answer).all():
                    return answer, "woodbury"
            return hybrid.apply(weights, sources, values, targets, None)
        references, limit = policies[method]
        edit_bound = len(changed) if method != "hybrid_scan" else None
        update = hybrid.choose(weights, limit, references, edit_bound=edit_bound)
        return hybrid.apply(weights, sources, values, targets, update)

    timings = {name: np.empty((passes, len(cases))) for name in methods}
    routing = {name: [] for name in methods}
    errors = {name: 0.0 for name in methods}
    checks = []
    try:
        for method in methods:
            for case in cases[: min(8, len(cases))]:
                solve(method, case)

        rng = np.random.default_rng(seed + 912)
        # Interleave method blocks and change case order independently each pass.
        for pass_number in range(passes):
            permutation = rng.permutation(len(cases))
            for method in rng.permutation(methods):
                for i in permutation:
                    start = perf_counter_ns()
                    solve(method, cases[i])
                    timings[method][pass_number, i] = elapsed_us(start)

        for case in cases:
            expected, _ = solve("refactor", case)
            for method in methods:
                answer, route = solve(method, case)
                routing[method].append(route)
                errors[method] = max(errors[method], scaled_error(answer, expected))
        assert max(errors.values()) < 5e-9, errors
        assert routing["hybrid"] == routing["hybrid_scan"]

        # Check the largest nominal-relative edit in each group against a new
        # full-system factor, constructed with absolute edge replacements.
        for group in GROUPS:
            case = max((case for case in cases if case[0] == group), key=lambda case: len(case[1]))
            reference = full_reference(adjacency, ground, patch, library, case)
            direct, _ = solve("hybrid", case)
            error = scaled_error(direct, reference)
            assert error < 5e-9, (group, error)
            checks.append({"group": group, "nominal_edits": int(len(case[1])), "scaled_error": error})

        selection_us = {"pruned": [], "scan": []}
        for pass_number in range(passes):
            order = ("pruned", "scan") if pass_number % 2 == 0 else ("scan", "pruned")
            for _, changed, revised, *_ in cases:
                for name in order:
                    bound = len(changed) if name == "pruned" else None
                    start = perf_counter_ns()
                    weights = hybrid.absolute_weights(changed, revised)
                    hybrid.choose(weights, cutoff, ALL_REFERENCES, edit_bound=bound)
                    selection_us[name].append(elapsed_us(start))
    finally:
        hybrid.close()
        patch.close()

    medians = {method: np.median(data, axis=0) for method, data in timings.items()}
    rows = {}
    for group in ("all", *GROUPS):
        ids = np.array([i for i, case in enumerate(cases) if group == "all" or case[0] == group])
        nominal_counts = [len(cases[i][1]) for i in ids]
        nominal_ranks = []
        for i in ids:
            changed = cases[i][1]
            incident = zip(patch._u[changed], patch._v[changed])
            nominal_ranks.append(len(patch.vertices) - Components(len(patch.vertices), incident).count)
        rows[group] = {
            "queries": len(ids),
            "mean_nominal_edits": float(np.mean(nominal_counts)),
            "mean_incidence_rank": float(np.mean(nominal_ranks)),
            "methods": {
                name: {
                    "mean_us": float(np.mean(medians[name][ids])),
                    "p50_us": float(np.median(medians[name][ids])),
                    "p95_us": float(np.percentile(medians[name][ids], 95)),
                    "routes": dict(Counter(routing[name][i] for i in ids)),
                } for name in methods
            },
        }
    totals = rows["all"]["methods"]
    fixed = min(("refactor", "nominal_update"), key=lambda m: totals[m]["mean_us"])
    single = min(("refactor", "nominal_update", "nominal_route", "woodbury_route"),
                 key=lambda m: totals[m]["mean_us"])
    savings = totals[fixed]["mean_us"] - totals["hybrid"]["mean_us"]
    savings_vs_nominal_route = totals["nominal_route"]["mean_us"] - totals["hybrid"]["mean_us"]
    return {
        "vertices": adjacency.shape[0], "edges": adjacency.nnz // 2,
        "patch_interior": len(interior), "patch_ports": len(patch.ports),
        "editable_edges": len(patch.weights), "candidate_edges": len(candidates),
        "cholmod_version": cholmod,
        "common_family_edges": common_count, "uniform_ground": ground,
        "cutoff": cutoff, "calibration_seed": 91074, "calibration": calibration,
        "shared_patch_setup_us": shared_setup_us, "reference_setup_us": reference_setup_us,
        "calibration_us": calibration_us, "woodbury_setup_us": woodbury_setup_us,
        "woodbury_array_bytes": woodbury.covariance.nbytes + woodbury.cross.nbytes + woodbury.static.nbytes,
        "reference_weight_bytes": 3 * patch.weights.nbytes,
        "hybrid_selection_us": {
            name: {"p50": float(np.median(times)), "p95": float(np.percentile(times, 95))}
            for name, times in selection_us.items()
        },
        "fastest_fixed": fixed,
        "fastest_single_reference": single,
        "hybrid_break_even_queries_vs_fastest_fixed": (
            ceil((reference_setup_us + calibration_us) / savings) if savings > 0 else None
        ),
        "hybrid_break_even_queries_vs_nominal_route": (
            ceil(reference_setup_us / savings_vs_nominal_route) if savings_vs_nominal_route > 0 else None
        ),
        "scaled_error_vs_refactor": errors, "full_refactor_checks": checks, "workloads": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--ibm", type=Path, nargs="*", default=[])
    parser.add_argument("--roads", type=Path, nargs="*", default=[])
    parser.add_argument("--seed", type=int, default=94127)
    parser.add_argument("--trials", type=int, default=48, help="number of scenarios per workload group")
    parser.add_argument("--passes", type=int, default=5)
    parser.add_argument("--patch-size", type=int, default=480)
    args = parser.parse_args()
    if min(args.trials, args.passes, args.patch_size) < 1 or not (args.ibm or args.roads):
        parser.error("provide a dataset and positive trial, pass and patch sizes")

    report = {}
    for path in args.ibm:
        adjacency, metadata = resistor_topology(path)
        report[path.name.split(".")[0]] = {
            **metadata, **measure(adjacency, args.library, args.seed, args.trials, args.passes, args.patch_size)
        }
    for path in args.roads:
        report[path.stem] = measure(
            road_topology(path), args.library, args.seed, args.trials, args.passes, args.patch_size)
    print(json.dumps({
        "platform": platform.platform(), "machine": platform.machine(),
        "python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
        "threads": {name: os.environ.get(name) for name in (
            "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")},
        "evaluation_seed": args.seed, "scenarios_per_group": args.trials, "timing_passes": args.passes,
        "datasets": report,
    }, indent=2))


if __name__ == "__main__":
    main()

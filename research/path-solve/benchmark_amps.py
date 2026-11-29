"""Compare template solves with selected-output AMPS and native patch baselines."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import platform
import subprocess
from time import perf_counter

import numpy as np
import scipy

from amps_baselines import AMPS
from benchmark_patches import patch_in_largest_component, prepare_native
from benchmark_scenarios import CholmodUpdates, PreparedWoodbury, resistor_topology, scaled_error
from hybrid_patches import HybridPatch
from patch_scenarios import PatchScenarios, apply_difference
from path_solver import grounded_laplacian
from template_patches import TemplatePatch


def sample_cases(patch, model, instruments, random, count, exceptions, *, family):
    cases = []
    for _ in range(count):
        scale = float(random.uniform(0.35, 1.65)) if family else 1.0
        overrides = np.sort(random.choice(len(patch.weights), exceptions, replace=False))
        replacements = patch.weights[overrides] * np.where(model.is_scaled[overrides], scale, 1.0)
        replacements *= random.choice([0.0, 0.35, 1.75, 3.0], exceptions)
        weights = model._absolute_weights(scale, overrides, replacements)
        changed = np.flatnonzero(weights != patch.weights)
        sources = random.choice(instruments, min(4, len(instruments)), replace=False)
        targets = random.choice(instruments, min(8, len(instruments)), replace=False)
        currents = random.choice([-1.0, 1.0], len(sources))
        cases.append((scale, overrides, replacements, weights, changed,
                      weights[changed] - patch.weights[changed], sources, currents, targets))
    return cases


def trial(methods, cases, reference, repeats, random):
    checks = {}
    route_counts = {}
    for name, method in methods.items():
        results = [method(*case) for case in cases]
        checks[name] = max(scaled_error(actual, expected) for (actual, _), expected in zip(results, reference))
        route_counts[name] = dict(Counter(route for _, route in results))
    if max(checks.values()) >= 5e-9:
        raise ArithmeticError(f"benchmark selected outputs disagree: {checks}")

    timings = {name: [] for name in methods}
    names = tuple(methods)
    # Give every method the same request order in a repeat and vary the method order.
    for _ in range(repeats):
        case_order = random.permutation(len(cases))
        for method_id in random.permutation(len(names)):
            name = names[method_id]
            method = methods[name]
            for case_id in case_order:
                start = perf_counter()
                method(*cases[case_id])
                timings[name].append(round((perf_counter() - start) * 1e6, 3))
    return {
        "p50_us": {name: float(np.median(values)) for name, values in timings.items()},
        "p95_us": {name: float(np.percentile(values, 95)) for name, values in timings.items()},
        "timings_us": timings, "max_scaled_error": checks, "routes": route_counts,
    }


def benchmark(adjacency, library, args):
    random = np.random.default_rng(args.seed)
    ground = float(0.015 * np.median(adjacency.data))
    interior = patch_in_largest_component(adjacency, args.patch_size)
    before = perf_counter()
    patch = PatchScenarios(adjacency, ground, interior, library=library)
    setup = {"shared_patch": perf_counter() - before}
    try:
        return benchmark_patch(adjacency, patch, ground, setup, random, library, args)
    finally:
        patch.close()


def benchmark_patch(adjacency, patch, ground, setup, random, library, args):
    edges = patch.index[patch.edit_edges]
    matrix = patch.baseline_matrix()
    instruments = np.sort(random.choice(len(patch.vertices), min(36, len(patch.vertices)), replace=False))
    scaled = np.sort(random.choice(len(edges), min(args.family_edges, len(edges)), replace=False))
    before = perf_counter()
    model = TemplatePatch(patch, scaled, instruments)
    setup["template"] = perf_counter() - before

    amps = AMPS(library, matrix, edges, instruments)
    setup.update(amps_partial=amps.partial_setup_seconds, amps_cached=amps.cached_setup_seconds)
    before = perf_counter()
    woodbury = PreparedWoodbury.from_matrix(matrix, edges, instruments)
    setup["woodbury"] = perf_counter() - before

    before = perf_counter()
    update = prepare_native(library, matrix, edges)
    setup["cholmod_update"] = perf_counter() - before
    try:
        before = perf_counter()
        floor = patch.weights.copy()
        floor[scaled] = 0.0
        hybrid = HybridPatch(patch, library, floor=floor)
        setup["hybrid"] = perf_counter() - before
        try:
            rows = compare_methods(adjacency, patch, ground, library, args, random, instruments,
                                   model, amps, woodbury, update, hybrid)
        finally:
            hybrid.close()
    finally:
        update.close()
    return {
        "vertices": adjacency.shape[0], "edges": adjacency.nnz // 2,
        "patch_interior": len(patch.vertices) - len(patch.ports), "patch_order": len(patch.vertices),
        "editable_edges": len(edges), "scaled_edges": len(scaled), "instrument_pool": instruments.tolist(),
        "setup_seconds": setup, "uniform_ground": ground, "cholmod": amps.version,
        "table_bytes": {
            "template": model.table_bytes, "amps_partial": amps.forward_bytes,
            "amps_cached": amps.green.nbytes,
            "woodbury": woodbury.cross.nbytes + woodbury.covariance.nbytes + woodbury.static.nbytes,
        },
        "rows": rows,
    }


def compare_methods(adjacency, patch, ground, library, args, random, instruments,
                    model, amps, woodbury, update, hybrid):
    methods = {
        "patch_refactor": lambda a, o, r, w, c, d, s, b, t: (patch._solve_weights(w, s, b, t), "refactor"),
        "patch_hybrid": lambda a, o, r, w, c, d, s, b, t: hybrid._solve_packed(
            c, w[c], s, b, t, args.hybrid_cutoff
        ),
        "cholmod_update": lambda a, o, r, w, c, d, s, b, t: (update.solve(c, d, s, b, t), "update"),
        "prepared_woodbury": lambda a, o, r, w, c, d, s, b, t: (
            woodbury.solve(c[d != 0], d[d != 0], s, b, t), "woodbury"
        ),
    }

    def amps_method(mode):
        return lambda a, o, r, w, c, d, s, b, t: amps.solve(c, d, s, b, t, mode=mode)

    for mode in ("partial-direct", "partial-gmres", "cached-direct", "cached-gmres"):
        methods["amps_" + mode.replace("-", "_")] = amps_method(mode)
    methods["template"] = lambda a, o, r, w, c, d, s, b, t: model._solve(a, o, r, s, b, t)

    full = grounded_laplacian(adjacency, ground)
    rows = []
    for family in (True, False):
        for n in args.exceptions:
            if n > len(patch.weights):
                continue
            cases = sample_cases(patch, model, instruments, random, args.trials, n, family=family)
            reference = [methods["patch_refactor"](*case)[0] for case in cases]
            _, _, _, _, changed, delta, source, values, target = cases[0]
            fresh = CholmodUpdates(library, apply_difference(full, patch.edit_edges[changed], delta))
            try:
                answer = fresh.solve_prepared(patch.vertices[source], values, patch.vertices[target])
            finally:
                fresh.close()
            full_error = scaled_error(answer, reference[0])
            if full_error >= 5e-9:
                raise ArithmeticError(f"patch disagrees with fresh full factor: {full_error}")
            measured = trial(methods, cases, reference, args.repeats, random)
            rows.append({
                "workload": "shared-scale" if family else "independent",
                "overrides": n, "nominal_edit_count": [
                    min(len(case[4]) for case in cases), max(len(case[4]) for case in cases)
                ],
                "fresh_full_factor_scaled_error": full_error,
                **measured,
            })
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--ibm", nargs="+", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=117031)
    parser.add_argument("--trials", type=int, default=24)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--patch-size", type=int, default=480)
    parser.add_argument("--family-edges", type=int, default=512)
    parser.add_argument("--exceptions", nargs="+", type=int, default=[0, 4, 16, 32, 64])
    parser.add_argument("--hybrid-cutoff", type=int, default=24)
    args = parser.parse_args()
    if min(args.trials, args.repeats, args.patch_size, args.family_edges) < 1 or min(args.exceptions) < 0:
        parser.error("sizes and repeat counts must be positive and override counts nonnegative")
    data = {}
    for path in args.ibm:
        adjacency, records = resistor_topology(path)
        data[path.name.split(".")[0]] = {**records, **benchmark(adjacency, args.library, args)}
    cpu = platform.processor()
    if platform.system() == "Darwin":
        probe = subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True)
        cpu = probe.stdout.strip() if probe.returncode == 0 else platform.machine()
    elif Path("/proc/cpuinfo").exists():
        cpu = next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                    if line.startswith("model name")), cpu)
    print(json.dumps({
        "platform": platform.platform(), "cpu": cpu, "python": platform.python_version(),
        "numpy": np.__version__, "scipy": scipy.__version__, "seed": args.seed,
        "cases_per_row": args.trials, "timing_passes": args.repeats, "hybrid_cutoff": args.hybrid_cutoff,
        "threads": {key: os.environ.get(key) for key in (
            "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
        )}, "datasets": data,
    }, indent=2))


if __name__ == "__main__":
    main()

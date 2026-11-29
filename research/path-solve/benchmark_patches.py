"""Benchmark exact branching patches against full and patch-local updates."""

import argparse
import json
import os
import platform
from pathlib import Path
from time import perf_counter_ns

import numpy as np
import scipy
from scipy.sparse.csgraph import breadth_first_order, connected_components

from benchmark_scenarios import (CholmodUpdates, PreparedWoodbury, resistor_topology,
                                 road_topology, scaled_error)
from patch_scenarios import PatchScenarios, apply_difference
from path_solver import grounded_laplacian


def patch_in_largest_component(adjacency, count):
    degree = np.diff(adjacency.indptr)
    _, components = connected_components(adjacency, directed=False)
    largest = np.bincount(components).argmax()
    candidates = np.flatnonzero(components == largest)
    root = candidates[np.argmax(degree[candidates])]
    ordered = breadth_first_order(adjacency, root, directed=False, return_predecessors=False)
    return ordered[:count]


def prepare_native(library, matrix, endpoints):
    factor = CholmodUpdates(library, matrix)
    factor.u, factor.v = (np.ascontiguousarray(endpoints[:, i], dtype=np.int32) for i in range(2))
    return factor


def benchmark(adjacency, name, library, seed, trials, patch_size, sizes, candidate_limit):
    random = np.random.default_rng(seed)
    order = adjacency.shape[0]
    ground = float(0.015 * np.median(adjacency.data))
    full = grounded_laplacian(adjacency, ground)
    interior = patch_in_largest_component(adjacency, patch_size)
    start = perf_counter_ns()
    patch = PatchScenarios(adjacency, ground, interior, library=library)
    local_setup = (perf_counter_ns() - start) * 1e-9
    global_candidates = np.linspace(0, len(patch.weights) - 1, min(len(patch.weights), candidate_limit),
                                    dtype=np.int64)
    full_edges = patch.edit_edges[global_candidates]
    local_edges = patch.index[full_edges]
    local_matrix = patch.baseline_matrix()
    instruments = random.choice(len(patch.vertices), size=min(36, len(patch.vertices)), replace=False)

    start = perf_counter_ns()
    woodbury = PreparedWoodbury.from_matrix(local_matrix, local_edges, instruments)
    woodbury_setup = (perf_counter_ns() - start) * 1e-9
    start = perf_counter_ns()
    local_update = prepare_native(library, local_matrix, local_edges)
    local_update_prep = (perf_counter_ns() - start) * 1e-9
    start = perf_counter_ns()
    global_update = prepare_native(library, full, full_edges)
    global_update_prep = (perf_counter_ns() - start) * 1e-9
    rows = []
    try:
        for k in sizes:
            if k > len(global_candidates):
                continue
            problems = []
            for _ in range(trials):
                chosen = np.sort(random.choice(len(global_candidates), size=k, replace=False))
                edit_idx = global_candidates[chosen]
                weight = patch.weights[edit_idx]
                revised = weight * random.choice([0.0, 0.35, 1.75, 3.0], k)
                src = random.choice(instruments, size=min(4, len(instruments)), replace=False)
                obs = random.choice(instruments, size=min(8, len(instruments)), replace=False)
                values = random.choice([-1.0, 1.0], size=len(src))
                problems.append((chosen, edit_idx, revised, revised-weight, src, values, obs))
            methods = {
                "patch_refactor": lambda c, i, w, d, s, b, t: patch._solve(i, w, s, b, t),
                "patch_cholmod_update": lambda c, i, w, d, s, b, t: local_update.solve(c, d, s, b, t),
                "prepared_woodbury": lambda c, i, w, d, s, b, t: woodbury.solve(c, d, s, b, t),
                "full_cholmod_update": lambda c, i, w, d, s, b, t: global_update.solve(
                    c, d, patch.vertices[s], b, patch.vertices[t]
                ),
            }
            results = {name: [method(*p) for p in problems] for name, method in methods.items()}
            reference = results["patch_refactor"]
            error = {name: max(scaled_error(a, b) for a, b in zip(answer, reference))
                     for name, answer in results.items()}
            assert max(error.values()) < 5e-9, (name, k, error)
            c, i, w, d, s, b, t = problems[0]
            fresh = CholmodUpdates(library, apply_difference(full, full_edges[c], d))
            try:
                direct = fresh.solve_prepared(patch.vertices[s], b, patch.vertices[t])
            finally:
                fresh.close()
            reference_error = scaled_error(reference[0], direct)
            assert reference_error < 5e-9, (name, k, reference_error)
            timings = {method: [] for method in methods}
            sequence = list(methods)
            for offset in (0, 1, 2):
                for method in sequence[offset:] + sequence[:offset]:
                    for problem in problems:
                        stamp = perf_counter_ns()
                        methods[method](*problem)
                        timings[method].append((perf_counter_ns() - stamp) / 1000)
            rows.append({
                "edits": k,
                "p50_us": {method: float(np.median(samples)) for method, samples in timings.items()},
                "p95_us": {method: float(np.percentile(samples, 95)) for method, samples in timings.items()},
                "scaled_error_vs_patch": error,
                "fresh_full_factor_scaled_error": reference_error,
            })
    finally:
        patch.close()
        local_update.close()
        global_update.close()
    degree = np.diff(adjacency.indptr)
    return {
        "vertices": order, "edges": adjacency.nnz // 2, "patch_interior": len(interior),
        "patch_vertices_degree_at_least_three": int(np.sum(degree[interior] >= 3)),
        "registered_boundary": len(patch.ports), "editable_edges": len(patch.weights),
        "cached_edge_candidates": len(global_candidates), "uniform_ground": ground,
        "seed": seed, "scenarios_per_batch_size": trials, "cholmod_version": global_update.version,
        "patch_setup_s": local_setup, "additional_local_update_setup_s": local_update_prep,
        "additional_woodbury_setup_s": woodbury_setup, "full_update_setup_s": global_update_prep,
        "woodbury_cache_bytes": int(woodbury.covariance.nbytes + woodbury.cross.nbytes + woodbury.static.nbytes),
        "rows": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ibm", nargs="*", type=Path, default=[])
    parser.add_argument("--roads", nargs="*", type=Path, default=[])
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=84209)
    parser.add_argument("--trials", type=int, default=28)
    parser.add_argument("--patch-size", type=int, default=480)
    parser.add_argument("--candidate-limit", type=int, default=768)
    parser.add_argument("--sizes", nargs="+", type=int, default=[1, 16, 64, 128, 256, 512, 768])
    args = parser.parse_args()
    result = {}
    for path in args.ibm:
        adjacency, metadata = resistor_topology(path)
        name = path.name.split(".")[0]
        result[name] = {**metadata, **benchmark(adjacency, name, args.library, args.seed, args.trials,
                                               args.patch_size, args.sizes, args.candidate_limit)}
    for path in args.roads:
        result[path.stem] = benchmark(road_topology(path), path.stem, args.library, args.seed, args.trials,
                                      args.patch_size, args.sizes, args.candidate_limit)
    print(json.dumps({
        "platform": platform.platform(), "python": platform.python_version(),
        "numpy": np.__version__, "scipy": scipy.__version__, "timing_passes": 3,
        "thread_settings": {k: os.environ.get(k) for k in (
            "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
        )}, "datasets": result,
    }, indent=2))


if __name__ == "__main__":
    main()

"""Compare exact selected solves and isolate path recovery costs."""

import argparse
from functools import partial
import json
from pathlib import Path
import platform
import sys
from time import perf_counter, perf_counter_ns

import numba
import numpy as np
import scipy
from scipy.sparse import diags

from benchmark import DATASETS, read_topology
from native_factors import NativeFactors
from path_solver import PathSolver, grounded_laplacian


ROADS = ("luxembourg_osm", "belgium_osm", "netherlands_osm", "germany_osm")
RECOVERY_MODES = ("full", "pairwise", "sweep")
WARM_QUERIES = 8
TIMING_BATCHES = 4
CONTROL_VERTICES = 65537


def queries(vertices, sources, targets, measured, seed):
    rng = np.random.default_rng(seed)
    return [
        (rng.choice(vertices, sources, replace=False), rng.normal(size=sources),
         rng.choice(vertices, targets, replace=False))
        for _ in range(measured + WARM_QUERIES)
    ]


def timed_queries(workload, methods, reference):
    times = {name: [] for name in methods}
    maximum = dict.fromkeys(methods, 0.)
    absolute_maximum = dict.fromkeys(methods, 0.)
    reference_at_maximum = dict.fromkeys(methods, 0.)
    rng = np.random.default_rng(91273)
    measured = np.arange(WARM_QUERIES, len(workload))
    for batch in np.array_split(measured, min(TIMING_BATCHES, len(measured))):
        results = {}
        for name in rng.permutation(list(methods)):
            method = methods[name]
            for case in workload[:WARM_QUERIES]:
                method(*case)
            answers = []
            for index in batch:
                query = workload[index]
                start = perf_counter_ns()
                answer = method(*query)
                elapsed = perf_counter_ns() - start
                times[name].append(elapsed)
                answers.append(answer)
            results[name] = np.asarray(answers)
        expected = results[reference]
        reference_norms = np.max(np.abs(expected), axis=1)
        scales = np.maximum(reference_norms, 1e-14)
        for name, actual in results.items():
            np.testing.assert_allclose(actual, expected, rtol=2e-8, atol=1e-10, err_msg=name)
            abs_errors = np.max(np.abs(actual - expected), axis=1)
            absolute_maximum[name] = max(absolute_maximum[name], float(np.max(abs_errors)))
            scaled = abs_errors / scales
            worst = int(np.argmax(scaled))
            if scaled[worst] > maximum[name]:
                maximum[name] = float(scaled[worst])
                reference_at_maximum[name] = float(reference_norms[worst])
    return {
        name: {
            "median_us": round(float(np.median(samples)) / 1e3, 3),
            "p90_us": round(float(np.percentile(samples, 90)) / 1e3, 3),
            "max_normalized_error": maximum[name],
            "max_absolute_error": absolute_maximum[name],
            "reference_inf_norm_at_max_normalized_error": reference_at_maximum[name],
        }
        for name, samples in times.items()
    }


def warm_path_solver():
    adjacency = diags([np.ones(3), np.ones(3)], [-1, 1], shape=(4, 4), format="csr")
    start = perf_counter()
    solver = PathSolver(adjacency, .05, retain_triangular=True)
    for mode in RECOVERY_MODES:
        solver.solve_selected([0, 1], [1., 2.], [2, 3], recovery=mode)
    return round((perf_counter() - start) * 1e3, 3)


def path_overlap(solver, workload):
    pair_counts = []
    for source, _, target in workload[WARM_QUERIES:]:
        sources = solver._flat[source]
        targets = solver._flat[target]
        source_paths, source_counts = np.unique(solver._chain[sources[sources >= 0]], return_counts=True)
        target_paths, target_counts = np.unique(solver._chain[targets[targets >= 0]], return_counts=True)
        _, left, right = np.intersect1d(source_paths, target_paths, assume_unique=True, return_indices=True)
        pair_counts.append(int(source_counts[left] @ target_counts[right]))
    return {
        "queries_with_a_same_path_pair": sum(count > 0 for count in pair_counts),
        "total_same_path_pairs": sum(pair_counts),
        "max_same_path_pairs_per_query": max(pair_counts),
    }


def corridor_workload(solver, sources, targets, count, seed):
    lengths = np.diff(solver._starts)
    longest = np.argsort(lengths)[-16:]
    eligible = longest[lengths[longest] >= max(sources, targets)]
    if not len(eligible):
        return [], []
    interior = np.flatnonzero(solver._flat >= 0)
    vertex = np.empty(len(interior), np.int64)
    vertex[solver._flat[interior]] = interior
    rng = np.random.default_rng(seed)
    workload = []
    for path in rng.choice(eligible, count + WARM_QUERIES):
        vertices = vertex[solver._starts[path]:solver._starts[path + 1]]
        workload.append((
            rng.choice(vertices, sources, replace=False), rng.normal(size=sources),
            rng.choice(vertices, targets, replace=False),
        ))
    return workload, lengths[eligible].tolist()


def road_benchmark(args, native, name):
    adjacency = read_topology(args.data_dir, name)
    size = adjacency.shape[0]
    workload = queries(size, args.sources, args.targets, args.queries, args.seed)

    start = perf_counter()
    matrix = grounded_laplacian(adjacency, .05)
    matrix_ms = (perf_counter() - start) * 1e3
    methods, setup = {}, {}
    if not args.selected_only:
        start = perf_counter()
        dense_cholmod = native.cholmod(matrix, selected=False)
        setup["cholmod_full"] = (perf_counter() - start) * 1e3 + matrix_ms
        methods["cholmod_full"] = dense_cholmod.solve_selected
    start = perf_counter()
    selected_cholmod = native.cholmod(matrix, selected=True)
    setup["cholmod_selected"] = (perf_counter() - start) * 1e3 + matrix_ms
    methods["cholmod_selected"] = selected_cholmod.solve_selected
    if not args.selected_only:
        start = perf_counter()
        mumps = native.mumps(matrix)
        setup["mumps"] = (perf_counter() - start) * 1e3 + matrix_ms
        methods["mumps_sparse"] = mumps.solve_selected
        if name in args.inverse_on:
            methods["mumps_inverse"] = mumps.solve_with_inverse_entries
    del matrix

    start = perf_counter()
    solver = PathSolver(
        adjacency, .05, factorize=partial(native.cholmod, selected=True), retain_triangular=True,
    )
    setup["kron"] = (perf_counter() - start) * 1e3
    print(f"  {size:,} vertices, {solver.core_size:,} retained. Factors ready.", file=sys.stderr, flush=True)
    methods.update({f"kron_{mode}": partial(solver.solve_selected, recovery=mode) for mode in RECOVERY_MODES})
    reference = "cholmod_selected" if args.selected_only else "cholmod_full"
    results = timed_queries(workload, methods, reference)
    recovery_methods = {mode: partial(recover, solver, mode) for mode in ("pairwise", "sweep")}
    flat_workload = [(solver._flat[s], values, solver._flat[t]) for s, values, t in workload]
    uniform_recovery = timed_queries(flat_workload, recovery_methods, "pairwise")
    corridor_lengths, corridor_recovery, corridor_end_to_end = [], {}, {}
    if args.corridor_queries:
        corridor, corridor_lengths = corridor_workload(
            solver, args.sources, args.targets, args.corridor_queries, args.seed,
        )
        if corridor:
            corridor_methods = {name: methods[name] for name in ("cholmod_selected", "kron_pairwise", "kron_sweep")}
            corridor_end_to_end = timed_queries(corridor, corridor_methods, "cholmod_selected")
            flat_corridor = [(solver._flat[s], values, solver._flat[t]) for s, values, t in corridor]
            corridor_recovery = timed_queries(flat_corridor, recovery_methods, "pairwise")
    return {
        "dataset": DATASETS[name][0], "vertices": size, "edges": adjacency.nnz // 2,
        "retained_vertices": solver.core_size, "eliminated_paths": solver.path_count,
        "setup_ms": {name: round(value, 3) for name, value in setup.items()},
        "methods": results, "uniform_recovery_only": uniform_recovery, **path_overlap(solver, workload),
        "corridor_interior_lengths": corridor_lengths, "corridor_recovery_only": corridor_recovery,
        "corridor_end_to_end": corridor_end_to_end,
    }


def recover(solver, mode, sources, values, targets):
    answer = np.zeros(len(targets))
    solver._recover(sources, values, targets, answer, mode)
    return answer


def shared_path_benchmark(query_count, seed):
    length = CONTROL_VERTICES - 1
    weights = np.full(length, float(length))
    chain = diags([weights, weights], [-1, 1], shape=(length + 1, length + 1), format="csr")
    solver = PathSolver(chain, .05 / length, retain_triangular=True)
    methods = {mode: partial(recover, solver, mode) for mode in RECOVERY_MODES}
    results = []
    for count in (32, 128, 512, 2048):
        # Interior positions are already contiguous on this single path.
        workload = queries(length - 1, count, count, query_count, seed)
        measured = timed_queries(workload, methods, "full")
        results.append({"sources": count, "targets": count, "methods": measured})
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", required=True, type=Path)
    parser.add_argument("--library", required=True, type=Path)
    parser.add_argument("--datasets", choices=ROADS, nargs="+", default=ROADS[:3])
    parser.add_argument("--inverse-on", choices=ROADS, nargs="*", default=("luxembourg_osm",))
    parser.add_argument("--queries", type=int, default=100)
    parser.add_argument("--corridor-queries", type=int, default=100)
    parser.add_argument("--control-queries", type=int, default=25)
    parser.add_argument("--sources", type=int, default=32)
    parser.add_argument("--targets", type=int, default=64)
    parser.add_argument("--seed", type=int, default=5719)
    parser.add_argument("--no-control", action="store_true")
    parser.add_argument("--selected-only", action="store_true",
                        help="compare selected CHOLMOD with the three Kron modes")
    args = parser.parse_args()
    if min(args.queries, args.control_queries, args.sources, args.targets) < 1:
        parser.error("query sizes and repetition counts must be positive")
    if args.corridor_queries < 0:
        parser.error("corridor query count must be nonnegative")
    if max(args.sources, args.targets) > min(DATASETS[name][1] for name in args.datasets):
        parser.error("a query size exceeds the graph size")

    native = NativeFactors(args.library.resolve())
    warmup = warm_path_solver()
    cases = []
    for name in args.datasets:
        print(f"Measuring {name}...", file=sys.stderr, flush=True)
        cases.append(road_benchmark(args, native, name))
    control = []
    if not args.no_control:
        print("Measuring recovery on one shared path...", file=sys.stderr, flush=True)
        control = shared_path_benchmark(args.control_queries, args.seed)
    print(json.dumps({
        "platform": platform.platform(), "python": platform.python_version(),
        "numpy": np.__version__, "scipy": scipy.__version__, "numba": numba.__version__,
        **native.versions(), "path_jit_warmup_ms": warmup, "warm_queries_per_batch": WARM_QUERIES,
        "timing_batches": TIMING_BATCHES,
        "queries_per_road": args.queries, "sources_per_query": args.sources, "targets_per_query": args.targets,
        "query_seed": args.seed, "corridor_queries_per_road": args.corridor_queries,
        "ground_per_road_vertex": 0.05, "roads": cases,
        "control_vertices": CONTROL_VERTICES, "queries_per_control": args.control_queries,
        "shared_path_recovery": control,
    }, indent=2))


if __name__ == "__main__":
    main()

"""Benchmark warmed, reused factors on public network topologies."""

import argparse
import json
from math import ceil
from pathlib import Path
import platform
from time import perf_counter, perf_counter_ns
from zipfile import ZipFile

import networkx as nx
import numba
import numpy as np
import scipy
from scipy.io import loadmat, mmread
from scipy.sparse import csr_matrix, triu
from scipy.sparse.linalg import splu

from path_solver import PathSolver, grounded_laplacian


DATASETS = {
    "minnesota": ("Gleich/minnesota", 2642, 3303),
    "power": ("Newman/power", 4941, 6594),
    "luxembourg_osm": ("DIMACS10/luxembourg_osm", 114599, 119666),
    "belgium_osm": ("DIMACS10/belgium_osm", 1441295, 1549970),
    "netherlands_osm": ("DIMACS10/netherlands_osm", 2216688, 2441238),
    "germany_osm": ("DIMACS10/germany_osm", 11548845, 12369181),
}
INITIAL_DATASETS = ("minnesota", "power", "luxembourg_osm")
FULL_ORDERINGS = ("COLAMD", "MMD_AT_PLUS_A")


def read_topology(directory, name):
    _, vertices, edges = DATASETS[name]
    if name == "minnesota":
        adjacency = loadmat(directory / "minnesota.mat")["A"]
    elif name == "power":
        with ZipFile(directory / "power.zip") as archive, archive.open("power.gml") as data:
            power = nx.read_gml(data, label=None)
        adjacency = nx.to_scipy_sparse_array(power, nodelist=sorted(power), weight=None)
    else:
        if name == "germany_osm":
            archive_name, matrix_name = "inf-germany-osm.zip", "inf-germany_osm.mtx"
        else:
            archive_name, matrix_name = f"{name}.zip", f"{name}.mtx"
        with ZipFile(directory / archive_name) as archive, archive.open(matrix_name) as matrix:
            adjacency = mmread(matrix)
    adjacency = csr_matrix(adjacency, dtype=np.float64)
    adjacency.sum_duplicates()
    adjacency.eliminate_zeros()
    if (
        adjacency.shape != (vertices, vertices) or adjacency.nnz != 2 * edges
        or (adjacency != adjacency.T).nnz or np.any(adjacency.diagonal())
        or np.any(adjacency.data <= 0.) or not np.isfinite(adjacency.data).all()
    ):
        raise ValueError(f"the topology disagrees with the documented graph or has invalid weights for {name}")
    adjacency.data.fill(1.)
    return adjacency


def refine(adjacency, length):
    """Subdivide each original edge and preserve its series conductance."""
    if length == 1:
        return adjacency
    upper = triu(adjacency, k=1, format="coo")
    edge_count = upper.nnz
    start = adjacency.shape[0]
    order = start + (length - 1) * edge_count
    path = np.empty((edge_count, length + 1), dtype=np.int64)
    path[:, 0], path[:, -1] = upper.row, upper.col
    path[:, 1:-1] = np.arange(start, order).reshape(edge_count, length - 1)
    left, right = path[:, :-1].ravel(), path[:, 1:].ravel()
    weights = np.repeat(upper.data * length, length)
    return csr_matrix((
        np.concatenate((weights, weights)),
        (np.concatenate((left, right)), np.concatenate((right, left))),
    ), shape=(order, order))


def warm_jit():
    edge = np.ones((4, 4)) - np.eye(4)
    cycle = csr_matrix(edge - np.fliplr(np.eye(4)))
    start = perf_counter()
    PathSolver(cycle, 0.1).solve_selected([0, 2], [1., 2.], [1, 3])
    return perf_counter() - start


def break_even(setup_full, setup_path, full_latency, path_latency):
    saved = full_latency - path_latency
    if saved > 0:
        return max(1, ceil((setup_path - setup_full) / saved))
    return None


def benchmark_matrix(adjacency, length, queries, source_count, target_count, warmup):
    size = adjacency.shape[0]
    ground = 0.05 / length
    rng = np.random.default_rng(5719)
    inputs = [
        (
            rng.choice(size, source_count, replace=False), rng.normal(size=source_count),
            rng.choice(size, target_count, replace=False),
        )
        for _ in range(8 + queries)
    ]
    full_factors, full_setups = [], []
    for ordering in FULL_ORDERINGS:
        start = perf_counter()
        full_factors.append(splu(grounded_laplacian(adjacency, ground), permc_spec=ordering))
        full_setups.append(perf_counter() - start)
    start = perf_counter()
    path_solver = PathSolver(adjacency, ground, ordering="COLAMD")
    setup_path = perf_counter() - start

    rhs = np.zeros(size)

    def full_solve(factor, sources, values, targets):
        rhs[sources] = values
        answer = factor.solve(rhs)[targets]
        rhs[sources] = 0.
        return answer

    times = [[], [], []]
    maximum_absolute_error = 0.
    maximum_relative_error = 0.
    for index, case in enumerate(inputs):
        answers = [None, None, None]
        for offset in range(len(times)):
            method = (index + offset) % len(times)
            start = perf_counter_ns()
            if method < len(full_factors):
                answers[method] = full_solve(full_factors[method], *case)
            else:
                answers[method] = path_solver.solve_selected(*case)
            elapsed = perf_counter_ns() - start
            if index >= 8:
                times[method].append(elapsed)
        for full in answers[:-1]:
            np.testing.assert_allclose(answers[-1], full, rtol=2e-8, atol=1e-10)
            error = float(np.max(np.abs(full - answers[-1])))
            maximum_absolute_error = max(maximum_absolute_error, error)
            maximum_relative_error = max(maximum_relative_error, error / max(float(np.max(np.abs(full))), 1e-14))

    medians = np.median(times, axis=1)
    fastest_full = int(np.argmin(medians[:-1]))
    full_ns, selected_ns = float(medians[fastest_full]), float(medians[-1])
    setup_full = full_setups[fastest_full]
    return {
        "segments_per_edge": length, "vertices": size, "edges": adjacency.nnz // 2,
        "core_vertices": path_solver.core_size, "paths": path_solver.path_count,
        "full_setup_ms": round(setup_full * 1e3, 3), "path_setup_ms": round(setup_path * 1e3, 3),
        "full_median_us": round(full_ns / 1e3, 3), "path_median_us": round(selected_ns / 1e3, 3),
        "full_ordering": FULL_ORDERINGS[fastest_full],
        "full_median_us_by_ordering": dict(zip(FULL_ORDERINGS, np.round(medians[:-1] / 1e3, 3).tolist())),
        "full_setup_ms_by_ordering": dict(zip(FULL_ORDERINGS, np.round(np.array(full_setups) * 1e3, 3).tolist())),
        "speedup": round(full_ns / selected_ns, 3),
        "break_even_queries_warm": break_even(setup_full, setup_path, full_ns * 1e-9, selected_ns * 1e-9),
        "break_even_queries_cold": break_even(setup_full, setup_path + warmup, full_ns * 1e-9, selected_ns * 1e-9),
        "maximum_absolute_error": maximum_absolute_error,
        "maximum_normalized_infinity_error": maximum_relative_error,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, required=True)
    parser.add_argument("--datasets", choices=DATASETS, nargs="+", default=INITIAL_DATASETS)
    parser.add_argument("--lengths", type=int, nargs="+", help="override the lengths for all selected datasets")
    parser.add_argument("--queries", type=int, default=180)
    parser.add_argument("--sources", type=int, default=32)
    parser.add_argument("--targets", type=int, default=64)
    args = parser.parse_args()
    if min(*(args.lengths or [1]), args.queries, args.sources, args.targets) < 1:
        parser.error("counts and path lengths must be positive")
    if max(args.sources, args.targets) > min(DATASETS[name][1] for name in args.datasets):
        parser.error("the selected count exceeds the size of a benchmark graph")

    warmup = warm_jit()
    cases = []
    for name in args.datasets:
        topology = read_topology(args.data_dir, name)
        lengths = args.lengths or ([1] if name.endswith("_osm") else [1, 8, 32, 64])
        for length in lengths:
            record = benchmark_matrix(
                refine(topology, length), length, args.queries, args.sources, args.targets, warmup
            )
            cases.append({"dataset": DATASETS[name][0], **record})
    print(json.dumps({
        "platform": platform.platform(),
        "python": platform.python_version(),
        "numpy": np.__version__, "scipy": scipy.__version__, "numba": numba.__version__,
        "networkx": nx.__version__,
        "jit_warmup_ms": round(warmup * 1000, 3),
        "queries_per_case": args.queries, "sources_per_query": args.sources,
        "targets_per_query": args.targets, "cases": cases,
    }, indent=2))


if __name__ == "__main__":
    main()

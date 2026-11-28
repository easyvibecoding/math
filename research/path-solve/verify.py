"""Compare the selected solver with full sparse LU and direct Schur complements."""

import argparse
from functools import partial
import json
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import splu

from path_solver import PathSolver, grounded_laplacian


def graph(size, edges):
    rows, cols, weights = [], [], []
    for u, v, weight in edges:
        rows.extend((u, v))
        cols.extend((v, u))
        weights.extend((weight, weight))
    return csr_matrix((weights, (rows, cols)), shape=(size, size))


RECOVERIES = ("sweep", "pairwise", "full")


def check_queries(adjacency, ground, queries, *, compare_schur=True, native=None):
    matrix = grounded_laplacian(adjacency, ground)
    baseline = splu(matrix)
    reduced = PathSolver(adjacency, ground, retain_triangular=True)
    if compare_schur:
        dense = matrix.toarray()
        core = reduced.core_vertices
        interior = np.setdiff1d(np.arange(len(dense)), core)
        expected = dense[np.ix_(core, core)]
        if len(interior):
            between = dense[np.ix_(interior, core)]
            expected -= between.T @ np.linalg.solve(dense[np.ix_(interior, interior)], between)
        np.testing.assert_allclose(reduced.core_matrix.toarray(), expected, rtol=2e-10, atol=2e-11)
    methods = {mode: partial(reduced.solve_selected, recovery=mode) for mode in RECOVERIES}
    if native is not None:
        cholmod = native.cholmod(matrix, selected=False)
        selected = native.cholmod(matrix, selected=True)
        mumps = native.mumps(matrix)
        selective_core = PathSolver(adjacency, ground, factorize=partial(native.cholmod, selected=True))
        methods.update({
            "cholmod": cholmod.solve_selected,
            "cholmod_selected": selected.solve_selected,
            "mumps_sparse": mumps.solve_selected,
            "mumps_inverse": mumps.solve_with_inverse_entries,
            "kron_with_selected_core": selective_core.solve_selected,
        })
    error = 0.0
    for sources, values, targets in queries:
        rhs = np.zeros(matrix.shape[0])
        np.add.at(rhs, sources, values)
        expected = baseline.solve(rhs)[targets]
        for name, solve in methods.items():
            actual = solve(sources, values, targets)
            np.testing.assert_allclose(actual, expected, rtol=3e-9, atol=2e-11, err_msg=name)
            error = max(error, float(np.max(np.abs(actual - expected), initial=0)))
    return error


def queries_for(size, rng, count):
    queries = []
    for _ in range(count):
        sources = rng.integers(size, size=rng.integers(1, 2 * size + 1))
        targets = rng.integers(size, size=rng.integers(1, 2 * size + 1))
        queries.append((sources, rng.normal(size=len(sources)), targets))
    return queries


def refined_random_graph(rng):
    pairs = {(i, i + 1) for i in range(7)}
    for u, v in rng.integers(8, size=(9, 2)):
        if u != v:
            pairs.add(tuple(sorted((u, v))))
    size = 8
    edges = []
    for u, v in sorted(pairs):
        length = int(rng.integers(1, 8))
        walk = (u, *range(size, size + length - 1), v)
        size += length - 1
        edges.extend((a, b, float(10.0 ** rng.uniform(-1, 1))) for a, b in zip(walk, walk[1:]))
    permute = rng.permutation(size)
    return graph(size, [(permute[u], permute[v], w) for u, v, w in edges])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, help="also verify the native benchmark solvers")
    args = parser.parse_args()
    native = None
    if args.library:
        from native_factors import NativeFactors
        native = NativeFactors(args.library.resolve())
    rng = np.random.default_rng(91021)
    fixtures = [
        (graph(1, []), 0.7),
        (graph(5, [(i, i + 1, i + 1.5) for i in range(4)]), np.array([0., 0., 1., 0., 0.])),
        (graph(5, [(i, (i + 1) % 5, i + 1.5) for i in range(5)]), 0.07),
        (graph(7, [(i, (i + 1) % 4, 1.) for i in range(4)] + [(0, 4, 2.), (4, 5, 3.)]), 0.25),
        (graph(6, [(a, b, 1.) for a in range(2) for b in range(2, 6)]), 0.4),
    ]
    fixtures.extend((refined_random_graph(rng), float(10.0 ** rng.uniform(-3, 0))) for _ in range(18))
    errors = []
    for adjacency, ground in fixtures:
        queries = queries_for(adjacency.shape[0], rng, 16)
        queries.append((np.empty(0, dtype=int), np.empty(0), np.arange(adjacency.shape[0])))
        errors.append(check_queries(adjacency, ground, queries, native=native))

    size = 6001
    path = graph(size, [(i, i + 1, 1.0) for i in range(size - 1)])
    sources = np.array([18, 5400, 5400, 5403, 5999])
    targets = np.array([5400, 5401, 5403, 5998, 5999, 20, 5400])
    stress = check_queries(path, 1., [(sources, np.array([1., 2., -.3, .75, -1.]), targets)], compare_schur=False)
    assert np.abs(PathSolver(path, 1.).solve_selected([5400], [1.], [5400])[0]) > 0.2

    print(json.dumps({
        "graphs_checked_against_dense_schur_complements": len(fixtures),
        "sparse_queries_checked": 17 * len(fixtures) + 1,
        "path_recovery_methods": RECOVERIES,
        "native_verified": None if native is None else native.versions(),
        "maximum_absolute_error": max(*errors, stress),
        "underflow_stress_path_vertices": size,
        "underflow_stress_absolute_error": stress,
    }, indent=2))


if __name__ == "__main__":
    main()

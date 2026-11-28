"""Compare the NetworKit LAMG implementation on the equivalent grounded problem."""

import argparse
import ctypes as ct
import json
from pathlib import Path
from time import perf_counter

import numpy as np

from benchmark import DATASETS, read_topology
from native_factors import ARRAY_INT, ARRAY_REAL, Factor, INT, NativeFactors, POINTER
from path_solver import grounded_laplacian
from review_benchmark import ROADS, queries, timed_queries


class LamgFactor(Factor):
    def __init__(self, library_path, matrix, ground, tolerance):
        library = ct.CDLL(str(library_path))
        library.ps_lamg_factor.restype = POINTER
        library.ps_lamg_factor.argtypes = [INT, ARRAY_INT, ARRAY_INT, ARRAY_REAL, ct.c_double, ct.c_double]
        self.solve = library.ps_lamg_solve
        self.solve.restype = INT
        self.solve.argtypes = [POINTER, INT, ARRAY_INT, ARRAY_REAL, INT, ARRAY_INT, ARRAY_REAL,
                               ct.POINTER(ct.c_double)]
        self.release = library.ps_lamg_free
        self.release.restype, self.release.argtypes = None, [POINTER]
        matrix = matrix.tocsr()
        matrix.sort_indices()
        self.size = matrix.shape[0]
        self.state = library.ps_lamg_factor(
            self.size, matrix.indptr.astype(np.int32, copy=False), matrix.indices.astype(np.int32, copy=False),
            matrix.data, ground, tolerance,
        )
        if not self.state:
            raise RuntimeError("NetworKit LAMG setup failed")
        self.maximum_residual = 0.
        self.maximum_iterations = 0

    def solve_selected(self, sources, values, targets):
        sources, values, targets = self.query_arrays(sources, values, targets)
        answer = np.empty(len(targets))
        residual = ct.c_double()
        iterations = self.solve(
            self.state, len(sources), sources, values, len(targets), targets, answer, ct.byref(residual),
        )
        if iterations < 0:
            raise RuntimeError(f"LAMG failed to reach its tolerance. Relative residual {residual.value:.3g}")
        self.maximum_residual = max(self.maximum_residual, residual.value)
        self.maximum_iterations = max(self.maximum_iterations, iterations)
        return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", required=True, type=Path)
    parser.add_argument("--library", required=True, type=Path)
    parser.add_argument("--lamg-library", required=True, type=Path)
    parser.add_argument("--datasets", choices=ROADS, nargs="+", default=("luxembourg_osm",))
    parser.add_argument("--queries", type=int, default=24)
    args = parser.parse_args()
    if args.queries < 1:
        parser.error("the query count must be positive")
    native = NativeFactors(args.library.resolve())
    cases = []
    for name in args.datasets:
        adjacency = read_topology(args.data_dir, name)
        ground, tolerance = .05, 1e-10
        matrix = grounded_laplacian(adjacency, ground)
        start = perf_counter()
        lamg = LamgFactor(args.lamg_library.resolve(), matrix, ground, tolerance)
        setup_ms = round((perf_counter() - start) * 1e3, 3)
        cholmod = native.cholmod(matrix, selected=True)
        workload = queries(adjacency.shape[0], 32, 64, args.queries, 5719)
        methods = {"cholmod_selected": cholmod.solve_selected, "lamg": lamg.solve_selected}
        timing = timed_queries(workload, methods, "cholmod_selected")
        cases.append({
            "dataset": DATASETS[name][0], "augmented_vertices": adjacency.shape[0] + 1,
            "lamg_setup_ms_from_grounded_matrix": setup_ms,
            "lamg_maximum_relative_residual": lamg.maximum_residual,
            "lamg_maximum_iterations": lamg.maximum_iterations, "methods": timing,
        })
        lamg.close()
        cholmod.close()
    print(json.dumps({"networkit": "11.2.1", "tolerance": tolerance,
                      "queries_per_case": args.queries, "cases": cases}, indent=2))


if __name__ == "__main__":
    main()

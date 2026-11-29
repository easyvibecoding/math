"""Compare corridor scenarios against interval sweeps, cached gaps, and prepared Woodbury."""

import argparse
import bz2
import ctypes as ct
import json
import os
import platform
from pathlib import Path
from time import perf_counter_ns

import numba
import numpy as np
import scipy
from scipy.linalg import solve
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.linalg import splu

from corridor_scenarios import CorridorScenarios, _assemble, pack_edits
from native_factors import ARRAY_INT, ARRAY_REAL, lower_triangle
from path_solver import grounded_laplacian


def adjacency_from_edges(n, u, v, weight):
    return csr_matrix(
        (np.concatenate((weight, weight)), (np.concatenate((u, v)), np.concatenate((v, u)))),
        shape=(n, n),
    )


def resistor_topology(path):
    """Retain positive resistors, with parallel conductances summed."""
    nodes = {}
    edges_u, edges_v, conductance = [], [], []
    ignored_zero = 0
    with bz2.open(path, "rt", encoding="ascii", errors="strict") as netlist:
        for record in netlist:
            fields = record.split()
            if not fields or not fields[0].lower().startswith("r"):
                continue
            _, u, v, resistance, *_ = fields
            ohms = float(resistance)
            if not np.isfinite(ohms) or ohms < 0:
                raise ValueError(f"invalid resistor {fields[0]}")
            if ohms == 0:
                ignored_zero += 1
                continue
            if u != v:
                edges_u.append(nodes.setdefault(u, len(nodes)))
                edges_v.append(nodes.setdefault(v, len(nodes)))
                conductance.append(1.0 / ohms)
    adjacency = adjacency_from_edges(
        len(nodes), np.asarray(edges_u), np.asarray(edges_v), np.asarray(conductance)
    )
    return adjacency, {"positive_resistor_records": len(conductance), "zero_resistors_omitted": ignored_zero}


def road_topology(path):
    n, m = np.fromfile(path, dtype="<i4", count=2)
    endpoints = np.fromfile(path, dtype="<i4", offset=8).reshape(m, 2)
    return adjacency_from_edges(n, endpoints[:, 0], endpoints[:, 1], np.ones(m))


def control_topology(length, seed):
    random = np.random.default_rng(seed)
    # Two parallel long corridors and one immutable shortcut.
    split = length // 2
    n = length
    u = np.r_[np.arange(n), 0]
    v = np.r_[(np.arange(n) + 1) % n, split]
    weight = np.r_[np.exp(random.uniform(-0.8, 0.8, n)), 0.7]
    return adjacency_from_edges(n, u, v, weight)


def candidate_edges(model, maximum):
    lengths = np.diff(model._edges)
    total = int(sum(lengths))
    indices = np.linspace(0, total - 1, min(total, maximum), dtype=np.int64)
    paths = np.searchsorted(model._edges, indices, side="right") - 1
    return [(int(path), int(index - model._edges[path])) for path, index in zip(paths, indices)]


class PreparedWoodbury:
    """Rank-one per edited edge, with all candidate cross responses precomputed."""

    def __init__(self, model, candidates, instruments):
        vertices = np.asarray([*model.ports, *model._interior], dtype=np.int64)
        idx = {int(vertex): i for i, vertex in enumerate(vertices)}
        ends = np.asarray([
            [idx[model.corridors[path].vertices[position + shift]] for shift in (0, 1)]
            for path, position in candidates
        ])
        # The prepared reference has the same exact static backbone and
        # explicitly keeps every interior vertex of the registered corridors.
        empty = pack_edits([])
        cuts, order, _, _ = model._layout(vertices, np.empty(0, dtype=np.int64))
        if order <= 2048:
            matrix = csr_matrix(_assemble(
                model.backbone, order, model._weight, model._ground, model._tree,
                model._edges, model._trees, cuts, *empty, 0,
            ))
        else:
            endpoints = np.array([
                idx[vertex] for corridor in model.corridors for vertex in corridor.vertices[:-1]
            ]), np.array([
                idx[vertex] for corridor in model.corridors for vertex in corridor.vertices[1:]
            ])
            reduced = adjacency_from_edges(order, *endpoints, model._weight)
            ground = model.ground[vertices].copy()
            ground[:len(model.ports)] = 0.0
            row, column = np.indices(model.backbone.shape)
            correction = coo_matrix(
                (model.backbone.ravel(), (row.ravel(), column.ravel())), shape=(order, order)
            )
            matrix = grounded_laplacian(reduced, ground) + correction.tocsc()

        self._prepare(matrix, ends, instruments, np.array([idx[vertex] for vertex in instruments]))

    @classmethod
    def from_matrix(cls, matrix, ends, instruments):
        result = cls.__new__(cls)
        result._prepare(matrix, ends, instruments, np.asarray(instruments))
        return result

    def _prepare(self, matrix, ends, instruments, instrument_indices):
        order = matrix.shape[0]
        factor = splu(matrix.tocsc(), permc_spec="MMD_AT_PLUS_A")
        directory = {int(vertex): i for i, vertex in enumerate(instruments)}
        self.instrument_number = directory
        self.cross = np.empty((len(instruments), len(ends)))
        self.covariance = np.empty((len(ends), len(ends)))
        self.static = np.empty((len(instruments), len(instruments)))
        for offset in range(0, len(ends), 16):
            small = ends[offset:offset + 16]
            columns = np.arange(len(small))
            rhs = np.zeros((order, len(small)), order="F")
            rhs[small[:, 0], columns] = 1.0
            rhs[small[:, 1], columns] = -1.0
            response = factor.solve(rhs)
            self.cross[:, offset:offset + len(small)] = response[instrument_indices]
            self.covariance[:, offset:offset + len(small)] = response[ends[:, 0]] - response[ends[:, 1]]
        rhs = np.zeros((order, len(instruments)), order="F")
        rhs[instrument_indices, np.arange(len(instruments))] = 1.0
        self.static[:] = factor.solve(rhs)[instrument_indices]

    def solve(self, changed, delta, sources, values, targets):
        left = [self.instrument_number[v] for v in sources]
        right = [self.instrument_number[v] for v in targets]
        base = self.static[np.ix_(right, left)] @ values
        if not len(changed):
            return base
        update = self.covariance[np.ix_(changed, changed)]
        update.flat[::len(changed) + 1] += 1.0 / delta
        projection = self.cross[np.ix_(left, changed)].T @ values
        coefficients = solve(update, projection, assume_a="sym", check_finite=False)
        return base - self.cross[np.ix_(right, changed)] @ coefficients


class CholmodUpdates:
    """Use the native multiple-rank update on a copy of the original factor."""

    def __init__(self, library, matrix, model=None, candidates=()):
        self.lib = ct.CDLL(str(library))
        self.lib.cs_prepare.restype = ct.c_void_p
        self.lib.cs_prepare.argtypes = (ct.c_int, ARRAY_INT, ARRAY_INT, ARRAY_REAL)
        self.lib.cs_release.argtypes = (ct.c_void_p,)
        self.lib.cs_release.restype = None
        self.lib.cs_solve.restype = ct.c_int
        self.lib.cs_solve.argtypes = (
            ct.c_void_p, ct.c_int, ARRAY_INT, ARRAY_INT, ARRAY_REAL,
            ct.c_int, ARRAY_INT, ARRAY_REAL, ct.c_int, ARRAY_INT, ARRAY_REAL,
        )
        self.lib.cs_solve_prepared.restype = ct.c_int
        self.lib.cs_solve_prepared.argtypes = (
            ct.c_void_p, ct.c_int, ARRAY_INT, ARRAY_REAL, ct.c_int, ARRAY_INT, ARRAY_REAL,
        )
        self.lib.cs_version.argtypes = (ARRAY_INT,)
        self.lib.cs_version.restype = ct.c_int
        version = np.empty(3, np.int32)
        self.lib.cs_version(version)
        self.version = ".".join(map(str, version))
        lower = lower_triangle(matrix)
        self.state = self.lib.cs_prepare(
            matrix.shape[0], lower.indptr.astype(np.int32, copy=False),
            lower.indices.astype(np.int32, copy=False), lower.data,
        )
        if not self.state:
            raise RuntimeError("CHOLMOD could not prepare the baseline factor")
        if model is not None:
            self.u, self.v = (
                np.asarray([model.corridors[p].vertices[x + shift] for p, x in candidates], dtype=np.int32)
                for shift in (0, 1)
            )

    def close(self):
        if getattr(self, "state", None):
            self.lib.cs_release(self.state)
            self.state = None

    def __del__(self):
        self.close()

    def solve(self, changed, delta, sources, values, targets):
        answer = np.empty(len(targets))
        if not self.lib.cs_solve(
            self.state, len(changed), self.u[changed], self.v[changed], delta,
            len(sources), sources.astype(np.int32), values,
            len(targets), targets.astype(np.int32), answer,
        ):
            raise RuntimeError("CHOLMOD scenario solve failed")
        return answer

    def solve_prepared(self, sources, values, targets):
        answer = np.empty(len(targets))
        if not self.lib.cs_solve_prepared(
            self.state, len(sources), sources.astype(np.int32, copy=False), values,
            len(targets), targets.astype(np.int32, copy=False), answer,
        ):
            raise RuntimeError("CHOLMOD prepared solve failed")
        return answer


def cholmod_response(library, matrix, ports):
    factor = CholmodUpdates(library, matrix)
    try:
        return np.stack([factor.solve_prepared(ports[j:j+1], np.ones(1), ports) for j in range(len(ports))])
    finally:
        factor.close()


def full_solve(matrix, model, packed, sources, values, targets, library=None):
    paths, positions, changes = packed
    u = np.asarray([model.corridors[p].vertices[x] for p, x in zip(paths, positions)])
    v = np.asarray([model.corridors[p].vertices[x + 1] for p, x in zip(paths, positions)])
    delta = np.asarray([g - model.corridors[p].weights[x] for p, x, g in zip(paths, positions, changes)])
    if len(u):
        difference = coo_matrix(
            (np.r_[delta, delta, -delta, -delta], (np.r_[u, v, u, v], np.r_[u, v, v, u])),
            shape=matrix.shape,
        ).tocsc()
        matrix = matrix + difference
    rhs = np.bincount(sources, weights=values, minlength=model.size)
    if library:
        factor = CholmodUpdates(library, matrix)
        try:
            answer = factor.solve_prepared(sources, values, np.arange(model.size, dtype=np.int32))
        finally:
            factor.close()
    else:
        answer = splu(matrix, permc_spec="MMD_AT_PLUS_A").solve(rhs)
    scale = max(float(np.max(np.abs(rhs))), 1e-300)
    return answer[targets], float(np.max(np.abs(matrix @ answer - rhs))) / scale


def absolute_error(answer, expected):
    return float(np.max(np.abs(answer - expected)))


def scaled_error(answer, expected):
    return absolute_error(answer, expected) / max(float(np.max(np.abs(expected))), 1.0)


def run(adjacency, metadata, seed, trials, limit, sizes, full_checks, library, *,
        cholmod_backbone=False, native_reference=False):
    random = np.random.default_rng(seed)
    ground = float(0.015 * np.median(adjacency.data))
    matrix = grounded_laplacian(adjacency, ground)
    before = perf_counter_ns()
    port_response = (lambda k, ports: cholmod_response(library, k, ports)) if cholmod_backbone else None
    model = CorridorScenarios(adjacency, ground, limit=limit, port_response=port_response)
    tree_setup = (perf_counter_ns() - before) * 1e-9
    candidates = candidate_edges(model, 512)
    observed = np.unique(np.r_[model.ports, [
        corridor.vertices[position]
        for corridor in model.corridors
        for position in (1, len(corridor.weights) // 2, len(corridor.weights) - 1)
    ]])
    before = perf_counter_ns()
    woodbury = PreparedWoodbury(model, candidates, observed)
    generic_setup = (perf_counter_ns() - before) * 1e-9

    native_metrics = {}
    native = None
    if library:
        start = perf_counter_ns()
        native = CholmodUpdates(library, matrix, model, candidates)
        native_metrics = {
            "cholmod_version": native.version,
            "cholmod_prepare_seconds": (perf_counter_ns() - start) * 1e-9,
        }

    rows = []
    for edits in (k for k in sizes if k <= len(candidates)):
        problems = []
        for _ in range(trials):
            sampled = np.sort(random.choice(len(candidates), size=edits, replace=False))
            paths = [candidates[i] for i in sampled]
            original = np.asarray([model.corridors[p].weights[x] for p, x in paths])
            revised = original * random.choice([0.0, 0.35, 1.75, 3.0], size=edits)
            packed = pack_edits([(p, x, value) for (p, x), value in zip(paths, revised)])
            sources = random.choice(observed, size=min(4, len(observed)), replace=False)
            targets = random.choice(observed, size=min(8, len(observed)), replace=False)
            values = random.choice([-1.0, 1.0], size=len(sources))
            problems.append((sampled, revised - original, packed, sources, values, targets))
        methods = {
            "auto": lambda _, __, packed, s, b, t: model._solve(*packed, s, b, t, 3),
            "tree": lambda _, __, packed, s, b, t: model._solve(*packed, s, b, t, 0),
            "scan": lambda _, __, packed, s, b, t: model._solve(*packed, s, b, t, 1),
            "jump": lambda _, __, packed, s, b, t: model._solve(*packed, s, b, t, 2),
            "woodbury": lambda chosen, delta, _, s, b, t: woodbury.solve(chosen, delta, s, b, t),
        }
        if native:
            methods["cholmod"] = lambda chosen, delta, _, s, b, t: native.solve(chosen, delta, s, b, t)
        answers = {name: [f(*p) for p in problems] for name, f in methods.items()}
        errors = {
            name: max(scaled_error(a, b) for a, b in zip(answers[name], answers["tree"]))
            for name in methods if name != "tree"
        }
        full_verification = []
        for trial, (_, _, packed, sources, values, targets) in enumerate(problems[:full_checks]):
            start = perf_counter_ns()
            expected, residual = full_solve(
                matrix, model, packed, sources, values, targets, library if native_reference else None
            )
            duration = (perf_counter_ns() - start) / 1e6
            full_verification.append({
                "scaled_error_tree": scaled_error(answers["tree"][trial], expected),
                "absolute_error_tree": absolute_error(answers["tree"][trial], expected),
                "relative_residual": residual, "refactor_and_solve_ms": duration,
            })
        assert max(errors.values()) < 2e-8, (edits, errors)
        assert all(v["scaled_error_tree"] < 2e-8 and v["relative_residual"] < 2e-8
                   for v in full_verification), (edits, full_verification)

        query_time = {name: [] for name in methods}
        names = list(methods)
        for repeat in range(3):
            offset = repeat * len(names) // 3
            for name in names[offset:] + names[:offset]:
                elapsed = []
                for problem in problems:
                    start = perf_counter_ns()
                    methods[name](*problem)
                    elapsed.append((perf_counter_ns() - start) / 1e3)
                query_time[name].append(elapsed)
        rows.append({
            "edits": edits,
            "p50_us": {name: float(np.median(value)) for name, value in query_time.items()},
            "p95_us": {name: float(np.percentile(value, 95)) for name, value in query_time.items()},
            "repetition_medians_us": {
                name: np.median(value, axis=1).tolist() for name, value in query_time.items()
            },
            "max_scaled_error_against_tree": errors,
            "full_sparse_checks": full_verification,
        })
    if native:
        native.close()
    return {
        **metadata, **native_metrics, "vertices": model.size, "edges": adjacency.nnz // 2,
        "uniform_ground": ground, "seed": seed, "scenarios_per_batch_size": trials,
        "corridor_lengths": [len(c.weights) for c in model.corridors],
        "prepared_ports": len(model.ports), "registered_observations": len(observed),
        "candidate_edges": len(candidates), "tree_setup_seconds": tree_setup,
        "additional_woodbury_precompute_seconds": generic_setup,
        "woodbury_cached_dense_bytes": int(woodbury.covariance.nbytes + woodbury.cross.nbytes + woodbury.static.nbytes),
        "backbone_factor": "cholmod" if cholmod_backbone else "superlu",
        "full_reference_factor": "cholmod" if native_reference else "superlu",
        "rows": rows,
    }


def warmup():
    graph = control_topology(16, 42)
    model = CorridorScenarios(graph, 0.1, limit=2)
    sources = [model.corridors[0].vertices[1]]
    for method in ("tree", "scan", "jump", "auto"):
        model.solve([(0, 1, 0.0)], sources, [1.0], model.ports, method=method)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ibm", nargs="*", type=Path, default=[])
    parser.add_argument("--roads", nargs="*", type=Path, default=[])
    parser.add_argument("--control", type=int, default=0)
    parser.add_argument("--seed", type=int, default=28119)
    parser.add_argument("--trials", type=int, default=32)
    parser.add_argument("--cholmod-library", type=Path)
    parser.add_argument("--cholmod-backbone", action="store_true")
    parser.add_argument("--native-reference", action="store_true")
    parser.add_argument("--limit", type=int, default=8)
    parser.add_argument("--sizes", nargs="+", type=int, default=[1, 8, 32, 64, 128, 256, 512])
    parser.add_argument("--full-checks", type=int, default=1)
    args = parser.parse_args()
    if (args.cholmod_backbone or args.native_reference) and not args.cholmod_library:
        parser.error("native backbone or reference requires --cholmod-library")
    warmup()
    settings = {"cholmod_backbone": args.cholmod_backbone, "native_reference": args.native_reference}
    results = {}
    if args.control:
        results["long_control"] = run(control_topology(args.control, args.seed),
                                      {"topology": "synthetic two corridors and static shortcut"},
                                      args.seed, args.trials, args.limit, args.sizes, args.full_checks, args.cholmod_library, **settings)
    for path in args.ibm:
        graph, description = resistor_topology(path)
        results[path.name.split(".")[0]] = run(graph, {
            **description, "topology": "positive resistor records from UCSB IBM DC Power Grid Benchmarks",
        }, args.seed, args.trials, args.limit, args.sizes, args.full_checks, args.cholmod_library, **settings)
    for path in args.roads:
        results[path.stem] = run(road_topology(path), {
            "topology": "unmodified DIMACS10 road topology with unit conductances",
        }, args.seed, args.trials, args.limit, args.sizes, args.full_checks, args.cholmod_library, **settings)
    print(json.dumps({
        "python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
        "numba": numba.__version__, "platform": platform.platform(), "processor": platform.processor(),
        "thread_settings": {name: os.environ.get(name) for name in (
            "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS",
        )},
        "datasets": results,
    }, indent=2))


if __name__ == "__main__":
    main()

"""Selected-output reimplementations of AMPS on an SPD, fixed edit region."""

import ctypes as ct
from time import perf_counter

import numpy as np
from scipy.linalg import solve
from scipy.sparse import coo_matrix, csc_matrix
from scipy.sparse.linalg import LinearOperator, gmres

from benchmark_scenarios import CholmodUpdates
from native_factors import ARRAY_INT, ARRAY_REAL


class AMPS:
    """Use normalized partial LDL' columns, with an optional cached Green block."""

    def __init__(self, library, matrix, edges, instruments):
        self.edges = np.asarray(edges)
        self.vertices = np.union1d(self.edges, instruments)
        self.index = np.full(matrix.shape[0], -1, dtype=np.intp)
        self.index[self.vertices] = np.arange(len(self.vertices))

        before = perf_counter()
        factor = CholmodUpdates(library, matrix)
        self.version = factor.version
        try:
            forward = factor.lib.cs_forward_unit
            forward.argtypes = (ct.c_void_p, ct.c_int, ARRAY_INT, ARRAY_REAL)
            forward.restype = ct.c_int
            rows = np.empty(matrix.shape[0], np.int32)
            values = np.empty(matrix.shape[0])
            row_parts, value_parts, offsets = [], [], [0]
            for vertex in self.vertices:
                count = forward(factor.state, vertex, rows, values)
                if count <= 0:
                    raise RuntimeError("CHOLMOD partial forward substitution failed")
                row_parts.append(rows[:count].copy())
                value_parts.append(values[:count].copy())
                offsets.append(offsets[-1] + count)
            self.forward = csc_matrix(
                (np.concatenate(value_parts), np.concatenate(row_parts), offsets),
                shape=(matrix.shape[0], len(self.vertices)),
            )
        finally:
            factor.close()
        self.partial_setup_seconds = perf_counter() - before

        before = perf_counter()
        self.green = (self.forward.T @ self.forward).toarray()
        self.cached_setup_seconds = self.partial_setup_seconds + perf_counter() - before

    @property
    def forward_bytes(self):
        return sum(array.nbytes for array in (self.forward.data, self.forward.indices, self.forward.indptr))

    def solve(self, changed, delta, sources, values, targets, *, mode):
        """Use the same selected voltages for every variant. All IDs are patch-local."""
        src, dst = self.index[sources], self.index[targets]
        if mode in ("cached-direct", "cached-gmres"):
            initial = self.green[np.ix_(dst, src)] @ values
        else:
            load = self.forward[:, src] @ values
            target_projection = self.forward[:, dst].T
            initial = target_projection @ load
        if not len(changed):
            return initial, "baseline"

        active, ends = np.unique(self.edges[changed], return_inverse=True)
        u, v = ends.reshape(-1, 2).T
        active = self.index[active]
        order = len(active)
        if mode in ("cached-direct", "cached-gmres"):
            gram = self.green[np.ix_(active, active)]
            driven = self.green[np.ix_(active, src)] @ values
            observed = self.green[np.ix_(dst, active)]
        else:
            responses = self.forward[:, active]
            transpose = responses.T.tocsr()
            driven = transpose @ load

        edge_rhs = delta * (driven[u] - driven[v])
        rhs = np.bincount(u, edge_rhs, order) - np.bincount(v, edge_rhs, order)
        update = None
        route = mode
        if mode.endswith("gmres"):
            # Eliminate the voltage block of (19). The partial variant applies
            # the Green operator with sparse triangular columns on each step.
            if mode == "partial-gmres":
                def apply_green(z):
                    return transpose @ (responses @ z)
            else:
                def apply_green(z):
                    return gram @ z
            change = coo_matrix(
                (np.r_[delta, delta, -delta, -delta], (np.r_[u, v, u, v], np.r_[u, v, v, u])),
                shape=(order, order),
            ).tocsr()
            scale = np.sqrt(np.maximum(1.0, np.asarray(abs(change).sum(axis=1)).ravel()))
            update = self._gmres(order, lambda z: z + (change @ apply_green(scale * z)) / scale,
                                 rhs / scale)
            if update is not None:
                update *= scale
            else:
                route = "direct-fallback"
        if update is None:
            # Negate both sides of (21) to get (I + change @ gram) z.
            if mode.startswith("partial"):
                gram = (transpose @ responses).toarray()
            edge_rows = delta[:, None] * (gram[u] - gram[v])
            system = np.eye(order)
            np.add.at(system, u, edge_rows)
            np.subtract.at(system, v, edge_rows)
            update = solve(system, rhs, assume_a="gen", check_finite=False)

        correction = (observed @ update if mode.startswith("cached")
                      else target_projection @ (responses @ update))
        return initial - correction, route

    @staticmethod
    def _gmres(order, multiply, rhs):
        operator = LinearOperator((order, order), matvec=multiply, dtype=np.float64)
        result, status = gmres(operator, rhs, rtol=2e-12, atol=0, restart=min(order, 48), maxiter=30)
        return result if status == 0 else None

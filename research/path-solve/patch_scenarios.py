"""Exact scenario solves in a branching patch with a precomputed static exterior."""

import ctypes as ct

import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.sparse import coo_matrix, csc_matrix, csr_matrix, triu
from scipy.sparse.linalg import splu

from benchmark_scenarios import CholmodUpdates, cholmod_response
from corridor_scenarios import _port_response, _symmetric
from native_factors import ARRAY_INT, ARRAY_REAL
from path_solver import _vertex_indices, grounded_laplacian


class PatchScenarios:
    """Replace conductances at any registered patch edge, including zero.

    Any edge incident to a registered interior vertex is editable. Its other
    endpoint is also accessible in the patch. Additional exterior observation
    or injection sites can be registered as ports. A prepared solver is mutable
    during a call and can be reused for successive independent scenarios.
    """

    def __init__(self, adjacency, ground, interior, *, additional_ports=(), library=None):
        adjacency = csr_matrix(adjacency, dtype=np.float64, copy=True)
        adjacency.sum_duplicates()
        adjacency.eliminate_zeros()
        order, width = adjacency.shape
        if (order != width or order == 0 or np.any(adjacency.diagonal())
                or np.any(adjacency.data <= 0) or not np.isfinite(adjacency.data).all()
                or (adjacency != adjacency.T).nnz):
            raise ValueError("expected a symmetric graph with positive conductances")
        ground = np.asarray(ground, dtype=np.float64)
        if ground.ndim == 0:
            ground = np.full(order, float(ground))
        if ground.shape != (order,) or np.any(ground <= 0) or not np.isfinite(ground).all():
            raise ValueError("every vertex needs positive finite ground conductance")
        interior = np.unique(_vertex_indices(interior, order))
        if interior.size == 0:
            raise ValueError("an editable patch needs interior vertices")
        external = np.ones(order, dtype=bool)
        external[interior] = False
        incident = adjacency[interior, :].tocoo()
        boundary = np.unique(incident.col[external[incident.col]])
        extra = _vertex_indices(additional_ports, order)
        if not external[extra].all():
            raise ValueError("additional ports must be outside the patch interior")
        self.ports = np.union1d(boundary, extra)
        self.vertices = np.r_[self.ports, interior]
        self.index = np.full(order, -1, dtype=np.int64)
        self.index[self.vertices] = np.arange(len(self.vertices))
        exterior_vertices = np.flatnonzero(external)
        exterior_matrix = grounded_laplacian(adjacency[external, :][:, external], ground[external])
        ports = np.searchsorted(exterior_vertices, self.ports)
        if len(ports):
            response = (cholmod_response(library, exterior_matrix, ports) if library
                        else _port_response(exterior_matrix, ports))
            inverse = cho_factor(_symmetric(response), check_finite=False)
            self.backbone = _symmetric(cho_solve(inverse, np.eye(len(ports)), check_finite=False))
        else:
            self.backbone = np.empty((0, 0))

        u = interior[incident.row]
        v = incident.col
        retained = external[v] | (u < v)
        self.edit_edges = np.column_stack((u[retained], v[retained]))
        self.weights = incident.data[retained].copy()
        ends = self.index[self.edit_edges]
        self._u, self._v = np.minimum(ends[:, 0], ends[:, 1]), np.maximum(ends[:, 0], ends[:, 1])

        n = len(self.vertices)
        p = len(self.ports)
        row, col = np.tril_indices(p, k=-1)
        cols = np.r_[np.arange(n), col, self._u]
        rows = np.r_[np.arange(n), row, self._v]
        positions = np.lexsort((rows, cols))
        inverse_positions = np.empty_like(positions)
        inverse_positions[positions] = np.arange(len(positions))
        self._diagonal_slot = inverse_positions[:n]
        self._weight_slot = inverse_positions[n + len(row):]
        self._index = np.ascontiguousarray(rows[positions], dtype=np.int32)
        self._offset = np.ascontiguousarray(np.r_[0, np.cumsum(np.bincount(cols, minlength=n))],
                                             dtype=np.int32)
        self._diagonal = np.r_[self.backbone.diagonal(), ground[interior]]
        self._values = np.zeros(len(rows))
        self._values[inverse_positions[n:n + len(row)]] = self.backbone[row, col]
        self.lower = self._lower(self.weights)
        self.factor = CholmodUpdates(library, self.lower) if library else None
        if self.factor:
            refactor = self.factor.lib.cs_refactor_prepared
            refactor.argtypes = (ct.c_void_p, ARRAY_INT, ARRAY_INT, ARRAY_REAL)
            refactor.restype = ct.c_int
            self.refactor = refactor

    def _data(self, weight):
        diagonal = self._diagonal + np.bincount(self._u, weight, len(self.vertices))
        diagonal += np.bincount(self._v, weight, len(self.vertices))
        values = self._values.copy()
        values[self._diagonal_slot] = diagonal
        values[self._weight_slot] = -weight
        if not np.isfinite(values).all():
            raise ValueError("conductance sums exceed the numeric range")
        return values

    def _lower(self, weights):
        order = len(self.vertices)
        return csc_matrix((self._data(weights), self._index, self._offset), (order, order))

    def baseline_matrix(self):
        """The complete small baseline matrix with the exterior eliminated."""
        return self.lower + triu(self.lower.T, k=1, format="csc")

    def solve(self, changed, new_conductances, sources, values, targets):
        changed = _vertex_indices(changed, len(self.weights))
        updated = np.asarray(new_conductances, dtype=np.float64)
        sources = _vertex_indices(sources, len(self.index))
        targets = _vertex_indices(targets, len(self.index))
        values = np.asarray(values, dtype=np.float64)
        if (len(np.unique(changed)) != len(changed) or updated.shape != changed.shape
                or np.any(updated < 0) or not np.isfinite(updated).all()):
            raise ValueError("expected distinct edge IDs and finite nonnegative conductances")
        if values.shape != sources.shape or not np.isfinite(values).all():
            raise ValueError("expected one finite current per source")
        return self._solve(changed, updated, self.index[sources], values, self.index[targets])

    def _solve(self, changed, updated, sources, values, targets):
        if np.any(sources < 0) or np.any(targets < 0):
            raise ValueError("source or observation outside the registered patch")
        weights = self.weights.copy()
        weights[changed] = updated
        return self._solve_weights(weights, sources, values, targets)

    def _solve_weights(self, weights, sources, values, targets):
        if self.factor:
            if not self.refactor(self.factor.state, self._offset, self._index, self._data(weights)):
                raise RuntimeError("CHOLMOD could not refactor the patch")
            return self.factor.solve_prepared(sources, values, targets)
        lower = self._lower(weights)
        matrix = lower + triu(lower.T, k=1, format="csc")
        rhs = np.bincount(sources, weights=values, minlength=len(self.vertices)).astype(float)
        return splu(matrix, permc_spec="MMD_AT_PLUS_A").solve(rhs)[targets]

    def close(self):
        if self.factor:
            self.factor.close()
            self.factor = None


def apply_difference(matrix, edges, delta):
    u, v = edges.T
    changes = coo_matrix((np.r_[delta, delta, -delta, -delta],
                          (np.r_[u, v, u, v], np.r_[u, v, v, u])), shape=matrix.shape)
    return matrix + changes.tocsc()

"""Direct selected-entry solves on grounded graph Laplacians."""

from math import frexp, isfinite, ldexp

import numpy as np
from numba import njit
from scipy.sparse import csr_matrix, diags
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import splu


def grounded_laplacian(adjacency, ground):
    """Assemble diag(ground + weighted degrees) - adjacency in CSC format."""
    degree = np.asarray(adjacency.sum(axis=1)).ravel()
    return (diags(degree + ground, format="csc") - adjacency.tocsc()).tocsc()


@njit
def _find_paths(indptr, indices, weights, core_nodes, core_number):
    size = len(core_number)
    interior_size = size - len(core_nodes)
    flat = np.full(size, -1, np.int64)
    vertex = np.empty(interior_size, np.int64)
    chain = np.empty(interior_size, np.int64)
    next_weight = np.empty(interior_size)
    starts = np.empty(interior_size + 1, np.int64)
    left = np.empty(interior_size, np.int64)
    right = np.empty(interior_size, np.int64)
    first_weight = np.empty(interior_size)
    path = 0
    offset = 0
    for source in core_nodes:
        for edge in range(indptr[source], indptr[source + 1]):
            current = indices[edge]
            if core_number[current] >= 0 or flat[current] >= 0:
                continue
            starts[path] = offset
            left[path] = core_number[source]
            first_weight[path] = weights[edge]
            previous = source
            while core_number[current] < 0:
                edge_out = indptr[current]
                if indices[edge_out] == previous:
                    edge_out += 1
                vertex[offset] = current
                chain[offset] = path
                flat[current] = offset
                next_weight[offset] = weights[edge_out]
                offset += 1
                previous = current
                current = indices[edge_out]
            right[path] = core_number[current]
            path += 1
    if offset != interior_size:
        raise RuntimeError("an interior vertex was not reached from a retained vertex")
    starts[path] = offset
    return vertex, chain, flat, next_weight, starts[:path + 1], left[:path], right[:path], first_weight[:path]


@njit
def _factor_paths(path_starts, ground, next_weight, first_weight, retain_triangular):
    size = len(ground)
    path_count = len(first_weight)
    conductance = np.empty(path_count)
    ground_left = np.empty(path_count)
    ground_right = np.empty(path_count)
    port_left = np.empty(size)
    port_right = np.empty(size)
    diagonal = np.empty(size)
    prefix_mantissa = np.empty(size)
    prefix_exponent = np.empty(size, np.int64)
    ratios = np.empty(size if retain_triangular else 0)
    inverse_pivots = np.empty(size if retain_triangular else 0)

    for path in range(path_count):
        a = first_weight[path]
        carry = 0.0
        shunt_left = 0.0
        start, end = path_starts[path], path_starts[path + 1]
        mantissa, exponent = 0.5, 1
        for i in range(start, end):
            w = next_weight[i]
            shunt = ground[i] + carry
            pivot = a + w + shunt
            inverse = 1.0 / pivot
            ratio = w / pivot
            if not isfinite(pivot) or not isfinite(inverse) or ratio == 0.0:
                raise FloatingPointError("path coefficients exceeded the floating-point range")
            prefix_mantissa[i], prefix_exponent[i] = mantissa, exponent
            ratio_mantissa, ratio_exponent = frexp(ratio)
            mantissa, change = frexp(mantissa * ratio_mantissa)
            exponent += ratio_exponent + change
            port_left[i], port_right[i], diagonal[i] = a / pivot, ratio, inverse
            shunt_left += min(a, shunt) * (max(a, shunt) / pivot)
            carry = min(w, shunt) * (max(w, shunt) / pivot)
            a = min(a, w) * (max(a, w) / pivot)

        conductance[path] = a
        ground_left[path] = shunt_left
        ground_right[path] = carry
        if retain_triangular:
            ratios[start:end] = port_right[start:end]
            inverse_pivots[start:end] = diagonal[start:end]
        left, right, green = 0.0, 1.0, 0.0
        for i in range(end - 1, start - 1, -1):
            ratio = port_right[i]
            left = port_left[i] + ratio * left
            right *= ratio
            green = diagonal[i] + ratio * (ratio * green)
            if not isfinite(green):
                raise FloatingPointError("the path inverse exceeded the floating-point range")
            port_left[i], port_right[i], diagonal[i] = left, right, green

    return (
        conductance, ground_left, ground_right, port_left, port_right,
        diagonal, prefix_mantissa, prefix_exponent, ratios, inverse_pivots,
    )


@njit
def _transport(value, start, end, mantissa, exponent):
    fraction, shift = frexp(value)
    power = shift + exponent[end] - exponent[start]
    if power < -1076:
        return 0.0
    return ldexp(fraction * (mantissa[end] / mantissa[start]), power)


@njit
def _add_path_responses(
    source, values, target, answer, chain, green, mantissa, exponent
):
    """Two sparse event sweeps compute the interior Green's function contribution."""
    events = np.concatenate((source, target))
    order = np.argsort(events, kind="mergesort")
    source_count = len(source)
    start = 0
    while start < len(order) and events[order[start]] < 0:
        start += 1

    carry = 0.0
    previous = -1
    i = start
    while i < len(order):
        position = events[order[i]]
        j = i + 1
        while j < len(order) and events[order[j]] == position:
            j += 1
        if previous < 0 or chain[previous] != chain[position]:
            carry = 0.0
        else:
            carry = _transport(carry, previous, position, mantissa, exponent)
        for index in order[i:j]:
            if index < source_count:
                carry += values[index]
        for index in order[i:j]:
            if index >= source_count:
                answer[index - source_count] += green[position] * carry
        i = j
        previous = position

    carry = 0.0
    previous = -1
    j = len(order)
    while j > start:
        position = events[order[j - 1]]
        i = j - 1
        while i > start and events[order[i - 1]] == position:
            i -= 1
        if previous < 0 or chain[previous] != chain[position]:
            carry = 0.0
        else:
            carry = _transport(carry, position, previous, mantissa, exponent)
        for index in order[i:j]:
            if index >= source_count:
                answer[index - source_count] += carry
        for index in order[i:j]:
            if index < source_count:
                carry += green[position] * values[index]
        j = i
        previous = position


@njit
def _add_pairwise_responses(source, values, target, answer, chain, green, mantissa, exponent):
    """Evaluate a Green's function entry for each pair on the same path."""
    sources = np.argsort(source, kind="mergesort")
    targets = np.argsort(target, kind="mergesort")
    s, t = 0, 0
    while s < len(sources) and source[sources[s]] < 0:
        s += 1
    while t < len(targets) and target[targets[t]] < 0:
        t += 1
    while s < len(sources) and t < len(targets):
        source_path = chain[source[sources[s]]]
        target_path = chain[target[targets[t]]]
        if source_path < target_path:
            s += 1
        elif target_path < source_path:
            t += 1
        else:
            s_end, t_end = s + 1, t + 1
            while s_end < len(sources) and chain[source[sources[s_end]]] == source_path:
                s_end += 1
            while t_end < len(targets) and chain[target[targets[t_end]]] == target_path:
                t_end += 1
            for i in targets[t:t_end]:
                for j in sources[s:s_end]:
                    lo, hi = min(source[j], target[i]), max(source[j], target[i])
                    answer[i] += _transport(green[hi] * values[j], lo, hi, mantissa, exponent)
            s, t = s_end, t_end


@njit
def _add_full_backfill(source, values, target, answer, starts, ratios, inverse_pivots):
    """Solve all interior triangular systems, then gather requested entries."""
    interior = np.zeros(len(inverse_pivots))
    for i, position in enumerate(source):
        if position >= 0:
            interior[position] += values[i]
    for start, end in zip(starts[:-1], starts[1:]):
        for i in range(start + 1, end):
            interior[i] += ratios[i - 1] * interior[i - 1]
        carry = 0.0
        for i in range(end - 1, start - 1, -1):
            carry = inverse_pivots[i] * interior[i] + ratios[i] * carry
            interior[i] = carry
    for i, position in enumerate(target):
        if position >= 0:
            answer[i] += interior[position]


def _vertex_indices(values, size):
    values = np.asarray(values)
    if values.ndim != 1 or (values.size and values.dtype.kind not in "iu"):
        raise ValueError("vertex indices must be a one-dimensional array of integers")
    if np.any(values < 0) or np.any(values >= size):
        raise ValueError("vertex index outside the graph")
    return values.astype(np.int64, copy=False)


class PathSolver:
    """Factor once, then solve for changing sparse inputs and observed vertices."""

    def __init__(self, adjacency, ground, *, ordering="COLAMD", factorize=None, retain_triangular=False):
        adjacency = csr_matrix(adjacency, dtype=np.float64, copy=True)
        adjacency.sum_duplicates()
        adjacency.eliminate_zeros()
        size, columns = adjacency.shape
        if (
            size == 0 or size != columns or np.any(adjacency.diagonal())
            or np.any(adjacency.data <= 0) or not np.isfinite(adjacency.data).all()
            or (adjacency != adjacency.T).nnz
        ):
            raise ValueError("expected a nonempty symmetric graph with positive edge weights and zero diagonal")
        ground = np.asarray(ground, dtype=np.float64)
        if ground.ndim == 0:
            ground = np.full(size, float(ground))
        if ground.shape != (size,) or np.any(ground < 0) or not np.isfinite(ground).all():
            raise ValueError("ground conductances must be finite and nonnegative")

        components, component = connected_components(adjacency, directed=False)
        grounded = np.zeros(components, dtype=bool)
        np.logical_or.at(grounded, component, ground > 0)
        if not grounded.all():
            raise ValueError("every connected component needs a positive ground conductance")

        retain = np.diff(adjacency.indptr) != 2
        anchored = np.zeros(components, dtype=bool)
        np.logical_or.at(anchored, component, retain)
        if not anchored.all():
            first_vertex = np.full(components, size, dtype=np.int64)
            np.minimum.at(first_vertex, component, np.arange(size))
            retain[first_vertex[~anchored]] = True
        self.core_vertices = np.flatnonzero(retain)
        self.core_size = len(self.core_vertices)
        core_number = np.full(size, -1, np.int64)
        core_number[self.core_vertices] = np.arange(self.core_size)

        (
            interior, self._chain, self._flat, next_weight,
            starts, left, right, first_weight,
        ) = _find_paths(
            adjacency.indptr, adjacency.indices, adjacency.data, self.core_vertices, core_number
        )
        (
            conductance, ground_left, ground_right, port_left, port_right,
            self._green, self._mantissa, self._exponent, self._ratios, self._inverse_pivots,
        ) = _factor_paths(starts, ground[interior], next_weight, first_weight, retain_triangular)
        self._starts = starts if retain_triangular else None

        original = adjacency[self.core_vertices, :][:, self.core_vertices].tocoo()
        distinct = left != right
        u, v, w = left[distinct], right[distinct], conductance[distinct]
        core_adjacency = csr_matrix((
            np.concatenate((original.data, w, w)),
            (np.concatenate((original.row, u, v)), np.concatenate((original.col, v, u))),
        ), shape=(self.core_size, self.core_size))
        core_adjacency.eliminate_zeros()
        core_ground = ground[self.core_vertices].copy()
        np.add.at(core_ground, left, ground_left)
        np.add.at(core_ground, right, ground_right)
        self.core_matrix = grounded_laplacian(core_adjacency, core_ground)
        self._factor = splu(self.core_matrix, permc_spec=ordering) if factorize is None else factorize(self.core_matrix)
        self._selected_core = getattr(self._factor, "solve_selected", None)

        self.size = size
        self.path_count = len(left)
        self._left_core = core_number.copy()
        self._right_core = core_number.copy()
        self._left_core[interior] = np.repeat(left, np.diff(starts))
        self._right_core[interior] = np.repeat(right, np.diff(starts))
        self._left_port = np.ones(size)
        self._right_port = np.zeros(size)
        self._left_port[interior] = port_left
        self._right_port[interior] = port_right

    def _core_response(self, sources, values, targets):
        lhs, rhs = self._left_core[sources], self._right_core[sources]
        left_values, right_values = self._left_port[sources] * values, self._right_port[sources] * values
        left_targets, right_targets = self._left_core[targets], self._right_core[targets]
        if self._selected_core is None:
            injection = np.bincount(lhs, weights=left_values, minlength=self.core_size)
            injection += np.bincount(rhs, weights=right_values, minlength=self.core_size)
            core = self._factor.solve(injection)
            left, right = core[left_targets], core[right_targets]
        else:
            core = self._selected_core(
                np.concatenate((lhs, rhs)), np.concatenate((left_values, right_values)),
                np.concatenate((left_targets, right_targets)),
            )
            left, right = core[:len(targets)], core[len(targets):]
        return self._left_port[targets] * left + self._right_port[targets] * right

    def _recover(self, source, values, target, answer, recovery):
        if recovery == "full":
            _add_full_backfill(source, values, target, answer, self._starts, self._ratios, self._inverse_pivots)
        else:
            method = _add_path_responses if recovery == "sweep" else _add_pairwise_responses
            method(source, values, target, answer, self._chain, self._green, self._mantissa, self._exponent)

    def solve_selected(self, sources, values, targets, *, recovery="sweep"):
        """Return selected entries of x for an input stored as (sources, values)."""
        if recovery not in ("sweep", "pairwise", "full"):
            raise ValueError("unknown path recovery method")
        if recovery == "full" and self._starts is None:
            raise ValueError("full recovery requires retain_triangular=True")
        sources = _vertex_indices(sources, self.size)
        targets = _vertex_indices(targets, self.size)
        values = np.asarray(values, dtype=np.float64)
        if values.shape != sources.shape or not np.isfinite(values).all():
            raise ValueError("expected one finite injection per source")
        if not len(sources) or not len(targets):
            return np.zeros(len(targets))

        answer = self._core_response(sources, values, targets)
        source_flat, target_flat = self._flat[sources], self._flat[targets]
        if np.any(source_flat >= 0) and np.any(target_flat >= 0):
            self._recover(source_flat, values, target_flat, answer, recovery)
        return answer

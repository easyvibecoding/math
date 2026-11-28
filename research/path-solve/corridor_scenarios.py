"""Immutable corridor trees for exact grounded-Laplacian scenarios."""

from dataclasses import dataclass

import numpy as np
from numba import njit
from scipy.linalg import cho_factor, cho_solve
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import splu

from path_solver import _find_paths, _vertex_indices, grounded_laplacian


@njit
def _merge(left, right, ground):
    a, b, c = left
    e, f, g = right
    shunt = b + e + ground
    pivot = shunt + c + g
    return a + c * (shunt / pivot), f + g * (shunt / pivot), c * (g / pivot)


@njit
def _build(tree, node, start, end, weights, grounds):
    if end - start == 1:
        result = (0.0, 0.0, weights[start])
    else:
        middle = (start + end) // 2
        left = _build(tree, 2 * node, start, middle, weights, grounds)
        right = _build(tree, 2 * node + 1, middle, end, weights, grounds)
        result = _merge(left, right, grounds[middle])
    tree[node, 0], tree[node, 1], tree[node, 2] = result
    return result


@njit
def _split(positions, first, last, point):
    while first < last:
        pivot = (first + last) // 2
        if positions[pivot] < point:
            first = pivot + 1
        else:
            last = pivot
    return first


@njit
def _describe(tree, node, start, end, lo, hi, grounds, positions, changes, first, last):
    if first == last and start == lo and end == hi:
        return tree[node, 0], tree[node, 1], tree[node, 2]
    if end - start == 1:
        return 0.0, 0.0, changes[first]
    middle = (start + end) // 2
    if hi <= middle:
        return _describe(tree, 2 * node, start, middle, lo, hi, grounds, positions, changes, first, last)
    if lo >= middle:
        return _describe(tree, 2 * node + 1, middle, end, lo, hi, grounds, positions, changes, first, last)
    split = _split(positions, first, last, middle)
    left = _describe(tree, 2 * node, start, middle, lo, middle, grounds, positions, changes, first, split)
    right = _describe(tree, 2 * node + 1, middle, end, middle, hi, grounds, positions, changes, split, last)
    return _merge(left, right, grounds[middle])


@njit
def _scan(weights, grounds, start, end, positions, changes, first, last):
    result = (0.0, 0.0, weights[start])
    if positions[first] == start:
        result = (0.0, 0.0, changes[first])
        first += 1
    for edge in range(start + 1, end):
        conductance = weights[edge]
        if first < last and positions[first] == edge:
            conductance = changes[first]
            first += 1
        result = _merge(result, (0.0, 0.0, conductance), grounds[edge])
    return result


@njit
def _jump(tree, length, grounds, lo, hi, positions, changes, first, last):
    position = positions[first]
    result = (0.0, 0.0, changes[first])
    if lo < position:
        gap = _describe(tree, 1, 0, length, lo, position, grounds, positions, changes, first, first)
        result = _merge(gap, result, grounds[position])
    cursor = position + 1
    for edit in range(first + 1, last):
        position = positions[edit]
        if cursor < position:
            gap = _describe(tree, 1, 0, length, cursor, position, grounds, positions, changes, edit, edit)
            result = _merge(result, gap, grounds[cursor])
        result = _merge(result, (0.0, 0.0, changes[edit]), grounds[position])
        cursor = position + 1
    if cursor < hi:
        gap = _describe(tree, 1, 0, length, cursor, hi, grounds, positions, changes, last, last)
        result = _merge(result, gap, grounds[cursor])
    return result


@njit
def _assemble(backbone, size, weights, grounds, trees, edge_starts, tree_starts,
              cuts, edit_paths, positions, changes, mode):
    matrix = np.zeros((size, size))
    port_count = len(backbone)
    matrix[:port_count, :port_count] = backbone
    edge_count = len(positions)
    cut_index, first = 0, 0
    for path in range(len(edge_starts) - 1):
        begin, end = edge_starts[path], edge_starts[path + 1]
        weight = weights[begin:end]
        ground = grounds[begin + path:end + path + 1]
        tree = trees[tree_starts[path]:tree_starts[path + 1]]
        lo, u = cuts[cut_index, 1], cuts[cut_index, 2]
        cut_index += 1
        while cut_index < len(cuts) and cuts[cut_index, 0] == path:
            hi, v = cuts[cut_index, 1], cuts[cut_index, 2]
            last = first
            while last < edge_count and edit_paths[last] == path and positions[last] < hi:
                last += 1
            # Direct scans have lower overhead on short or densely edited ranges.
            use_scan = mode == 1 or (mode == 3 and hi - lo <= 32 + 16 * (last - first))
            if use_scan and first < last:
                a, b, c = _scan(weight, ground, lo, hi, positions, changes, first, last)
            elif mode == 2 and first < last:
                a, b, c = _jump(tree, len(weight), ground, lo, hi, positions, changes, first, last)
            else:
                a, b, c = _describe(tree, 1, 0, len(weight), lo, hi, ground,
                                    positions, changes, first, last)
            matrix[u, u] += a
            matrix[v, v] += b
            if u != v:
                matrix[u, u] += c
                matrix[v, v] += c
                matrix[u, v] -= c
                matrix[v, u] -= c
            if hi != len(weight):
                matrix[v, v] += ground[hi]
            first = last
            lo, u = hi, v
            cut_index += 1
    return matrix


@dataclass(frozen=True)
class Corridor:
    vertices: np.ndarray
    weights: np.ndarray


def longest_corridors(adjacency, limit):
    """Find editable degree-two corridors with stable path and edge order."""
    if limit < 1:
        raise ValueError("register at least one corridor")
    retained = np.diff(adjacency.indptr) != 2
    count, component = connected_components(adjacency, directed=False)
    anchored = np.zeros(count, dtype=bool)
    np.logical_or.at(anchored, component, retained)
    if not anchored.all():
        first = np.full(count, adjacency.shape[0], dtype=np.int64)
        np.minimum.at(first, component, np.arange(adjacency.shape[0]))
        retained[first[~anchored]] = True
    core = np.flatnonzero(retained)
    number = np.full(adjacency.shape[0], -1, dtype=np.int64)
    number[core] = np.arange(len(core))
    interior, _, _, weight, starts, left, right, first_weight = _find_paths(
        adjacency.indptr, adjacency.indices, adjacency.data, core, number
    )
    longest = np.argsort(-np.diff(starts), kind="stable")[:limit]
    return tuple(
        Corridor(
            np.concatenate(([core[left[path]]], interior[starts[path]:starts[path + 1]], [core[right[path]]])),
            np.concatenate(([first_weight[path]], weight[starts[path]:starts[path + 1]])),
        )
        for path in longest
    )


def _symmetric(matrix):
    return 0.5 * (matrix + matrix.T)


class CorridorScenarios:
    """Exact in real arithmetic for registered independent scenario edits.

    Edits are (corridor id, zero-based edge position, new conductance).
    Voltages can be queried at registered backbone ports and any corridor vertex.
    A strictly positive ground on every vertex also covers complete disconnections.
    A custom port_response returns the port block of the inverse backbone matrix.
    """

    def __init__(self, adjacency, ground, *, limit=8, additional_ports=(), port_response=None):
        adjacency = csr_matrix(adjacency, dtype=np.float64, copy=True)
        adjacency.sum_duplicates()
        adjacency.eliminate_zeros()
        size, columns = adjacency.shape
        if (size == 0 or size != columns or np.any(adjacency.diagonal())
                or np.any(adjacency.data <= 0) or not np.isfinite(adjacency.data).all()
                or (adjacency != adjacency.T).nnz):
            raise ValueError("expected a nonempty simple symmetric positive-weight graph")
        ground = np.asarray(ground, dtype=np.float64)
        if ground.ndim == 0:
            ground = np.full(size, float(ground))
        if ground.shape != (size,) or np.any(ground <= 0) or not np.isfinite(ground).all():
            raise ValueError("every vertex needs a finite positive ground conductance")
        self.size = size
        self.ground = ground.copy()
        self.corridors = longest_corridors(adjacency, limit)
        if not self.corridors:
            raise ValueError("the graph contains no degree-two corridors")
        self._interior = {
            int(vertex): (path, position)
            for path, corridor in enumerate(self.corridors)
            for position, vertex in enumerate(corridor.vertices[1:-1], 1)
        }
        self.ports = np.unique(np.concatenate((
            _vertex_indices(additional_ports, size),
            np.asarray([v for c in self.corridors for v in (c.vertices[0], c.vertices[-1])]),
        )))
        if any(vertex in self._interior for vertex in self.ports):
            raise ValueError("register a corridor interior through the query, not as a backbone port")
        self._ports = {int(vertex): i for i, vertex in enumerate(self.ports)}
        kept = np.ones(size, dtype=bool)
        kept[list(self._interior)] = False
        backbone_nodes = np.flatnonzero(kept)
        original = adjacency[backbone_nodes, :][:, backbone_nodes]
        matrix = grounded_laplacian(original, ground[backbone_nodes])
        port_positions = np.searchsorted(backbone_nodes, self.ports)
        response = (port_response or _port_response)(matrix, port_positions)
        factor = cho_factor(_symmetric(response), check_finite=False)
        self.backbone = _symmetric(cho_solve(factor, np.eye(len(port_positions)), check_finite=False))

        lengths = [len(c.weights) for c in self.corridors]
        self._edges = np.cumsum([0, *lengths], dtype=np.int64)
        self._weight = np.concatenate([c.weights for c in self.corridors])
        self._ground = np.concatenate([ground[c.vertices] for c in self.corridors])
        sizes = [2 << (length - 1).bit_length() for length in lengths]
        self._tree = np.empty((sum(sizes), 3))
        self._trees = np.cumsum([0, *sizes], dtype=np.int64)
        self._endpoints = [
            (path, position, self._ports[int(corridor.vertices[position])])
            for path, corridor in enumerate(self.corridors)
            for position in (0, len(corridor.weights))
        ]
        for path, corridor in enumerate(self.corridors):
            tree = self._tree[self._trees[path]:self._trees[path + 1]]
            _build(tree, 1, 0, lengths[path], corridor.weights, ground[corridor.vertices])

    def solve(self, edits, sources, values, targets, *, method="auto"):
        """Return selected voltages for one independent scenario."""
        sources = _vertex_indices(sources, self.size)
        targets = _vertex_indices(targets, self.size)
        values = np.asarray(values, dtype=np.float64)
        if values.shape != sources.shape or not np.isfinite(values).all():
            raise ValueError("expected one finite current per source")
        modes = {"tree": 0, "scan": 1, "jump": 2, "auto": 3}
        if method not in modes:
            raise ValueError("expected auto, tree, scan, or jump")
        edits = sorted(edits)
        previous = None
        for path, position, value in edits:
            if (not isinstance(path, (int, np.integer)) or not 0 <= path < len(self.corridors)
                    or not isinstance(position, (int, np.integer))
                    or not 0 <= position < len(self.corridors[path].weights)
                    or not np.isfinite(value) or value < 0):
                raise ValueError("invalid corridor edit")
            if previous == (path, position):
                raise ValueError("an edge appears twice in the scenario")
            previous = (path, position)
        return self._solve(*pack_edits(edits), sources, values, targets, modes[method])

    def _layout(self, sources, targets):
        number = self._ports.copy()
        cuts = self._endpoints.copy()
        for vertex in (*sources, *targets):
            if vertex not in number:
                if vertex not in self._interior:
                    raise ValueError(f"vertex {vertex} is outside the registered query interface")
                path, position = self._interior[vertex]
                number[vertex] = len(number)
                cuts.append((path, position, number[vertex]))
        left = np.fromiter((number[vertex] for vertex in sources), dtype=np.int64)
        right = np.fromiter((number[vertex] for vertex in targets), dtype=np.int64)
        return np.asarray(sorted(cuts), dtype=np.int64), len(number), left, right

    def _solve(self, paths, positions, changes, sources, values, targets, mode):
        cuts, size, left, right = self._layout(sources, targets)
        matrix = _assemble(self.backbone, size, self._weight, self._ground, self._tree,
                           self._edges, self._trees, cuts, paths, positions, changes, mode)
        rhs = np.bincount(left, weights=values, minlength=size).astype(np.float64, copy=False)
        return cho_solve(cho_factor(matrix, check_finite=False), rhs, check_finite=False)[right]


def _port_response(matrix, positions):
    order = matrix.shape[0]
    factor = splu(matrix, permc_spec="MMD_AT_PLUS_A")
    response = np.empty((len(positions), len(positions)))
    for lower in range(0, len(positions), 16):
        batch = positions[lower:lower + 16]
        rhs = np.zeros((order, len(batch)), order="F")
        rhs[batch, np.arange(len(batch))] = 1.0
        response[:, lower:lower + len(batch)] = factor.solve(rhs)[positions]
    return response


def pack_edits(edits):
    return (
        np.fromiter((p for p, _, _ in edits), dtype=np.int64),
        np.fromiter((e for _, e, _ in edits), dtype=np.int64),
        np.fromiter((g for _, _, g in edits), dtype=np.float64),
    )

"""Exact graph counts by Boolean factor elimination."""

from collections import deque
from dataclasses import dataclass
from heapq import heapify, heappop, heappush
from itertools import combinations


@dataclass(frozen=True)
class Graph:
    order: int
    edges: tuple[tuple[int, int], ...]

    def __post_init__(self):
        pairs = {tuple(sorted(edge)) for edge in self.edges}
        if self.order < 0 or len(pairs) != len(self.edges) or any(
            not 0 <= u < v < self.order for u, v in pairs
        ):
            raise ValueError("expected a simple graph on vertices 0 through order − 1")

    def neighbors(self):
        adjacency = [set() for _ in range(self.order)]
        for u, v in self.edges:
            adjacency[u].add(v)
            adjacency[v].add(u)
        return adjacency


def girth(graph):
    """Return the length of a shortest cycle, or None for a forest."""
    adjacency = graph.neighbors()
    best = graph.order + 1
    for root in range(graph.order):
        depth = {root: 0}
        parent = {root: -1}
        queue = deque([root])
        while queue:
            v = queue.popleft()
            if 2 * depth[v] >= best:
                continue
            for u in adjacency[v]:
                if u not in depth:
                    depth[u] = depth[v] + 1
                    parent[u] = v
                    queue.append(u)
                elif parent[v] != u and parent[u] != v:
                    best = min(best, depth[v] + depth[u] + 1)
    return best if best <= graph.order else None


def is_bipartite(graph):
    adjacency = graph.neighbors()
    colors = {}
    for root in range(graph.order):
        if root in colors:
            continue
        colors[root] = 0
        queue = [root]
        while queue:
            vertex = queue.pop()
            for neighbor in adjacency[vertex]:
                if neighbor not in colors:
                    colors[neighbor] = 1 - colors[vertex]
                    queue.append(neighbor)
                elif colors[neighbor] == colors[vertex]:
                    return False
    return True


def branch_vertices(graph):
    """Count the vertices of degree at least three in the 2-core."""
    adjacency = graph.neighbors()
    leaves = deque(u for u, neighbors in enumerate(adjacency) if len(neighbors) == 1)
    while leaves:
        leaf = leaves.popleft()
        if len(adjacency[leaf]) != 1:
            continue
        neighbor = adjacency[leaf].pop()
        adjacency[neighbor].remove(leaf)
        if len(adjacency[neighbor]) == 1:
            leaves.append(neighbor)
    return sum(len(neighbors) >= 3 for neighbors in adjacency)


def independent_partition(graph, weight=1):
    """Return the weighted independent-set count and the greedy induced width."""
    adjacency = graph.neighbors()
    incidence = [set() for _ in adjacency]
    factors = {}
    for index, (u, v) in enumerate(graph.edges):
        factors[index] = ((u, v), (1, 1, 1, 0))
        incidence[u].add(index)
        incidence[v].add(index)

    pending = [(len(neighbors), v) for v, neighbors in enumerate(adjacency)]
    heapify(pending)
    live = set(range(graph.order))
    width = 0
    scalar = 1
    next_id = len(factors)

    while live:
        degree, vertex = heappop(pending)
        if vertex not in live or degree != len(adjacency[vertex]):
            continue
        live.remove(vertex)
        width = max(width, degree)
        neighbors = tuple(sorted(adjacency[vertex]))
        positions = {v: i for i, v in enumerate((vertex, *neighbors))}
        projections = []
        for index in tuple(incidence[vertex]):
            scope, table = factors.pop(index)
            for v in scope:
                incidence[v].remove(index)
            projections.append((tuple(positions[v] for v in scope), table))

        def product(state):
            value = 1
            for bits, table in projections:
                index = sum(((state >> bit) & 1) << i for i, bit in enumerate(bits))
                value *= table[index]
                if not value:
                    break
            return value

        table = tuple(
            product(state << 1) + weight * product((state << 1) | 1)
            for state in range(1 << degree)
        )
        if not neighbors:
            scalar *= table[0]
            continue

        factors[next_id] = (neighbors, table)
        for u in neighbors:
            incidence[u].add(next_id)
            adjacency[u].remove(vertex)
            adjacency[u].update(neighbors)
            adjacency[u].remove(u)
            heappush(pending, (len(adjacency[u]), u))
        next_id += 1

    return scalar, width


def line_graph(graph):
    incident = [[] for _ in range(graph.order)]
    for index, (u, v) in enumerate(graph.edges):
        incident[u].append(index)
        incident[v].append(index)
    return Graph(len(graph.edges), tuple(pair for edges in incident for pair in combinations(edges, 2)))


def maximum_matching_count(graph):
    """Return the maximum size and number of maximum matchings."""
    line = line_graph(graph)
    bits_per_coefficient = line.order + 1
    base = 1 << bits_per_coefficient
    value, _ = independent_partition(line, weight=base)
    size = (value.bit_length() - 1) // bits_per_coefficient
    return size, value >> (bits_per_coefficient * size)

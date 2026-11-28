"""Sudoku blank graphs built from two permutations and a matched set of blanks."""

from collections import defaultdict
from heapq import heappop, heappush
from math import isqrt

from research.three_candidates import Graph, GraphBuilder


def wire_graph(first, second, *, internal_pairs):
    """Keep the identity matching and replace two permutations by two-color paths."""
    size = len(first)
    if size < 1 or list(range(size)) != sorted(first) or sorted(first) != sorted(second):
        raise ValueError("expected two permutations of the same nonempty set")
    if internal_pairs < 3:
        raise ValueError("each path requires at least three pairs for the predecessor pins")
    graph = GraphBuilder()
    graph.vertex_counts = [size, size]
    matched_edges = tuple(graph.edge((0, i), (1, i), color=3) for i in range(size))
    for color, permutation in enumerate((first, second), 1):
        for i, target in enumerate(permutation):
            graph.wire((0, i), (1, target), color, 3, True, internal_pairs=internal_pairs)
    graph.close_wire_pins(offset=-1, pairs_per_path=internal_pairs)
    return Graph(graph.vertex_counts[0], tuple(graph.edges), matched_edges, tuple(graph.colors))


def incidence_permutations(edges):
    """Cycle incident edge labels at each endpoint of a simple bipartite graph."""
    left = defaultdict(list)
    right = defaultdict(list)
    for index, (a, b) in enumerate(edges):
        left[a].append(index)
        right[b].append(index)

    def rotate(incidence):
        permutation = [0] * len(edges)
        for labels in incidence.values():
            for current, successor in zip(labels, labels[1:] + labels[:1]):
                permutation[current] = successor
        return tuple(permutation)

    return rotate(left), rotate(right)


def sl2_permutations(prime):
    """Right multiplication by the two unipotent Sanov generators."""
    if prime < 3 or any(prime % divisor == 0 for divisor in range(2, isqrt(prime) + 1)):
        raise ValueError("expected an odd prime")
    matrices = []
    for a in range(prime):
        for c in range(prime):
            if a:
                inverse = pow(a, -1, prime)
                matrices.extend((a, b, c, (1 + b * c) * inverse % prime) for b in range(prime))
            elif c:
                b = -pow(c, -1, prime) % prime
                matrices.extend((a, b, c, d) for d in range(prime))
    index = {matrix: i for i, matrix in enumerate(matrices)}
    first = tuple(index[a, (b + 2 * a) % prime, c, (d + 2 * c) % prime] for a, b, c, d in matrices)
    second = tuple(index[(a + 2 * b) % prime, b, (c + 2 * d) % prime, d] for a, b, c, d in matrices)
    return first, second


def sl2_blank_girth(first, second, *, internal_pairs):
    """Compute weighted girth using the transitive action on each matching."""
    size = len(first)
    adjacency = [[] for _ in range(2 * size)]
    for group, weight in ((range(size), 1), (first, 2 * internal_pairs + 1), (second, 2 * internal_pairs + 1)):
        for left, image in enumerate(group):
            right = size + image
            adjacency[left].append((right, weight))
            adjacency[right].append((left, weight))

    def return_distance(excluded):
        distance = {0: 0}
        pending = [(0, 0)]
        while pending:
            length, vertex = heappop(pending)
            if length != distance[vertex]:
                continue
            if vertex == excluded:
                return length
            for neighbor, weight in adjacency[vertex]:
                if vertex == 0 and neighbor == excluded:
                    continue
                candidate = length + weight
                if neighbor not in distance or candidate < distance[neighbor]:
                    distance[neighbor] = candidate
                    heappush(pending, (candidate, neighbor))
        raise ValueError("expected an alternate path in the cubic Cayley graph")

    return min(weight + return_distance(neighbor) for neighbor, weight in adjacency[0])

"""Single-query and compact modular reductions for maximum-matching counts."""

from math import gcd

from graph_counts import Graph
from stretching import attach_cycles_to_leaves, replace_by_maximum_wires, subdivide


def modular_cap(diamonds: int, stretch: int) -> tuple[Graph, int]:
    """Return a leafless one-port graph with state counts 4 and 2R."""
    if diamonds < 1 or stretch < 1:
        raise ValueError("expected at least one wire diamond and a positive stretch")
    source, sink, cursor = 0, 1, 2
    next_vertex = 3
    arcs = [(source, cursor)]
    for _ in range(diamonds - 1):
        top, bottom, merge = range(next_vertex, next_vertex + 3)
        arcs.extend(((cursor, top), (cursor, bottom), (top, merge), (bottom, merge)))
        cursor = merge
        next_vertex += 3
    arcs.append((cursor, sink))
    network = subdivide(Graph(next_vertex, tuple(arcs)), stretch)
    arcs = list(network.edges)
    next_vertex = network.order
    for base, length in ((source, stretch + 1), (sink, 6 * stretch + 2)):
        private = range(next_vertex, next_vertex + length - 1)
        cycle = (base, *private, base)
        arcs.extend(zip(cycle, cycle[1:]))
        next_vertex += length - 1
    diagonal = [(2 * vertex, 2 * vertex + 1) for vertex in range(next_vertex)]
    crossings = [(2 * start, 2 * end + 1) for start, end in arcs]
    return Graph(2 * next_vertex, tuple(diagonal + crossings)), 2 * source + 1


def _nonisolated_source(graph: Graph) -> Graph:
    degree = tuple(map(len, graph.neighbors()))
    if any(value > 3 for value in degree):
        raise ValueError("the reduction requires a subcubic source")
    kept = {vertex: i for i, vertex in enumerate(v for v, d in enumerate(degree) if d)}
    return Graph(len(kept), tuple((kept[u], kept[v]) for u, v in graph.edges))


def single_query(graph: Graph, stretch: int) -> tuple[Graph, int, int]:
    """Return the oracle graph, its modulus, and the inverse multiplier."""
    graph = _nonisolated_source(graph)
    wired, modulus, _ = replace_by_maximum_wires(graph, stretch=stretch)
    cap, port = modular_cap(len(graph.edges) + 1, stretch)
    leaves = [vertex for vertex, neighbors in enumerate(wired.neighbors()) if len(neighbors) == 1]
    edges = list(wired.edges)
    offset = wired.order
    for vertex in leaves:
        edges.extend((offset + start, offset + end) for start, end in cap.edges)
        edges.append((vertex, offset + port))
        offset += cap.order
    return Graph(offset, tuple(edges)), modulus, pow(4, -len(leaves), modulus)


def compact_query(graph: Graph, modulus: int) -> tuple[Graph, int]:
    """Return the compact odd-path oracle graph and the inverse multiplier."""
    if modulus < 3 or modulus % 2 == 0:
        raise ValueError("expected an odd modulus of at least three")
    graph = _nonisolated_source(graph)
    leaves = sum(len(neighbors) == 1 for neighbors in graph.neighbors())
    padded = attach_cycles_to_leaves(subdivide(graph, 2 * modulus + 1), 2 * modulus)
    return padded, pow(2, -leaves, modulus)


def recover_crt(residues: list[tuple[int, int]], edge_count: int) -> int:
    """Recover the unique count using corrected (remainder, modulus) pairs."""
    value, product = 0, 1
    for remainder, modulus in residues:
        if modulus < 2 or gcd(product, modulus) != 1:
            raise ValueError("expected pairwise coprime moduli")
        correction = (remainder - value) * pow(product, -1, modulus) % modulus
        value += product * correction
        product *= modulus
    if product <= 1 << edge_count:
        raise ValueError("the product of moduli must exceed the source count bound")
    return value

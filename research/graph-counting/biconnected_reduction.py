"""Modular reductions to biconnected, high-girth bipartite graphs."""

from collections import deque
from dataclasses import dataclass
from math import gcd

import networkx as nx

from graph_counts import Graph


@dataclass(frozen=True)
class TwoPort:
    graph: Graph
    left: int
    right: int
    near_left: tuple[int, ...] = ()
    near_right: tuple[int, ...] = ()


@dataclass(frozen=True)
class Query:
    graph: Graph
    modulus: int
    inverse: int
    stretch: int
    ears: int


class DirectedNetwork:
    def __init__(self):
        self.order = 2
        self.arcs = []

    def vertex(self):
        vertex = self.order
        self.order += 1
        return vertex

    def chain(self, start, end, length):
        path = (start, *(self.vertex() for _ in range(length - 1)), end)
        self.arcs.extend(zip(path, path[1:]))
        return path

    def arm(self, start, end, diamonds, stretch, *, extra_tail=0):
        cursor = self.vertex()
        stem = self.chain(start, cursor, stretch)
        for _ in range(diamonds):
            top, bottom, merge = (self.vertex() for _ in range(3))
            self.chain(cursor, top, stretch)
            self.chain(cursor, bottom, stretch)
            self.chain(top, merge, stretch)
            self.chain(bottom, merge, stretch)
            cursor = merge
        tail = self.chain(cursor, end, stretch + extra_tail)
        return stem, tail

    def split(self):
        diagonals = [(2 * v, 2 * v + 1) for v in range(self.order)]
        arcs = [(2 * source, 2 * target + 1) for source, target in self.arcs]
        return Graph(2 * self.order, tuple(diagonals + arcs))


def signal_wire(diamonds, stretch):
    network = DirectedNetwork()
    stem, tail = network.arm(0, 1, diamonds, stretch)
    near_left = tuple(port for v in stem[:-1] for port in (2 * v + 1, 2 * v))
    near_right = tuple(port for v in reversed(tail[1:]) for port in (2 * v, 2 * v + 1))
    return TwoPort(network.split(), 1, 2, near_left, near_right)


def neutral_wire(diamonds, stretch):
    network = DirectedNetwork()
    network.arm(0, 1, diamonds, stretch, extra_tail=1)
    network.arm(1, 0, diamonds, stretch, extra_tail=1)
    return TwoPort(network.split(), 1, 3)


def _path_signal(prime):
    order = 2 * prime
    return TwoPort(Graph(order, tuple((i, i + 1) for i in range(order - 1))), 0, order - 1,
                   tuple(range(order)), tuple(reversed(range(order))))


def _cycle_ear(prime):
    order = 4 * prime
    return TwoPort(Graph(order, tuple((i, (i + 1) % order) for i in range(order))), 0, 2 * prime)


def _source(source):
    graph = nx.Graph()
    graph.add_nodes_from(range(source.order))
    graph.add_edges_from(source.edges)
    if (not source.edges or not nx.is_connected(graph)
            or max(map(len, source.neighbors())) > 3 or not nx.is_bipartite(graph)):
        raise ValueError("expected connected, nontrivial, bipartite subcubic input")
    planar, rotation = nx.check_planarity(graph)
    if not planar:
        raise ValueError("input must be planar")
    return graph, rotation, nx.bipartite.color(graph)


def _port_locations(outside, color, spare, single):
    requested_colors = (color, 0, color, 0)
    ports = [outside] if single else []
    candidates = deque(enumerate(spare, 1))
    for wanted in requested_colors[len(ports):]:
        while candidates:
            distance, vertex = candidates.popleft()
            if color ^ (distance % 2) == wanted:
                ports.append(vertex)
                break
        else:
            raise ValueError("the stem is too short for the four ordered ports")
    return ports


def _attach(edges, next_vertex, gadget, a, b):
    edges.extend((next_vertex + u, next_vertex + v) for u, v in gadget.graph.edges)
    edges.extend(((a, next_vertex + gadget.left), (b, next_vertex + gadget.right)))
    return next_vertex + gadget.graph.order


def _augment(source, rotation, colors, signal, neutral):
    next_vertex = source.order
    edges = []
    corner_ports = {}
    ears = []
    for u, v in source.edges:
        u_left, u_far_left, u_right, u_far_right = _port_locations(
            u, colors[u], (next_vertex + x for x in signal.near_left), len(rotation[u]) == 1,
        )
        v_left, v_far_left, v_right, v_far_right = _port_locations(
            v, colors[v], (next_vertex + x for x in signal.near_right), len(rotation[v]) == 1,
        )
        corner_ports[u, v] = (u_left, u_right)
        corner_ports[v, u] = (v_left, v_right)
        ears.extend(((u_far_left, v_far_right), (u_far_right, v_far_left)))
        next_vertex = _attach(edges, next_vertex, signal, u, v)
    for u in rotation:
        neighbors = list(rotation.neighbors_cw_order(u))
        for v, w in zip(neighbors, neighbors[1:] + neighbors[:1]):
            ears.append((corner_ports[u, v][1], corner_ports[u, w][0]))
    for a, b in ears:
        next_vertex = _attach(edges, next_vertex, neutral, a, b)
    return Graph(next_vertex, tuple(edges)), len(ears)


def odd_stretch_parameters(diamonds, minimum_stretch):
    """Find the even stretch and an odd modulus coprime to both coefficients."""
    if diamonds < 1 or diamonds & (diamonds - 1) or minimum_stretch < 1:
        raise ValueError("expected a power-of-two diamond count and positive stretch")
    paths = 1 << diamonds
    base = max(2, (minimum_stretch + 1) // 2)
    multiplier = 1 + paths * paths
    for half in range(base, base + diamonds + 1):
        stretch = 2 * half
        modulus = 1 + stretch * (5 * paths - 3)
        if gcd(multiplier, modulus) == 1:
            return stretch, modulus, paths, multiplier
    raise AssertionError("each prime of the multiplier excludes at most one candidate")


def single_biconnected(source, minimum_stretch=4):
    graph, rotation, colors = _source(source)
    diamonds = 1 << len(source.edges).bit_length()
    stretch, modulus, paths, multiplier = odd_stretch_parameters(diamonds, minimum_stretch)
    target, ears = _augment(source, rotation, colors, signal_wire(diamonds, stretch),
                            neutral_wire(diamonds, stretch))
    left = {v for v, c in colors.items() if c == 0}
    matching_size = len(nx.bipartite.maximum_matching(graph, top_nodes=left)) // 2
    inverse = pow(multiplier, -ears, modulus) * pow(paths, -matching_size, modulus) % modulus
    return Query(target, modulus, inverse, stretch, ears)


def compact_biconnected(source, modulus):
    if modulus < 11 or modulus % 2 == 0:
        raise ValueError("expected an odd modulus of at least eleven")
    _, rotation, colors = _source(source)
    target, ears = _augment(source, rotation, colors, _path_signal(modulus), _cycle_ear(modulus))
    return Query(target, modulus, pow(2, -ears, modulus), modulus, ears)

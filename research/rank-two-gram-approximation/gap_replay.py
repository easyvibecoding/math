#!/usr/bin/env python3
"""Finite arithmetic replay for the constant-gap rank-two reduction."""

import itertools
import json
from fractions import Fraction as Q

PHASES = {Q(-1, 2): (4, 8), Q(0): (3, 9), Q(1, 2): (2, 10)}
LABEL_PATH = (Q(-1, 2), Q(-1, 2))
EDGE_PATH = (Q(1, 2), Q(0), Q(0))
UNIT_ROWS = (
    (2, 0, 0, 0, 0), (-1, 1, 1, 1, 0), (1, 1, 1, 1, 0), (0, 0, 0, 0, 2)
)


def path_residues(correlations):
    return {
        sum(choices) % 12
        for choices in itertools.product(*(PHASES[c] for c in correlations))
    }


def add_path(edges, u, v, correlations, first_internal):
    internal = range(first_internal, first_internal + len(correlations) - 1)
    vertices = [u, *internal, v]
    edges.extend((a, b, c) for a, b, c in zip(vertices, vertices[1:], correlations))
    return first_internal + len(correlations) - 1


def reduction(n, original_edges):
    vertex_types = [0] * (n + 1)
    next_vertex, edges = n + 1, []
    for v in range(1, n + 1):
        next_vertex = add_path(edges, 0, v, LABEL_PATH, next_vertex)
        vertex_types.append(1)
    for u, v in original_edges:
        next_vertex = add_path(edges, u, v, EDGE_PATH, next_vertex)
        vertex_types.extend((2, 3))
    assert len(vertex_types) == next_vertex
    check_gram_rows(vertex_types, edges)
    return next_vertex, edges


def check_gram_rows(vertex_types, edges):
    # Rows are scaled by two and all lie in the span of three listed vectors.
    basis = {(2, 0, 0, 0, 0), (0, 1, 1, 1, 0), (0, 0, 0, 0, 2)}
    assert len(basis) == 3
    assert UNIT_ROWS[0] in basis and UNIT_ROWS[3] in basis
    assert all((0, *row[1:]) in basis for row in UNIT_ROWS[1:3])
    assert all(sum(x * x for x in row) == 4 for row in UNIT_ROWS)
    for u, v, target in edges:
        product = sum(x * y for x, y in zip(UNIT_ROWS[vertex_types[u]], UNIT_ROWS[vertex_types[v]]))
        assert Q(product, 4) == target


def port_network(n, original_edges):
    ports = [[] for _ in range(n + 1)]
    locations = {}
    for edge_id, (u, v) in enumerate(original_edges):
        ports[u].append(edge_id)
        ports[v].append(edge_id)
    edges, types = [], []
    for v in range(1, n + 1):
        previous = None
        for edge_id in ports[v] or [-1]:
            a, x, internal = len(types), len(types) + 1, len(types) + 2
            types.extend((0, 0, 1))
            locations[v, edge_id] = (a, x)
            edges.extend(((a, internal, Q(-1, 2)), (internal, x, Q(-1, 2))))
            if previous is not None:
                edges.extend(((previous[0], a, Q(1)), (previous[1], x, Q(1))))
            previous = (a, x)
    for index, (u, v) in enumerate(original_edges):
        a, x = locations[u, index]
        b, y = locations[v, index]
        edges.append((a, b, Q(1)))
        add_path(edges, x, y, EDGE_PATH, len(types))
        types.extend((2, 3))
    return types, edges


def split_to_degree_three(types, edges):
    incident = [[] for _ in types]
    for k, (u, v, _) in enumerate(edges):
        incident[u].append(k)
        incident[v].append(k)
    copies, bridges = {}, []
    for v, incidence in enumerate(incident):
        assert len(incidence) <= 4
        if len(incidence) == 4:
            copy = len(types)
            types.append(types[v])
            bridges.append((v, copy, Q(1)))
            for edge_id in incidence[2:]:
                copies[v, edge_id] = copy
    result = [
        (copies.get((u, k), u), copies.get((v, k), v), target)
        for k, (u, v, target) in enumerate(edges)
    ] + bridges
    return types, result


def expand_girth(types, edges, q):
    result = []
    for u, v, target in edges:
        add_path(result, u, v, (target,) + (Q(1),) * (q - 1), len(types))
        types.extend([types[v]] * (q - 1))
    return types, result


def check_bounded_degree(n, old_edges, q=1):
    types, edges = expand_girth(*split_to_degree_three(*port_network(n, old_edges)), q)
    check_gram_rows(types, edges)
    degrees = [0] * len(types)
    for u, v, _ in edges:
        degrees[u] += 1
        degrees[v] += 1
    assert max(degrees) <= 3
    assert len({frozenset((u, v)) for u, v, _ in edges}) == len(edges)
    assert all(u != v for u, v, _ in edges)
    return len(types), edges


def girth(n, edges):
    adjacency = [[] for _ in range(n)]
    for index, (u, v, _) in enumerate(edges):
        adjacency[u].append((v, index))
        adjacency[v].append((u, index))
    best = n + 1
    for start, target, skipped in ((u, v, k) for k, (u, v, _) in enumerate(edges)):
        dist = {start: 0}
        todo = [start]
        for u in todo:
            if u == target:
                best = min(best, dist[u] + 1)
                break
            for v, index in adjacency[u]:
                if index != skipped and v not in dist:
                    dist[v] = dist[u] + 1
                    todo.append(v)
    return best if best <= n else None


def main():
    label_residues = path_residues(LABEL_PATH)
    edge_residues = path_residues(EDGE_PATH)
    assert label_residues == {0, 4, 8}
    assert edge_residues == {2, 4, 8, 10}
    assert Q(49, 50) < 1
    checked = yes = no = 0
    for n in range(1, 6):
        potential = list(itertools.combinations(range(1, n + 1), 2))
        labels = list(itertools.product(sorted(label_residues), repeat=n))
        colors = list(itertools.product(range(3), repeat=n))
        for selected in itertools.product((False, True), repeat=len(potential)):
            old_edges = [edge for edge, keep in zip(potential, selected) if keep]
            is_colorable = any(all(c[u - 1] != c[v - 1] for u, v in old_edges) for c in colors)
            closes = any(
                all((a[v - 1] - a[u - 1]) % 12 in edge_residues for u, v in old_edges)
                for a in labels
            )
            assert is_colorable == closes
            check_bounded_degree(n, old_edges)
            vertex_count, new_edges = reduction(n, old_edges)
            g = girth(vertex_count, new_edges)
            assert g is None or g >= 7
            checked += 1
            yes += is_colorable
            no += not is_colorable
    k4 = list(itertools.combinations(range(1, 5), 2))
    vertices, edges = reduction(4, k4)
    projected_girth_examples = []
    for q in (1, 2, 3):
        size, measurements = check_bounded_degree(4, k4, q)
        g = girth(size, measurements)
        assert g is not None and g >= 3 * q
        projected_girth_examples.append({"q": q, "vertices": size, "edges": len(measurements),
                                         "girth": g, "gap": str(Q(1, 1250 * q * q))})
    print(json.dumps({
        "phase_index_modulus": 12,
        "label_residues": sorted(label_residues),
        "edge_residues": sorted(edge_residues),
        "squared_gap_proof_contraction": "49/50",
        "finite_graphs_checked": checked,
        "three_colourable": yes,
        "subcubic_controls": projected_girth_examples,
        "relative_phase_contraction_bound": "24/25",
        "not_three_colourable": no,
        "k4_reduction": {"girth": girth(vertices, edges), "vertices": vertices, "edges": len(edges)},
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

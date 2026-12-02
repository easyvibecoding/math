"""Replay small witnesses and graph invariants using exact arithmetic."""

from itertools import combinations
import json

from reduce import Graph, connected_copy, octahedron, reduce, regularize, split_ports


def check_structure(graph):
    assert len(list(graph.components())) == 1
    assert all(len(neighbors) == 4 for neighbors in graph.adj)
    triangles = {
        (a, b, c)
        for a, b in graph.edges()
        for c in graph.adj[a] & graph.adj[b]
        if c > b
    }
    assert triangles
    assert all(not (graph.adj[a] & graph.adj[b] & graph.adj[c]) for a, b, c in triangles)
    return {"vertices": len(graph.adj), "edges": len(graph.edges())}


def orthogonal_basis_colour(left, right):
    return next(c for c in range(3) if c not in (left, right))


def assert_axis_gram(graph, colors):
    assert len(colors) == len(graph.adj)
    assert set(colors.values()) == {0, 1, 2}
    for a, b in graph.edges():
        # The Gram entry of two standard basis vectors equals this indicator.
        assert int(colors[a] == colors[b]) == 0


def mixed_witness():
    # Star, triangle and one isolated vertex exercise all connectivity steps.
    original = Graph(10, [(0, i) for i in range(1, 6)] + [(6, 7), (7, 8), (6, 8)])
    source_colors = dict(enumerate([0, 1, 1, 1, 1, 1, 0, 1, 2, 0]))
    connected, hub, arms = connected_copy(original)
    source_colors[hub] = 0
    for middle, representative in arms:
        source_colors[middle] = orthogonal_basis_colour(0, source_colors[representative])
    assert_axis_gram(connected, source_colors)
    split, blocks = split_ports(connected)
    colors = {}
    for vertex, terminals, a, b in blocks:
        source = source_colors[vertex]
        colors.update((terminal, source) for terminal in terminals)
        colors[a], colors[b] = [color for color in range(3) if color != source]
    assert_axis_gram(split, colors)

    regular, fillers = regularize(split)
    for u, v, parts in fillers:
        a = orthogonal_basis_colour(colors[u], colors[u])
        b = orthogonal_basis_colour(a, colors[v])
        c = orthogonal_basis_colour(a, b)
        for part, color in zip(parts, (a, b, c), strict=True):
            colors.update((vertex, color) for vertex in part)
    assert_axis_gram(regular, colors)
    n, m = len(connected.adj), len(connected.edges())
    assert len(regular.adj) == 14 * m + 13 * n
    assert regular.as_json() == reduce(original).as_json()
    stats = check_structure(regular)
    stats["same_vertex_fillers"] = sum(u == v for u, v, _ in fillers)
    assert stats["same_vertex_fillers"] > 0
    return stats


def direct_examples():
    yes = Graph()
    parts = octahedron(yes)
    assert_axis_gram(yes, {v: i for i, part in enumerate(parts) for v in part})
    assert reduce(Graph()).as_json() == yes.as_json()

    no = Graph(7, [(a, b) for a, b in combinations(range(7), 2)
                   if (a - b) % 7 not in (1, 6)])
    controls = []
    for a, b, x, y in [(0, 1, 3, 5), (1, 2, 4, 6)]:
        assert y in no.adj[x] and {x, y} <= (no.adj[a] & no.adj[b])
        controls.append([a, b, x, y])
    assert 2 in no.adj[0]
    return {
        "feasible_K222": check_structure(yes),
        "infeasible_complement_of_C7": check_structure(no),
        "forced_equalities": controls,
    }


if __name__ == "__main__":
    print(json.dumps({
        "direct_examples": direct_examples(),
        "lifted_exact_witness": mixed_witness(),
        "reduced_K4": check_structure(reduce(Graph(4, combinations(range(4), 2)))),
    }, sort_keys=True, indent=2))

"""Verify the integer tree reduction against exact four-edge-colouring constraints."""

import json
from itertools import combinations, product


ORIENTATIONS = tuple(product((1, -1), repeat=2))
ANCHOR_1, ANCHOR_2 = "e1", "e2"
ANCHORS = {ANCHOR_1: (1, 0, 0), ANCHOR_2: (0, 1, 0)}


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def end_path(vertex, parameter):
    t, s = vertex + 2, parameter
    return (0, 1, s), (s * t - t * t, -s, 1), (1, t, t * t)


def build_trees(vertex_count, edges):
    """Give each source edge an eight-vertex tree and a common labelled edge."""
    start = 2 * (vertex_count + 1) ** 2 + 1
    pieces = []
    for i, endpoints in enumerate(edges):
        vectors = dict(ANCHORS)
        links = {frozenset((ANCHOR_1, ANCHOR_2))}
        for end, v in enumerate(endpoints):
            path = [(i, end, step) for step in range(3)]
            vectors.update(zip(path, end_path(v, start + 2 * i + end)))
            walk = [ANCHOR_1, *path]
            links.update(frozenset((u, w)) for u, w in zip(walk, walk[1:]))
        pieces.append((vectors, links))
    return pieces


def orient(vectors, signs):
    a, b = signs
    return {p: (x, a * y, b * z) for p, (x, y, z) in vectors.items()}


def check_faithful(vectors, links):
    assert all(any(u) for u in vectors.values())
    for p, q in combinations(vectors, 2):
        u, v = vectors[p], vectors[q]
        assert any(cross(u, v))
        assert (dot(u, v) == 0) == (frozenset((p, q)) in links)


def check_tree(vectors, links):
    reached = {ANCHOR_1}
    assert len(links) == len(vectors) - 1
    assert all(len(edge) == 2 and edge <= vectors.keys() for edge in links)
    while True:
        expanded = reached.union(*(edge for edge in links if edge & reached))
        if expanded == reached:
            break
        reached = expanded
    assert reached == vectors.keys()


def verify_case(vertex_count, edges, colouring):
    pieces = build_trees(vertex_count, edges)
    oriented = []
    links = set()
    all_labels = dict(ANCHORS)
    for vectors, part_links in pieces:
        check_tree(vectors, part_links)
        assert len(vectors) == 8
        links.update(part_links)
        all_labels.update(vectors)
        motions = {}
        for signs in ORIENTATIONS:
            placed = orient(vectors, signs)
            check_faithful(placed, part_links)
            motions[signs] = [v for p, v in placed.items() if p not in ANCHORS]
        oriented.append(motions)
    check_tree(all_labels, links)

    tests = 0
    for i, j in combinations(range(len(edges)), 2):
        adjacent = bool(set(edges[i]) & set(edges[j]))
        for first, second in product(ORIENTATIONS, repeat=2):
            pairs = list(product(oriented[i][first], oriented[j][second]))
            distinct = all(any(cross(a, b)) for a, b in pairs)
            faithful = distinct and all(dot(a, b) != 0 for a, b in pairs)
            expected = not adjacent or first != second
            assert distinct == faithful == expected
            tests += 1

    if colouring is not None:
        assembly = dict(ANCHORS)
        for (vectors, _), colour in zip(pieces, colouring, strict=True):
            assembly.update((p, v) for p, v in orient(vectors, ORIENTATIONS[colour]).items()
                            if p not in ANCHORS)
        check_faithful(assembly, links)
        certificate = "explicit four-edge colouring"
    else:
        maximum_colour_class = vertex_count // 2
        assert len(edges) > 4 * maximum_colour_class
        certificate = "four matchings cannot cover all edges"

    return {
        "source_vertices": vertex_count,
        "source_edges": len(edges),
        "merged_tree_vertices": len(all_labels),
        "merged_tree_edges": len(links),
        "individual_orientations_checked": len(pieces) * len(ORIENTATIONS),
        "pair_assignments_checked": tests,
        "feasible": colouring is not None,
        "certificate": certificate,
    }


def main():
    bipartite = [(i, j + 4) for i in range(4) for j in range(4)]
    colouring = [(i + j - 4) % 4 for i, j in bipartite]
    report = {
        "K4_4": verify_case(8, bipartite, colouring),
        "K5": verify_case(5, list(combinations(range(5), 2)), None),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

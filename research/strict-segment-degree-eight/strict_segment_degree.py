"""Check the degree counts and forced collinearities in one exact input."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations


PAPPUS_EDGES = (
    (1, 2, 3), (4, 5, 6), (1, 4, 8), (1, 5, 9),
    (2, 4, 7), (2, 6, 9), (3, 5, 7), (3, 6, 8),
)


def crossing_orders(lines):
    orders = [[] for _ in lines]
    coordinates = set()
    for i, j in combinations(range(len(lines)), 2):
        mi, bi = lines[i]
        mj, bj = lines[j]
        x = Fraction(bj - bi, mi - mj)
        point = (x, mi * x + bi)
        assert point not in coordinates
        coordinates.add(point)
        orders[i].append((x, (i, j)))
        orders[j].append((x, (i, j)))
    return [[vertex for _, vertex in sorted(order)] for order in orders]


def check_collinearity_forced(triples, seed, required):
    known = set(seed)
    while True:
        addition = {
            anchor for triple in triples if len(known.intersection(triple)) >= 2
            for anchor in triple
        }
        if addition <= known:
            break
        known.update(addition)
    assert set(required) <= known


def reduction(orders, use_auxiliary_pairs, uniform=False):
    edges = []
    gadget_count = 0
    for line, order in enumerate(orders):
        for i, (left, right) in enumerate(zip(order, order[1:])):
            edge = (left, right)
            if uniform:
                edge += (("padding", line, i),)
            edges.append(edge)
        if use_auxiliary_pairs:
            pairs = [(("a", line, i), ("b", line, i)) for i in range(len(order))]
            triples = [(vertex, a, b) for vertex, (a, b) in zip(order, pairs)]
            for (a, b), (next_a, next_b) in zip(pairs, pairs[1:]):
                triples.extend([(a, b, next_a), (a, b, next_b)])
            check_collinearity_forced(triples, pairs[0], order)
        else:
            triples = list(zip(order, order[1:], order[2:]))
            check_collinearity_forced(triples, order[:2], order)
        for triple in triples:
            labels = {
                i: ("fixer", gadget_count, i) for i in range(1, 7)
            } | dict(zip((7, 8, 9), triple))
            edges.extend(tuple(labels[i] for i in edge) for edge in PAPPUS_EDGES)
            gadget_count += 1

    assert len({frozenset(edge) for edge in edges}) == len(edges)
    degree = Counter(vertex for edge in edges for vertex in edge)
    return {
        "vertices": len(degree),
        "hyperedges": len(edges),
        "minimum_edge_size": min(map(len, edges)),
        "rank": max(map(len, edges)),
        "maximum_degree": max(degree.values()),
        "degree_at_origin": degree[(0, 1)],
        "gadget_count": gadget_count,
    }


def main():
    lines = [(0, 0), (1, 0), (2, 4), (3, 3), (4, -4), (5, -10)]
    orders = crossing_orders(lines)
    assert orders[0][2] == orders[1][2] == (0, 1)
    published = reduction(orders, use_auxiliary_pairs=False)
    modified = reduction(orders, use_auxiliary_pairs=True)
    uniform = reduction(orders, use_auxiliary_pairs=True, uniform=True)
    assert published["maximum_degree"] == published["degree_at_origin"] == 16
    assert modified["maximum_degree"] == modified["degree_at_origin"] == 8
    assert uniform["maximum_degree"] == uniform["degree_at_origin"] == 8
    assert uniform["minimum_edge_size"] == uniform["rank"] == 3
    print(
        json.dumps(
            {"published": published, "auxiliary_pairs": modified, "uniform": uniform},
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

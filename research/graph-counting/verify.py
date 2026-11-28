"""Check the counting reductions on explicit graphs and emit reproducible results."""

import json
from fractions import Fraction
from itertools import combinations, product
from math import prod

from graph_counts import (
    Graph,
    branch_vertices,
    girth,
    independent_partition,
    is_bipartite,
    line_graph,
    maximum_matching_count,
)
from stretching import (
    attach_cycles_to_leaves,
    fibonacci,
    maximum_wire,
    ported_grid,
    recover_stretched_count,
    replace_by_maximum_wires,
    subdivide,
)


def small_graphs():
    for order in range(5):
        pairs = tuple(combinations(range(order), 2))
        for selected in product((False, True), repeat=len(pairs)):
            yield Graph(order, tuple(edge for edge, present in zip(pairs, selected) if present))


def brute_independent_sets(graph):
    return sum(
        all(not (state >> u & 1 and state >> v & 1) for u, v in graph.edges)
        for state in range(1 << graph.order)
    )


def brute_matchings(graph):
    matchings = []
    for size in range(len(graph.edges) + 1):
        for chosen in combinations(graph.edges, size):
            vertices = {v for edge in chosen for v in edge}
            if len(vertices) == 2 * size:
                matchings.append((size, vertices))
    largest = max(size for size, _ in matchings)
    return len(matchings), largest, [vertices for size, vertices in matchings if size == largest]


def verify_fibonacci_reduction():
    checked = 0
    for graph in small_graphs():
        length = 2 * max(graph.order, len(graph.edges)) + 4
        stretched = subdivide(graph, length)
        assert is_bipartite(stretched)
        assert max(map(len, stretched.neighbors()), default=0) <= 3
        initial_girth = girth(graph)
        assert girth(stretched) == (None if initial_girth is None else length * initial_girth)
        independent, _ = independent_partition(stretched)
        matchings, _ = independent_partition(line_graph(stretched))
        assert recover_stretched_count(independent, len(graph.edges), length) == brute_independent_sets(graph)
        assert recover_stretched_count(matchings, len(graph.edges), length) == brute_matchings(graph)[0]
        checked += 1
    return checked


def remove_vertices(graph, removed):
    kept = {v: i for i, v in enumerate(v for v in range(graph.order) if v not in removed)}
    return Graph(len(kept), tuple((kept[u], kept[v]) for u, v in graph.edges if u in kept and v in kept))


def verify_wire_tables():
    checked = 0
    for diamonds, stretch in product(range(4), range(1, 4)):
        interior, modulus, ports = maximum_wire(diamonds, stretch)
        pairs = interior.order // 2
        for occupied in product((0, 1), repeat=2):
            used = sum(occupied)
            remaining = remove_vertices(interior, {v for v, value in zip(ports, occupied) if value})
            size, count = maximum_matching_count(remaining)
            assert (size + used, count) == (pairs + (used == 2), modulus if used == 1 else 1)
            checked += 1
    return checked


def verify_maximum_reduction():
    checked = 0
    for graph in small_graphs():
        stretch = 2
        stretched, modulus, pairs = replace_by_maximum_wires(graph, stretch=stretch)
        assert max(map(len, stretched.neighbors()), default=0) <= 3
        assert is_bipartite(stretched) == is_bipartite(graph)
        shortest = girth(stretched)
        assert shortest is None or shortest >= 2 * stretch - 1
        actual_size, count = maximum_matching_count(stretched)
        _, original_size, maximum_matchings = brute_matchings(graph)
        assert actual_size == len(graph.edges) * pairs + original_size
        degrees = [len(neighbors) for neighbors in graph.neighbors()]
        expected = sum(
            prod(1 + degrees[v] * modulus for v in range(graph.order) if v not in used)
            for used in maximum_matchings
        )
        assert count == expected
        assert count % modulus == len(maximum_matchings)
        checked += 1
    return checked


def value_at_zero(samples):
    return sum(
        Fraction(value) * prod(Fraction(-other, position - other) for other, _ in samples if other != position)
        for position, value in samples
    )


def verify_cycle_padding():
    path = Graph(3, ((0, 1), (1, 2)))
    samples = []
    for half_length in (3, 4, 5):
        padded = attach_cycles_to_leaves(path, 2 * half_length)
        assert is_bipartite(padded)
        assert {len(neighbors) for neighbors in padded.neighbors()} <= {2, 3}
        assert girth(padded) == 2 * half_length
        size, count = maximum_matching_count(padded)
        assert size == 1 + 2 * half_length
        assert count == 4 * (2 + half_length)
        samples.append((half_length, count))
    assert value_at_zero(samples) / 4 == 2
    return [dict(half_length=half_length, maximum_matchings=count) for half_length, count in samples]


def verify_leafless_recovery():
    path = Graph(3, ((0, 1), (1, 2)))
    stretched, modulus, _ = replace_by_maximum_wires(path, stretch=2)
    leaves = sum(len(neighbors) == 1 for neighbors in stretched.neighbors())
    samples = []
    for half_length in range(3, 4 + leaves):
        graph = attach_cycles_to_leaves(stretched, 2 * half_length)
        assert is_bipartite(graph)
        assert {len(neighbors) for neighbors in graph.neighbors()} <= {2, 3}
        assert girth(graph) == min(girth(stretched), 2 * half_length)
        samples.append((half_length, maximum_matching_count(graph)[1]))
    before_padding = value_at_zero(samples) / (1 << leaves)
    assert before_padding.denominator == 1
    recovered = before_padding.numerator % modulus
    assert recovered == 2
    return {"removed_leaves": leaves, "queries": len(samples), "original_maximum_matchings": recovered}


def verify_grid_family():
    results = []
    for side, length in ((2, 8), (3, 12), (4, 18), (5, 24)):
        base = ported_grid(side)
        graph = subdivide(base, length)
        assert is_bipartite(graph)
        assert girth(graph) == 4 * length
        assert graph.order == 4 * side ** 2 + (length - 1) * (6 * side ** 2 - 2 * side)
        independent, width = independent_partition(graph)
        matchings, line_width = independent_partition(line_graph(graph))
        modulus = fibonacci(length - 1)
        assert recover_stretched_count(independent, len(base.edges), length) == independent_partition(base)[0] % modulus
        assert recover_stretched_count(matchings, len(base.edges), length) == independent_partition(line_graph(base))[0] % modulus
        results.append({
            "grid_side": side, "path_length": length, "vertices": graph.order, "girth": 4 * length,
            "branch_vertices": branch_vertices(graph), "independent_count_bits": independent.bit_length(),
            "matching_count_bits": matchings.bit_length(), "induced_width": width, "line_induced_width": line_width,
        })
    return results


def maximum_example():
    path = Graph(3, ((0, 1), (1, 2)))
    graph, modulus, pairs = replace_by_maximum_wires(path, stretch=10)
    size, count = maximum_matching_count(graph)
    assert size == 2 * pairs + 1 and count % modulus == 2
    return {
        "vertices": graph.order, "girth": girth(graph), "maximum_size": size,
        "maximum_matchings": count, "modulus": modulus, "original_maximum_matchings": count % modulus,
    }


def main():
    print(json.dumps({
        "ordinary_recovery_graphs": verify_fibonacci_reduction(),
        "wire_boundary_cases": verify_wire_tables(),
        "maximum_recovery_graphs": verify_maximum_reduction(),
        "maximum_example": maximum_example(),
        "cycle_padding": verify_cycle_padding(),
        "leafless_recovery": verify_leafless_recovery(),
        "grid_family": verify_grid_family(),
    }, indent=2))


if __name__ == "__main__":
    main()

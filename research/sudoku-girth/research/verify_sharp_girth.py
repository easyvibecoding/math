"""Independently check projected solutions, native clues, and weighted girth."""

import json
from itertools import product

from research.sharp_girth import incidence_permutations, sl2_blank_girth, sl2_permutations, wire_graph
from research.three_candidates import edge_domains, latin_square
from research.verify_local_consistency import inspect_graph, shortest_cycle
from research.verify_three_candidates import graph_solutions, sparse_sudoku_completions
from sudoku_general import embed_latin_square


def projected_independent_sets(edges):
    left = sorted({a for a, _ in edges})
    right = sorted({b for _, b in edges})
    solutions = set()
    for bits in product((False, True), repeat=len(left) + len(right)):
        active_left = dict(zip(left, bits))
        active_right = dict(zip(right, bits[len(left):]))
        if not any(active_left[a] and active_right[b] for a, b in edges):
            solutions.add(tuple(1 if active_left[a] else 2 if active_right[b] else 3 for a, b in edges))
    return solutions


def check_incidence_counts():
    possible_edges = tuple(product(range(3), repeat=2))
    checked = 0
    for pattern in product((False, True), repeat=len(possible_edges)):
        edges = tuple(edge for edge, present in zip(possible_edges, pattern) if present)
        if not edges:
            continue
        expected = projected_independent_sets(edges)
        graph = wire_graph(*incidence_permutations(edges), internal_pairs=3)
        colorings = graph_solutions(graph, len(expected) + 1)
        projected = {tuple(solution[i] for i in graph.variable_edges) for solution in colorings}
        assert len(colorings) == len(expected) and projected == expected
        assert graph.witness in colorings
        for edge, colors in edge_domains(graph).items():
            assert {coloring[edge] for coloring in colorings} == colors
        checked += 1
    return checked


def check_native_boards():
    report = []
    for edges in (((0, 0),), ((0, 0), (0, 1)), tuple(product(range(2), repeat=2))):
        expected = len(projected_independent_sets(edges))
        graph = wire_graph(*incidence_permutations(edges), internal_pairs=3)
        board = embed_latin_square(latin_square(graph))
        side = graph.order ** 2
        solutions, widths = sparse_sudoku_completions(board, side, expected + 1)
        assert len(solutions) == expected
        assert widths == {2: 14 * len(edges), 3: len(edges)}
        witness = embed_latin_square(latin_square(graph, use_witness=True))
        assert tuple((cell, digit) for cell, digit in enumerate(witness) if not board[cell]) in solutions
        support = {cell: set() for cell, digit in enumerate(board) if not digit}
        for solution in solutions:
            for cell, digit in solution:
                support[cell].add(digit)
        assert all(len(colors) >= 2 for colors in support.values())
        assert sum(len(colors) == 3 for colors in support.values()) == len(edges)
        report.append({"edges": len(edges), "sudoku_side": side, "solutions": len(solutions)})
    return report


def check_algebraic_family():
    report = []
    for prime, pairs in ((3, 3), (5, 3), (7, 5), (11, 8), (13, 10)):
        first, second = sl2_permutations(prime)
        size = len(first)
        assert size == prime * (prime ** 2 - 1)
        assert all(i != a and i != b and a != b for i, (a, b) in enumerate(zip(first, second)))
        graph = wire_graph(first, second, internal_pairs=pairs)
        widths, adjacency = inspect_graph(graph)
        assert widths == {2: 2 * size * (2 * pairs + 1), 3: size}
        assert graph.order == (1 + 2 * pairs) * size
        original_girth = sl2_blank_girth(first, second, internal_pairs=0)
        girth = sl2_blank_girth(first, second, internal_pairs=pairs)
        assert (pairs + 1) * original_girth <= girth <= (2 * pairs + 1) * original_girth
        assert 3 ** original_girth + 1 >= prime
        record = {
            "prime": prime, "subdivision_pairs": pairs, "blank_graph_vertices": len(adjacency),
            "sudoku_side": graph.order ** 2, "ternary_cells": size,
            "skeleton_girth": original_girth, "blank_graph_girth": girth,
        }
        if prime <= 5:
            assert girth == shortest_cycle(adjacency)
            record["expanded_bfs_verified"] = True
        report.append(record)
    return report


def main():
    print(json.dumps({
        "bipartite_inputs_with_nonempty_edge_set": check_incidence_counts(),
        "native_boards": check_native_boards(),
        "algebraic_family": check_algebraic_family(),
    }, indent=2))


if __name__ == "__main__":
    main()

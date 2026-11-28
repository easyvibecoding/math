"""Reproduce the counting-core checks using truth tables and independent exact cover."""

import csv
import gzip
import json
import platform
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from statistics import median
from time import perf_counter

from research.candidate_excess import (
    count_by_excess,
    count_cnf,
    count_completions,
    exact_one_clauses,
    parity_core,
    sudoku_exact_one,
)
from research.exact_one import ExactOne
from research.three_candidates import build_graph, count_width_three, latin_square
from research.verify_three_candidates import ROOT, sparse_sudoku_completions
from sudoku_general import Sudoku, embed_latin_square, parse_board


MATERIALIZED_CASES = (
    (ExactOne(1, ((0, 0, 0),)), 0),
    (ExactOne(2, ((0, 0, 1),), (False, True)), 1),
    (ExactOne(3, ((0, 1, 2),), (True, False, False)), 3),
)


def check_core(sudoku, puzzle, expected):
    system = sudoku_exact_one(sudoku, puzzle)
    if system is None:
        assert expected == 0
        return None, None
    assert len(system.groups) == 4 * system.cells
    assert sum(map(len, system.groups)) == 4 * system.placements
    assert min(map(len, system.groups), default=2) >= 2
    core = parity_core(system.placements, system.groups)
    if core is None:
        assert expected == 0
    else:
        assert core.long_occurrences <= 12 * system.excess
        assert core.active_components <= core.long_occurrences
        assert core.variables <= 24 * system.excess
        assert len(core.clauses) <= 48 * system.excess
        assert core.count() == expected
    return system, core


def check_signed_encoding():
    checked = 0
    for size in range(3, 7):
        for literals in product((1, -1, 2, -2), repeat=size):
            clauses, unused = exact_one_clauses(literals, 3)
            for values in product((False, True), repeat=2):
                fixed = [(i if value else -i,) for i, value in enumerate(values, 1)]
                expected = sum(values[abs(literal) - 1] == (literal > 0) for literal in literals) == 1
                assert count_cnf(unused - 1, clauses + fixed) == expected
                checked += 1

    assert parity_core(3, ((0, 1), (1, 2), (2, 0))) is None
    assert parity_core(4, ((0, 1), (2, 3))).count() == 4
    assert parity_core(4, ((0, 1), (0, 1, 2), (2, 3))).count() == 2
    return checked


def check_4x4():
    sudoku = Sudoku(2)
    counts = Counter()
    maximum_excess = 0
    widest_cell = 0
    with gzip.open(ROOT / "sudoku4-representatives.csv.gz", "rt") as source:
        for record in csv.DictReader(source):
            puzzle = parse_board(record["puzzle"])
            expected = int(record["solution_count"])
            system, _ = check_core(sudoku, puzzle, expected)
            assert count_by_excess(sudoku, puzzle) == expected
            counts[expected] += 1
            if system is not None:
                maximum_excess = max(maximum_excess, system.excess)
                board_width = max(map(len, system.groups[:system.cells]), default=0)
                widest_cell = max(widest_cell, board_width)
    return {
        "boards": sum(counts.values()), "maximum_excess": maximum_excess,
        "maximum_candidate_set": widest_cell, "counts_by_solutions": dict(sorted(counts.items())),
    }


def check_materialized():
    records = []
    sudoku = Sudoku(23)
    for formula, expected in MATERIALIZED_CASES:
        puzzle = embed_latin_square(latin_square(build_graph(formula)))
        independent, _ = sparse_sudoku_completions(puzzle, sudoku.side, expected + 1)
        assert len(independent) == expected
        system, core = check_core(sudoku, puzzle, expected)
        assert count_by_excess(sudoku, puzzle) == expected
        records.append({
            "side": sudoku.side, "remaining_cells": system.cells, "excess": system.excess,
            "placements": system.placements, "core_variables": core.variables,
            "core_clauses": len(core.clauses), "free_components": core.free_components,
            "solutions": expected,
        })
    return records


def benchmark_materialized():
    methods = (
        ("original_ternary_branching", count_width_three),
        ("binary_branching", count_by_excess),
        ("compressed_cnf", count_completions),
    )
    sudoku = Sudoku(23)
    records = []
    for formula, expected in MATERIALIZED_CASES:
        board = embed_latin_square(latin_square(build_graph(formula)))
        timings = {name: [] for name, _ in methods}
        for repeat in range(6):
            offset = repeat % len(methods)
            for name, method in methods[offset:] + methods[:offset]:
                start = perf_counter()
                actual = method(sudoku, board)
                elapsed = perf_counter() - start
                assert actual == expected
                if repeat:
                    timings[name].append(1000 * elapsed)
        records.append({
            "solutions": expected,
            "median_ms": {name: round(median(samples), 2) for name, samples in timings.items()},
        })
    return {"python": platform.python_version(), "machine": platform.machine(), "samples": records}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true", help="time the three counters on the native 529-by-529 boards")
    if parser.parse_args().benchmark:
        print(json.dumps(benchmark_materialized(), indent=2))
        return
    print(json.dumps({
        "signed_formula_checks": check_signed_encoding(),
        "4x4_corpus": check_4x4(),
        "materialized_puzzles": check_materialized(),
    }, indent=2))


if __name__ == "__main__":
    main()

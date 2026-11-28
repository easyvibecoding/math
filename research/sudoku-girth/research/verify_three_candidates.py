import csv
import gzip
import json
from collections import Counter
from itertools import combinations_with_replacement, product
from math import isqrt
from pathlib import Path

from research.exact_one import ExactOne, from_cnf, with_solution_count
from research.three_candidates import (
    CLAUSE_BOUNDARY_PINS,
    CLAUSE_COLORINGS,
    CLAUSE_EDGES,
    build_graph,
    count_width_three,
    count_width_two,
    latin_square,
)
from sudoku_general import Sudoku, embed_latin_square, parse_board


ROOT = Path(__file__).resolve().parent.parent
COLORS = {1, 2, 3}


def exact_covers(required, options, limit):
    """Algorithm X, with forced rows applied before recursing on a choice."""
    columns = {key: set() for key in required}
    for row, keys in options.items():
        for key in keys:
            columns[key].add(row)
    found = []
    chosen = []

    def cover(row):
        removed = []
        for key in options[row]:
            for conflicting in columns[key]:
                for other in options[conflicting]:
                    if other != key:
                        columns[other].remove(conflicting)
            removed.append(columns.pop(key))
        chosen.append(row)
        return removed

    def uncover(row, removed):
        for key, rows in zip(reversed(options[row]), reversed(removed)):
            columns[key] = rows
            for restored in rows:
                for other in options[restored]:
                    if other != key:
                        columns[other].add(restored)
        chosen.pop()

    def search():
        forced = []
        try:
            while columns:
                choices = min(columns.values(), key=len)
                if not choices:
                    return
                if len(choices) > 1:
                    for row in sorted(choices):
                        removed = cover(row)
                        search()
                        uncover(row, removed)
                        if len(found) == limit:
                            break
                    return
                row = next(iter(choices))
                forced.append((row, cover(row)))
            found.append(tuple(sorted(chosen)))
        finally:
            for row, removed in reversed(forced):
                uncover(row, removed)

    search()
    return found


def colorings(edges, left, right, limit):
    required = [(0, i, 0) for i in range(len(edges))]
    required.extend((side, i, color) for side, colors in enumerate((left, right), 1)
                    for i, used in enumerate(colors) for color in COLORS - used)
    options = {
        (i, color): ((0, i, 0), (1, a, color), (2, b, color))
        for i, (a, b) in enumerate(edges) for color in COLORS - left[a] - right[b]
    }
    return [tuple(color for _, color in picked) for picked in exact_covers(required, options, limit)]


def verify_clause():
    rows = []
    for inputs in product((1, 2), repeat=3):
        left = [{color} for color in (*inputs, 1)]
        right = [set() for _ in range(4)]
        right[3].add(1)
        for col, color in CLAUSE_BOUNDARY_PINS:
            right[col].add(color)
        results = colorings(CLAUSE_EDGES, left, right, 2)
        expected = [CLAUSE_COLORINGS[inputs.index(1)]] if inputs.count(1) == 1 else []
        if results != expected:
            raise RuntimeError(f"incorrect clause signature for {inputs}")
        rows.append({"ports": inputs, "completions": len(results)})
    return rows


def graph_solutions(graph, limit):
    pairs = {(row, col) for row, col, _ in graph.edges}
    expected_degrees = Counter({i: 3 for i in range(graph.order)})
    if len(pairs) != len(graph.edges) or any(
        Counter(edge[side] for edge in graph.edges) != expected_degrees for side in (0, 1)
    ):
        raise RuntimeError("expected a simple cubic bipartite graph")
    left = [set() for _ in range(graph.order)]
    right = [set() for _ in range(graph.order)]
    free = []
    for row, col, pin in graph.edges:
        if pin:
            if pin in left[row] or pin in right[col]:
                raise RuntimeError("precolored edges conflict")
            left[row].add(pin)
            right[col].add(pin)
        else:
            free.append((row, col))
    out = []
    for coloring in colorings(free, left, right, limit):
        uncolored = iter(coloring)
        out.append(tuple(pin or next(uncolored) for _, _, pin in graph.edges))
    return out


def formula_solutions(formula, limit):
    occurrences = [list() for _ in range(formula.variable_count)]
    for i, clause in enumerate(formula.clauses):
        for var in clause:
            occurrences[var].append((1, i))
    variables = [(0, var) for var in range(formula.variable_count)]
    required = variables + [(1, i) for i in range(len(formula.clauses))]
    options = {(var, False): (variables[var],) for var in range(formula.variable_count)}
    for var, clauses in enumerate(occurrences):
        if len(clauses) == len(set(clauses)):
            options[var, True] = (variables[var], *clauses)
    return [tuple(value for _, value in picked) for picked in exact_covers(required, options, limit)]


def compare_graph(formula, graph, assignments):
    clauses = len(formula.clauses)
    if graph.order != 23 * clauses or sum(pin == 0 for _, _, pin in graph.edges) != 52 * clauses:
        raise RuntimeError("incorrect size of the constructed graph")
    completions = graph_solutions(graph, len(assignments) + 1)
    projected = {tuple(colors[index] == 1 for index in graph.variable_edges) for colors in completions}
    if len(completions) != len(assignments) or projected != set(assignments):
        raise RuntimeError("the graph did not preserve the solution set")
    if graph.witness is not None and graph.witness not in completions:
        raise RuntimeError("reference coloring did not lift the given assignment")
    return completions


def verify_small_exact_one():
    triples = tuple(combinations_with_replacement(range(3), 3))
    checked = 0
    for length in (1, 2):
        for clauses in combinations_with_replacement(triples, length):
            if {var for clause in clauses for var in clause} != {0, 1, 2}:
                continue
            assignments = [bits for bits in product((False, True), repeat=3)
                           if all(sum(bits[var] for var in clause) == 1 for clause in clauses)]
            formula = ExactOne(3, clauses, assignments[0] if assignments else None)
            compare_graph(formula, build_graph(formula), assignments)
            checked += 1
    return checked


def verify_cnf():
    inputs = (
        (0, ()),
        (1, ((),)),
        (1, ((1,), (-1,))),
        (2, ((1,),)),
        (2, ((1, 2), (-1, -2))),
        (3, ((1, 2), (-1, 3))),
    )
    report = []
    for variables, clauses in inputs:
        models = {bits for bits in product((False, True), repeat=variables)
                  if all(any(bits[abs(lit) - 1] == (lit > 0) for lit in clause) for clause in clauses)}
        for reference in (False, True):
            expected = models
            model_width = variables
            if reference:
                expected = {bits + (True,) for bits in models}
                expected.add((False,) * (variables + 1))
                model_width += 1
            formula = from_cnf(clauses, variables, with_reference=reference)
            assignments = formula_solutions(formula, len(expected) + 1)
            if len(assignments) != len(expected) or {bits[:model_width] for bits in assignments} != expected:
                raise RuntimeError("CNF encoding did not preserve the expected models")
            graph = build_graph(formula)
            compare_graph(formula, graph, assignments)
            report.append({
                "source_variables": variables, "cnf": clauses, "with_reference": reference,
                "source_models": len(models), "constructed_models": len(assignments), "box_side": graph.order,
            })
    return report


def verify_multiplicities():
    results = []
    for count in (1, 2, 3, 5, 7, 11, 16, 31):
        formula = with_solution_count(count)
        assignments = formula_solutions(formula, count + 1)
        integers = {sum(bit << i for i, bit in enumerate(bits[:count.bit_length()])) for bits in assignments}
        if integers != set(range(count)) or len(assignments) != count:
            raise RuntimeError(f"incorrect count for {count}")
        graph = build_graph(formula)
        compare_graph(formula, graph, assignments)
        results.append({
            "solutions": count, "box_side": graph.order, "sudoku_side": graph.order ** 2,
            "blank_cells": sum(pin == 0 for _, _, pin in graph.edges),
        })
    return results


def sparse_sudoku_completions(board, side, limit):
    order = isqrt(side)
    filled = [0] * (3 * side)
    blanks = {}
    for cell, digit in enumerate(board):
        row, col = divmod(cell, side)
        box = row // order * order + col // order
        units = (row, side + col, 2 * side + box)
        if digit:
            bit = 1 << (digit - 1)
            for unit in units:
                if filled[unit] & bit:
                    raise RuntimeError("materialized givens do not form a valid partial grid")
                filled[unit] |= bit
        else:
            blanks[cell] = units

    full_mask = (1 << side) - 1
    required = {(0, cell, 0) for cell in blanks}
    for unit, present in enumerate(filled):
        missing = full_mask ^ present
        while missing:
            bit = missing & -missing
            required.add((1, unit, bit))
            missing ^= bit
    options = {}
    counts = Counter()
    for cell, units in blanks.items():
        a, b, c = units
        allowed = full_mask & ~(filled[a] | filled[b] | filled[c])
        counts[allowed.bit_count()] += 1
        while allowed:
            bit = allowed & -allowed
            options[cell, bit.bit_length()] = ((0, cell, 0), *((1, unit, bit) for unit in units))
            allowed ^= bit
    return exact_covers(required, options, limit), counts


def verify_materialized_boards():
    report = []
    sudoku = Sudoku(23)
    for formula, expected in (
        (ExactOne(1, ((0, 0, 0),)), 0),
        (ExactOne(2, ((0, 0, 1),), (False, True)), 1),
        (ExactOne(3, ((0, 1, 2),), (True, False, False)), 3),
    ):
        graph = build_graph(formula)
        latin = latin_square(graph)
        board = embed_latin_square(latin)
        side = graph.order ** 2
        solutions, widths = sparse_sudoku_completions(board, side, expected + 1)
        blank_rows, blank_cols, blank_boxes = Counter(), Counter(), Counter()
        symbols = set()
        for cell, digit in enumerate(board):
            if not digit:
                row, col = divmod(cell, side)
                blank_rows[row] += 1
                blank_cols[col] += 1
                blank_boxes[row // graph.order, col // graph.order] += 1
        if (
            len(solutions) != expected or max(widths) > 3 or max(blank_rows) >= graph.order
            or max((*blank_rows.values(), *blank_cols.values(), *blank_boxes.values())) > 3
        ):
            raise RuntimeError("materialized Sudoku violated a claim")
        for solution in solutions:
            symbols.update(digit for _, digit in solution)
        if not symbols <= {1, 1 + graph.order, 1 + 2 * graph.order}:
            raise RuntimeError("an omitted symbol escaped the three-symbol palette")
        if graph.witness is not None:
            witness = embed_latin_square(latin_square(graph, use_witness=True))
            chosen = tuple((cell, digit) for cell, digit in enumerate(witness) if not board[cell])
            if chosen not in solutions or any(clue and clue != digit for clue, digit in zip(board, witness)):
                raise RuntimeError("reference coloring did not lift to a reference grid")
        closure = sudoku.propagate(board)
        if closure is None:
            raise RuntimeError("expected all three materialized puzzles to stall under singles")
        closed_board, remaining = closure
        closed_solutions, closed_widths = sparse_sudoku_completions(closed_board, side, expected + 1)
        if len(closed_solutions) != expected or closed_widths != Counter({2: 48, 3: 2}):
            raise RuntimeError("unexpected completion count or candidate widths after singles")
        if len(remaining) != sum(closed_widths.values()):
            raise RuntimeError("the propagation and exact-cover encodings disagree on the residual board")
        if count_width_three(sudoku, closed_board) != expected:
            raise RuntimeError("ternary-cell branching disagrees with exact cover")
        report.append({
            "sudoku_side": side, "blank_cells": sum(widths.values()), "candidate_widths": dict(widths),
            "after_singles_candidate_widths": dict(closed_widths), "solutions": len(solutions),
        })
    return report


def verify_width_two():
    counts = Counter()
    sudoku = Sudoku(2)
    with gzip.open(ROOT / "sudoku4-representatives.csv.gz", "rt") as source:
        for row in csv.DictReader(source):
            count = count_width_two(sudoku, parse_board(row["puzzle"]))
            if count is not None:
                if count != int(row["solution_count"]):
                    raise RuntimeError("bivalue count disagrees with the 4×4 corpus")
                counts[count] += 1
    studies = json.loads((ROOT / "sudoku-general-study.json").read_text())["counterexamples_and_certificates"]
    larger = {}
    for side in (9, 16):
        fixture = studies[f"{side}x{side}_two_candidates"]
        count = count_width_two(Sudoku(isqrt(side)), parse_board(fixture["puzzle"]))
        if count != fixture["exact_solution_count"]:
            raise RuntimeError(f"bivalue count disagrees with the {side}×{side} enumeration")
        larger[side] = count
    return {"4x4_verified_counts": dict(sorted(counts.items())), "larger_exact_counts": larger}


def main():
    result = {
        "clause_signature": verify_clause(),
        "small_exact_one_formulas": verify_small_exact_one(),
        "cnf_instances": verify_cnf(),
        "multiplicity_instances": verify_multiplicities(),
        "materialized_sudokus": verify_materialized_boards(),
        "width_two": verify_width_two(),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

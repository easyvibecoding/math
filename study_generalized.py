import json
from collections import Counter
from itertools import permutations, product

from sudoku_general import Sudoku, embed_latin_square, format_board, parse_board


def latin_completions(order):
    rows = tuple(permutations(range(1, order + 1)))
    return tuple(
        sum(square, ())
        for square in product(rows, repeat=order)
        if all(len(set(col)) == order for col in zip(*square))
    )


def no_duplicate_clues(cells):
    clues = [digit for digit in cells if digit]
    return len(clues) == len(set(clues))


def compare_embedding(latin, native_solutions, sudoku):
    expected = {
        embedded for full, embedded in native_solutions.items()
        if all(not clue or clue == digit for clue, digit in zip(latin, full))
    }
    puzzle = embed_latin_square(latin)
    actual, _ = sudoku.search(puzzle, limit=len(expected) + 1)
    if set(actual) != expected or len(actual) != len(expected):
        raise RuntimeError(f"The embedding changed the completion set of {latin}")
    return len(expected)


def verify_order_three_embedding():
    order = 3
    native_solutions = {latin: embed_latin_square(latin) for latin in latin_completions(order)}
    sudoku = Sudoku(order)
    counts = Counter()
    for latin in product(range(order + 1), repeat=order * order):
        rows = [latin[start:start + order] for start in range(0, len(latin), order)]
        if all(no_duplicate_clues(unit) for unit in (*rows, *zip(*rows))):
            count = compare_embedding(latin, native_solutions, sudoku)
            counts[min(2, count)] += 1
    return {
        "latin_order": order,
        "sudoku_side": sudoku.side,
        "locally_valid_partial_latin_squares_checked": counts.total(),
        "unique": counts[1],
        "multiple": counts[2],
        "none": counts[0],
    }


def verify_order_four_embedding():
    order = 4
    native_solutions = {latin: embed_latin_square(latin) for latin in latin_completions(order)}
    sudoku = Sudoku(order)
    latin_inputs = (
        ("empty", (0,) * 16),
        ("one_blank", parse_board("1230/2341/3412/4123")),
        ("conflicting_requirements", parse_board("1230/0004/0000/0000")),
    )
    return {
        "latin_order": order,
        "sudoku_side": sudoku.side,
        "solutions_per_input": {
            label: compare_embedding(latin, native_solutions, sudoku) for label, latin in latin_inputs
        },
    }


def verified_case(puzzle, reference, classification, *, method=None, known_count=None):
    sudoku = Sudoku.for_board(puzzle)
    result = sudoku.check(puzzle, reference=reference)
    computed_count = result["exact_solution_count"]
    exact_count = computed_count if known_count is None else known_count
    limit = exact_count + 1 if exact_count is not None else 2
    enumerated, _ = sudoku.search(puzzle, limit=limit)
    if (
        result["classification"] != classification
        or (method is not None and result["method"] != method)
        or (computed_count is not None and computed_count != exact_count)
        or len(enumerated) != (exact_count if exact_count is not None else 2)
    ):
        raise RuntimeError(f"unexpected classification for {format_board(puzzle, sudoku.side)}")
    for encoded in result["solutions"]:
        completion = parse_board(encoded)
        if any(clue and clue != digit for clue, digit in zip(puzzle, completion)):
            raise RuntimeError("completion conflicts with the puzzle")
        if sudoku.propagate(completion) != (completion, {}) or 0 in completion:
            raise RuntimeError("incorrect completion")
    if len(set(result["solutions"])) != len(result["solutions"]):
        raise RuntimeError("purported alternative is the same as the reference")
    return {"puzzle": format_board(puzzle, sudoku.side), **result, "exact_solution_count": exact_count}


def study():
    puzzle = parse_board("610039400/040020083/020004000/001008060/086900241/000000070/802006000/130090600/004307800")
    reference = parse_board("618739425/749625183/325184796/271548369/586973241/493261578/852416937/137892654/964357812")
    cases = {
        "9x9_unique_beyond_singles": verified_case(puzzle, reference, "unique", method="search"),
        "9x9_one_clue_removed": {
            "removed_clue": [1, 1, puzzle[0]],
            **verified_case((0,) + puzzle[1:], reference, "multiple", known_count=3),
        },
    }

    for order, digits in ((3, (1, 4)), (4, (1, 9))):
        latin = tuple((row + col) % order + 1 for row, col in product(range(order), repeat=2))
        reference = embed_latin_square(latin)
        puzzle = tuple(0 if digit in digits else digit for digit in reference)
        side = order * order
        cases[f"{side}x{side}_two_candidates"] = verified_case(
            puzzle, reference, "multiple", method="two-candidate-components"
        )

    sixteen = parse_board(
        "0030507800BCD000/060800B000FG1204/9AB00E0G02300008/0E0G1030560890B0/"
        "0040670900C00000/6789A00000000300/ABCD0FG020050789/0F000000670000CD/"
        "04000000BC0EF010/7800BCD0FG020006/BCD000000456780A/FG100056080AB000/"
        "00008900C0EFG100/0000C00F01000007/0D0FG023000780AB/0000006080AB0DE0"
    )
    latin = tuple((row + col) % 4 + 1 for row, col in product(range(4), repeat=2))
    cases["16x16_unique_beyond_singles"] = verified_case(
        sixteen, embed_latin_square(latin), "unique", method="search"
    )
    return {
        "solution_preserving_embedding_checks": [verify_order_three_embedding(), verify_order_four_embedding()],
        "counterexamples_and_certificates": cases,
    }


if __name__ == "__main__":
    print(json.dumps(study(), indent=2))

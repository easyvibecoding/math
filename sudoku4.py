import argparse
import csv
import json
import sys
from collections import Counter
from itertools import permutations, product


SIZE = 4
CELL_COUNT = SIZE * SIZE
DIGITS = (1, 2, 3, 4)
DIGIT_ORDERS = tuple(permutations(DIGITS))
DIGIT_BITS = sum(1 << digit for digit in DIGITS)
MASK_COUNT = 1 << CELL_COUNT
ALL_CELLS = MASK_COUNT - 1
BOX_STARTS = (0, 2)
ROWS = tuple(tuple(SIZE * row + col for col in range(SIZE)) for row in range(SIZE))
COLUMNS = tuple(zip(*ROWS))
BOXES = tuple(
    tuple(ROWS[row + dr][col + dc] for dr, dc in product(range(2), repeat=2))
    for row, col in product(BOX_STARTS, repeat=2)
)
UNITS = ROWS + COLUMNS + BOXES
PEERS = tuple(
    tuple(sorted({peer for unit in UNITS if cell in unit for peer in unit} - {cell}))
    for cell in range(CELL_COUNT)
)


def distinct_clues(values):
    clues = [value for value in values if value]
    return len(clues) == len(set(clues))


def band_arrangements(rows):
    """Yield valid pairs of rows sharing two boxes and their column/digit masks."""
    signatures = [
        sum(1 << (SIZE * col + digit - 1) for col, digit in enumerate(row) if digit)
        for row in rows
    ]
    signed_rows = tuple(zip(rows, signatures))
    for (top, top_mask), (bottom, bottom_mask) in product(signed_rows, repeat=2):
        if top_mask & bottom_mask:
            continue
        if all(distinct_clues(top[col:col + 2] + bottom[col:col + 2]) for col in BOX_STARTS):
            yield top + bottom, top_mask | bottom_mask


def full_grids():
    bands = tuple(band_arrangements(DIGIT_ORDERS))
    return tuple(sorted(
        top + bottom
        for (top, top_mask), (bottom, bottom_mask) in product(bands, repeat=2)
        if not top_mask & bottom_mask
    ))


def grid_orbits(grids):
    """Return the least grid and the number of complete grids in each orbit."""
    axis_orders = tuple(
        first + second
        for pair_a, pair_b in permutations(((0, 1), (2, 3)))
        for first, second in product((pair_a, pair_a[::-1]), (pair_b, pair_b[::-1]))
    )
    remaining = set(grids)
    for reference in grids:
        if reference not in remaining:
            continue
        orbit = set()
        for rows, cols in product(axis_orders, repeat=2):
            arranged = tuple(reference[ROWS[row][col]] for row in rows for col in cols)
            transposed = tuple(reference[ROWS[col][row]] for row in rows for col in cols)
            for grid, digits in product((arranged, transposed), DIGIT_ORDERS):
                orbit.add(tuple(digits[digit - 1] for digit in grid))
        if not orbit <= remaining:
            raise RuntimeError("Symmetry did not partition the solution grids")
        remaining.difference_update(orbit)
        yield reference, len(orbit)


def sum_over_supersets(counts):
    """For each 16-bit mask, sum the counts of its supersets."""
    totals = list(counts)
    for cell in range(CELL_COUNT):
        step = 1 << cell
        for start in range(0, MASK_COUNT, 2 * step):
            for mask in range(start, start + step):
                totals[mask] += totals[mask + step]
    return totals


def solution_counts(reference, grids):
    agreement_counts = [0] * MASK_COUNT
    for grid in grids:
        agreement = sum(1 << cell for cell, digit in enumerate(reference) if digit == grid[cell])
        agreement_counts[agreement] += 1
    return sum_over_supersets(agreement_counts)


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def learn_clauses(counts):
    """Learn a monotone CNF from the uniqueness labels alone."""
    return tuple(sorted(
        ALL_CELLS ^ mask
        for mask, count in enumerate(counts)
        if count > 1 and all(counts[mask | bit] == 1 for bit in set_bits(ALL_CELLS ^ mask))
    ))


def predicts_unique(mask, clauses):
    return all(mask & clause for clause in clauses)


def masked_grid(reference, mask):
    return tuple(digit if mask & (1 << cell) else 0 for cell, digit in enumerate(reference))


def solve_singles(puzzle):
    """Fill cells with one candidate. Return a grid only if it fills completely."""
    if not all(distinct_clues(puzzle[cell] for cell in unit) for unit in UNITS):
        return None

    grid = list(puzzle)
    while 0 in grid:
        for cell, digit in enumerate(grid):
            if digit:
                continue
            allowed = DIGIT_BITS
            for peer in PEERS[cell]:
                allowed &= ~(1 << grid[peer])
            if not allowed:
                return None
            if allowed.bit_count() == 1:
                grid[cell] = allowed.bit_length() - 1
                break
        else:
            return None
    return tuple(grid)


def verify_labels(reference, counts, grids, clauses):
    # Independently count completions by intersecting sets of solutions, one clue at a time.
    clue_matches = [
        sum(1 << index for index, grid in enumerate(grids) if grid[cell] == digit)
        for cell, digit in enumerate(reference)
    ]
    matches = [0] * MASK_COUNT
    matches[0] = (1 << len(grids)) - 1
    for mask, count in enumerate(counts):
        if mask:
            bit = mask & -mask
            matches[mask] = matches[mask ^ bit] & clue_matches[bit.bit_length() - 1]
        if matches[mask].bit_count() != count:
            raise RuntimeError(f"Solution counts disagree for {format_grid(reference)} at mask {mask}")
        if predicts_unique(mask, clauses) != (count == 1):
            raise RuntimeError(f"Clause prediction disagrees for {format_grid(reference)} at mask {mask}")
        solved = solve_singles(masked_grid(reference, mask))
        if solved != (reference if count == 1 else None):
            raise RuntimeError(f"Single-candidate rule disagrees for {format_grid(reference)} at mask {mask}")


def locally_valid_count():
    rows = [row for row in product((0, *DIGITS), repeat=SIZE) if distinct_clues(row)]
    band_counts = [0] * MASK_COUNT
    for _, mask in band_arrangements(rows):
        band_counts[mask] += 1
    # A bottom band fits a top band if its column/digit mask avoids every used bit.
    disjoint_counts = sum_over_supersets(reversed(band_counts))
    return sum(count * disjoint for count, disjoint in zip(band_counts, disjoint_counts))


def analyze(grids):
    occurrences = Counter()
    minimal = Counter()
    representatives = []
    for reference, orbit_size in grid_orbits(grids):
        counts = solution_counts(reference, grids)
        clauses = learn_clauses(counts)
        verify_labels(reference, counts, grids, clauses)

        for mask, count in enumerate(counts):
            clues = mask.bit_count()
            occurrences[clues, count] += orbit_size
            if count == 1 and all(counts[mask ^ bit] > 1 for bit in set_bits(mask)):
                minimal[clues] += orbit_size
        representatives.append({
            "solution": format_grid(reference),
            "orbit_size": orbit_size,
            "unique_masks": counts.count(1),
            "clause_masks": list(clauses),
        })

    unique = Counter()
    multiple = Counter()
    for (clues, count), total in occurrences.items():
        # Every distinct puzzle occurs once per completion across the full grid × mask space.
        boards, remainder = divmod(total, count)
        if remainder:
            raise RuntimeError(f"Cannot deduplicate {total} occurrences of {count}-solution puzzles")
        if count == 1:
            unique[clues] = boards
        else:
            multiple[clues] += boards

    raw_boards = (SIZE + 1) ** CELL_COUNT
    locally_valid = locally_valid_count()
    unique_total = unique.total()
    multiple_total = multiple.total()
    return {
        "complete_grids": len(grids),
        "unreduced_grid_mask_pairs": len(grids) * MASK_COUNT,
        "verified_representative_pairs": len(representatives) * MASK_COUNT,
        "distinct_solvable_puzzles": unique_total + multiple_total,
        "unique_puzzles": unique_total,
        "multiple_solution_puzzles": multiple_total,
        "locally_valid_puzzles": locally_valid,
        "locally_valid_unsolvable_puzzles": locally_valid - unique_total - multiple_total,
        "all_input_boards": raw_boards,
        "unsolvable_input_boards": raw_boards - unique_total - multiple_total,
        "minimum_unique_clues": min(unique),
        "maximum_multiple_solution_clues": max(multiple),
        "minimal_unique_puzzles": minimal.total(),
        "clue_counts": [
            {
                "clues": clues,
                "unique": unique[clues],
                "multiple": multiple[clues],
                "minimal_unique": minimal[clues],
            }
            for clues in range(CELL_COUNT + 1)
        ],
        "representatives": representatives,
    }


def write_dataset(grids):
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("solution", "clue_mask", "puzzle", "solution_count"))
    for reference, _ in grid_orbits(grids):
        solution = format_grid(reference)
        for mask, count in enumerate(solution_counts(reference, grids)):
            writer.writerow((solution, mask, format_grid(masked_grid(reference, mask)), count))


def check(puzzle, grids):
    matching = [
        grid for grid in grids
        if all(not clue or clue == digit for clue, digit in zip(puzzle, grid))
    ]
    return {
        "puzzle": format_grid(puzzle),
        "solution_count": len(matching),
        "unique_by_singles": solve_singles(puzzle) is not None,
        "example_solutions": [format_grid(grid) for grid in matching[:2]],
    }


def format_grid(grid):
    return "/".join("".join(str(grid[cell]) for cell in row) for row in ROWS)


def parse_puzzle(value):
    cells = "".join(value.split()).replace(".", "0")
    if "/" in cells:
        rows = cells.split("/")
        if len(rows) != SIZE or any(len(row) != SIZE for row in rows):
            raise argparse.ArgumentTypeError("expected four rows of four cells")
        cells = "".join(rows)
    if len(cells) != CELL_COUNT or any(cell not in "01234" for cell in cells):
        raise argparse.ArgumentTypeError("expected 16 cells with digits 1 to 4, or 0 or . for blanks")
    return tuple(map(int, cells))


def main():
    parser = argparse.ArgumentParser(description="Exact study of 4×4 Sudoku uniqueness")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("analyze", help="learn and verify rules for every clue pattern")
    commands.add_parser("dataset", help="write the full representative dataset as CSV")
    puzzle_command = commands.add_parser("check", help="count solutions of one puzzle")
    puzzle_command.add_argument("puzzle", type=parse_puzzle)
    args = parser.parse_args()

    grids = full_grids()
    if args.command == "dataset":
        write_dataset(grids)
    elif args.command == "check":
        print(json.dumps(check(args.puzzle, grids), indent=2))
    else:
        print(json.dumps(analyze(grids), indent=2))


if __name__ == "__main__":
    main()

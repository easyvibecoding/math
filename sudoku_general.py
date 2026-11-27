import argparse
import json
from math import isqrt


SYMBOLS = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"


class Sudoku:
    def __init__(self, order):
        if type(order) is not int or order < 1:
            raise ValueError("box side must be a positive integer")
        self.side = order * order
        self.all_digits = (1 << self.side) - 1
        units = [[] for _ in range(3 * self.side)]
        self.cell_units = []
        for cell in range(self.side * self.side):
            row, col = divmod(cell, self.side)
            box = row // order * order + col // order
            memberships = (row, self.side + col, 2 * self.side + box)
            self.cell_units.append(memberships)
            for unit in memberships:
                units[unit].append(cell)
        self.units = tuple(map(tuple, units))

    @classmethod
    def for_board(cls, board):
        order = isqrt(isqrt(len(board)))
        if order < 1 or order ** 4 != len(board):
            raise ValueError("expected an n²×n² board with n×n boxes")
        return cls(order)

    def validate_cells(self, board):
        if len(board) != self.side * self.side:
            raise ValueError(f"expected {self.side} rows of {self.side} cells")
        if any(type(digit) is not int or not 0 <= digit <= self.side for digit in board):
            raise ValueError(f"each cell must be an integer from 0 through {self.side}")

    def propagate(self, puzzle, *, hidden=True):
        """Apply forced moves and return the grid and remaining candidates, or a contradiction."""
        self.validate_cells(puzzle)
        board = list(puzzle)
        used = [0] * len(self.units)
        blanks = set()
        for cell, digit in enumerate(board):
            if digit == 0:
                blanks.add(cell)
                continue
            bit = 1 << (digit - 1)
            for unit in self.cell_units[cell]:
                if used[unit] & bit:
                    return None
                used[unit] |= bit

        while blanks:
            candidates = {}
            forced = None
            for cell in blanks:
                row, col, box = self.cell_units[cell]
                options = self.all_digits & ~(used[row] | used[col] | used[box])
                if not options:
                    return None
                if options.bit_count() == 1:
                    forced = (cell, options)
                    break
                candidates[cell] = options

            if forced is None and hidden:
                for cells, filled in zip(self.units, used):
                    seen = repeated = 0
                    for cell in cells:
                        options = candidates.get(cell, 0)
                        repeated |= seen & options
                        seen |= options
                    if (filled | seen) != self.all_digits:
                        return None
                    single_positions = seen & ~repeated
                    if single_positions:
                        bit = single_positions & -single_positions
                        cell = next(cell for cell in cells if candidates.get(cell, 0) & bit)
                        forced = (cell, bit)
                        break

            if forced is None:
                return tuple(board), candidates
            cell, bit = forced
            board[cell] = bit.bit_length()
            for unit in self.cell_units[cell]:
                used[unit] |= bit
            blanks.remove(cell)
        return tuple(board), {}

    def search(self, puzzle, *, limit=2, exclude=None):
        """Enumerate up to limit completions and count states that required branching."""
        if type(limit) is not int or limit < 1:
            raise ValueError("solution limit must be a positive integer")
        self.validate_cells(puzzle)
        excluded = tuple(exclude) if exclude is not None else None
        stack = [puzzle]
        solutions = []
        branches = 0
        while stack and len(solutions) < limit:
            result = self.propagate(stack.pop())
            if result is None:
                continue
            board, candidates = result
            if not candidates:
                if board != excluded:
                    solutions.append(board)
                continue

            branches += 1
            cell = min(candidates, key=lambda index: (candidates[index].bit_count(), index))
            options = candidates[cell]
            while options:
                bit = options & -options
                stack.append(board[:cell] + (bit.bit_length(),) + board[cell + 1:])
                options ^= bit
        return solutions, branches

    def _two_candidate_components(self, candidates):
        """Connect the two positions for each missing digit in each unit."""
        neighbors = {cell: set() for cell in candidates}
        for cells in self.units:
            positions = {}
            for cell in cells:
                options = candidates.get(cell, 0)
                while options:
                    bit = options & -options
                    positions.setdefault(bit, []).append(cell)
                    options ^= bit
            for left, right in positions.values():
                neighbors[left].add(right)
                neighbors[right].add(left)

        components = []
        unseen = set(candidates)
        while unseen:
            stack = [unseen.pop()]
            component = []
            while stack:
                cell = stack.pop()
                component.append(cell)
                reached = neighbors[cell] & unseen
                stack.extend(reached)
                unseen.difference_update(reached)
            components.append(sorted(component))
        return sorted(components, key=lambda component: (len(component), component[0]))

    def check(self, puzzle, *, reference=None):
        """Classify a puzzle, optionally using a supplied complete solution."""
        self.validate_cells(puzzle)
        if reference is not None:
            reference = tuple(reference)
            self.validate_cells(reference)
            if (
                0 in reference
                or self.propagate(reference) is None
                or any(clue and clue != digit for clue, digit in zip(puzzle, reference))
            ):
                raise ValueError("reference must be a complete legal solution matching all clues")

        naked = self.propagate(puzzle, hidden=False)
        reduced = self.propagate(naked[0]) if naked is not None else None
        branches = 0
        components = None
        if reduced is None:
            solutions, method = [], "contradiction"
            sizes = []
        else:
            board, candidates = reduced
            sizes = [options.bit_count() for options in candidates.values()]
            if not sizes:
                solutions, method = [board], "singles"
            elif reference is not None and max(sizes) == 2:
                # Each component can be flipped independently to give another completion.
                components = self._two_candidate_components(candidates)
                alternate = list(reference)
                for cell in components[0]:
                    other = candidates[cell] ^ (1 << (reference[cell] - 1))
                    alternate[cell] = other.bit_length()
                solutions, method = [reference, tuple(alternate)], "two-candidate-components"
            elif reference is not None:
                others, branches = self.search(board, limit=1, exclude=reference)
                solutions, method = [reference, *others], "search"
            else:
                solutions, branches = self.search(board)
                method = "search"

        exact_count = len(solutions) if len(solutions) < 2 else None
        coordinates = None
        if components is not None:
            exact_count = 2 ** len(components)
            coordinates = [
                [[cell // self.side + 1, cell % self.side + 1] for cell in group]
                for group in components
            ]
        return {
            "side": self.side,
            "clues": len(puzzle) - sum(digit == 0 for digit in puzzle),
            "naked_single_remaining": len(naked[1]) if naked is not None else None,
            "remaining_after_singles": len(sizes) if reduced is not None else None,
            "largest_candidate_set": max(sizes, default=0) if reduced is not None else None,
            "classification": ("none", "unique", "multiple")[len(solutions)],
            "exact_solution_count": exact_count,
            "two_candidate_components": coordinates,
            "method": method,
            "branch_points": branches,
            "solutions": [format_board(solution, self.side) for solution in solutions],
        }


def embed_latin_square(latin):
    """Apply Yato's solution-preserving embedding to an order-n partial Latin square."""
    order = isqrt(len(latin))
    if order == 0 or order * order != len(latin):
        raise ValueError("the Latin square must have as many rows as columns")
    if any(type(digit) is not int or not 0 <= digit <= order for digit in latin):
        raise ValueError(f"Latin square digits must be integers from 0 through {order}")
    side = order * order
    board = []
    for row in range(side):
        offset = (row % order) * order + row // order
        for col in range(side):
            if row < order and col % order == 0:
                digit = latin[row * order + col // order]
                board.append((digit - 1) * order + 1 if digit else 0)
            else:
                board.append((offset + col) % side + 1)
    return tuple(board)


def format_board(board, side):
    rows = [board[start:start + side] for start in range(0, len(board), side)]
    if side >= len(SYMBOLS):
        return rows
    return "/".join("".join(SYMBOLS[digit] for digit in row) for row in rows)


def parse_board(value):
    try:
        if value.lstrip().startswith("["):
            rows = json.loads(value)
        else:
            compact = "".join(value.split()).upper()
            rows = [[SYMBOLS.index(cell) for cell in row] for row in compact.split("/")]
        if not rows or any(not isinstance(row, list) or len(row) != len(rows) for row in rows):
            raise ValueError("expected a square grid")
        if any(type(digit) is not int for row in rows for digit in row):
            raise ValueError("grid cells must be integers")
        return tuple(digit for row in rows for digit in row)
    except ValueError as error:
        raise argparse.ArgumentTypeError(str(error)) from error


def main():
    parser = argparse.ArgumentParser(description="Investigate generalized square-box Sudoku")
    commands = parser.add_subparsers(dest="command", required=True)
    check = commands.add_parser("check", help="classify a puzzle and show up to two solutions")
    check.add_argument("puzzle", type=parse_board)
    check.add_argument("--reference", type=parse_board, help="one complete solution of the puzzle")
    embed = commands.add_parser("embed", help="embed a partial Latin square into Sudoku")
    embed.add_argument("latin_square", type=parse_board)
    args = parser.parse_args()
    try:
        if args.command == "check":
            result = Sudoku.for_board(args.puzzle).check(args.puzzle, reference=args.reference)
        else:
            sudoku = embed_latin_square(args.latin_square)
            result = {"puzzle": format_board(sudoku, isqrt(len(sudoku)))}
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

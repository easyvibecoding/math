"""Exact Sudoku counting through a signed Boolean core."""

from collections import defaultdict
from dataclasses import dataclass


@dataclass(frozen=True)
class ExactOneSystem:
    cells: int
    placements: int
    groups: tuple[tuple[int, ...], ...]

    @property
    def excess(self):
        return self.placements - 2 * self.cells


@dataclass(frozen=True)
class CountingCore:
    variables: int
    clauses: tuple[tuple[int, ...], ...]
    free_components: int
    active_components: int
    long_occurrences: int

    def count(self):
        return count_cnf(self.variables, self.clauses) << self.free_components


def sudoku_exact_one(sudoku, puzzle):
    """Return the exact-one constraints on placements after both kinds of singles."""
    state = sudoku.propagate(puzzle)
    if state is None:
        return None
    _, candidates = state
    cell_groups = []
    unit_digit_groups = defaultdict(list)
    placement = 0
    for cell, options in sorted(candidates.items()):
        group = []
        while options:
            bit = options & -options
            options ^= bit
            group.append(placement)
            for unit in sudoku.cell_units[cell]:
                unit_digit_groups[unit, bit].append(placement)
            placement += 1
        cell_groups.append(tuple(group))
    groups = tuple(cell_groups + [tuple(group) for group in unit_digit_groups.values()])
    return ExactOneSystem(len(cell_groups), placement, groups)


def exact_one_clauses(literals, next_variable):
    """Encode occurrences with one true literal and uniquely determined auxiliaries."""
    if len(literals) <= 3:
        exclusions = [(-first, -second) for i, first in enumerate(literals) for second in literals[i + 1:]]
        return [literals, *exclusions], next_variable

    clauses = []
    prefix = literals[0]
    for literal in literals[1:]:
        result = next_variable
        next_variable += 1
        clauses.extend((
            (-prefix, -literal),
            (-prefix, result),
            (-literal, result),
            (prefix, literal, -result),
        ))
        prefix = result
    clauses.append((prefix,))
    return clauses, next_variable


def parity_core(placements, groups):
    """Contract opposite pairs and retain a factor of two per free component."""
    neighbors = [[] for _ in range(placements)]
    long_groups = []
    for group in groups:
        if len(group) < 2:
            raise ValueError("propagate singletons and empty groups before contraction")
        if len(group) == 2:
            first, second = group
            neighbors[first].append(second)
            neighbors[second].append(first)
        else:
            long_groups.append(group)

    orientation = [0] * placements
    components = 0
    for root in range(placements):
        if orientation[root]:
            continue
        components += 1
        orientation[root] = components
        stack = [root]
        while stack:
            vertex = stack.pop()
            opposite = -orientation[vertex]
            for neighbor in neighbors[vertex]:
                if orientation[neighbor] == opposite:
                    continue
                if orientation[neighbor]:
                    return None
                orientation[neighbor] = opposite
                stack.append(neighbor)

    active = sorted({abs(orientation[placement]) for group in long_groups for placement in group})
    renumbered = {component: index for index, component in enumerate(active, 1)}
    signed_variables = {
        literal: (renumbered[abs(literal)] if literal > 0 else -renumbered[abs(literal)])
        for literal in orientation if abs(literal) in renumbered
    }
    clauses = []
    next_variable = len(active) + 1
    for group in long_groups:
        literals = tuple(signed_variables[orientation[placement]] for placement in group)
        encoded, next_variable = exact_one_clauses(literals, next_variable)
        clauses.extend(encoded)
    return CountingCore(
        next_variable - 1, tuple(clauses), components - len(active),
        len(active), sum(map(len, long_groups)),
    )


def count_cnf(variables, clauses):
    """A reference model counter that includes all declared variables."""
    def assign(remaining, literal):
        return tuple(
            tuple(value for value in clause if value != -literal)
            for clause in remaining if literal not in clause
        )

    normalized = tuple(
        tuple(dict.fromkeys(clause))
        for clause in clauses if not any(-literal in clause for literal in clause)
    )
    pending = [(normalized, variables)]
    total = 0
    while pending:
        remaining, unassigned = pending.pop()
        while remaining:
            shortest = min(remaining, key=len)
            if len(shortest) != 1:
                break
            remaining = assign(remaining, shortest[0])
            unassigned -= 1
        if not remaining:
            total += 1 << unassigned
        elif shortest:
            literal = shortest[0]
            pending.append((assign(remaining, literal), unassigned - 1))
            pending.append((assign(remaining, -literal), unassigned - 1))
    return total


def count_completions(sudoku, puzzle):
    system = sudoku_exact_one(sudoku, puzzle)
    if system is None:
        return 0
    core = parity_core(system.placements, system.groups)
    return 0 if core is None else core.count()


def count_by_excess(sudoku, puzzle):
    """Count by choosing whether to use a placement in a cell of width at least three."""
    system = sudoku_exact_one(sudoku, puzzle)
    if system is None:
        return 0

    def assign(groups, placement, value):
        if not value:
            return tuple((index, tuple(p for p in group if p != placement)) for index, group in groups)
        rejected = {p for _, group in groups if placement in group for p in group if p != placement}
        return tuple(
            (index, tuple(p for p in group if p not in rejected))
            for index, group in groups if placement not in group
        )

    pending = [tuple(enumerate(system.groups))]
    count = 0
    while pending:
        groups = pending.pop()
        short = next((group for _, group in groups if len(group) <= 1), None)
        while short is not None and len(short) == 1:
            groups = assign(groups, short[0], True)
            short = next((group for _, group in groups if len(group) <= 1), None)
        if short == ():
            continue
        cell = next((group for index, group in groups if index < system.cells and len(group) > 2), None)
        if cell is None:
            placements = sorted({p for _, group in groups for p in group})
            renumbered = {p: i for i, p in enumerate(placements)}
            residual = tuple(tuple(renumbered[p] for p in group) for _, group in groups)
            core = parity_core(len(placements), residual)
            if core is not None:
                count += core.count()
        else:
            pending.append(assign(groups, cell[0], True))
            pending.append(assign(groups, cell[0], False))
    return count

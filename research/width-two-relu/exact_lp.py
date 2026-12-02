"""Two-phase rational simplex with primal points and dual certificates."""

from dataclasses import dataclass
from fractions import Fraction
from typing import Literal, Sequence


ZERO, ONE = Fraction(0), Fraction(1)


@dataclass(frozen=True)
class LPResult:
    status: Literal["optimal", "infeasible", "unbounded"]
    point: tuple[Fraction, ...] | None
    multipliers: tuple[Fraction, ...] | None


class _Tableau:
    """A dictionary of basic variables and both maximization objectives.

    A row stores b and a with its value equal to b - sum(a[j] * x_N[j]).
    The original variables are represented by positive and negative parts.
    """

    def __init__(self, rows: list[list[Fraction]], objective: list[Fraction]):
        self.dimension = len(objective)
        self.row_count = len(rows)
        split_size = 2 * self.dimension
        self.artificial = split_size + self.row_count
        self.basic = list(range(split_size, self.artificial))
        self.nonbasic = [*range(split_size), self.artificial]
        self.rows = [
            row[:-1] + [-value for value in row[:-1]] + [-ONE, row[-1]]
            for row in rows
        ]
        # A negative reduced-cost entry can improve a maximization objective.
        # The original objective is -c·x; the auxiliary one is -artificial.
        self.rows.append(objective + [-value for value in objective] + [ZERO, ZERO])
        self.rows.append([ZERO] * split_size + [ONE, ZERO])

    def pivot(self, leaving: int, entering: int) -> None:
        old_row = self.rows[leaving]
        scale = ONE / old_row[entering]
        new_row = [value * scale if value else ZERO for value in old_row]
        new_row[entering] = scale
        nonzero = [(j, value) for j, value in enumerate(new_row)
                   if j != entering and value]

        for i, row in enumerate(self.rows):
            if i == leaving:
                continue
            factor = row[entering]
            if factor:
                for j, value in nonzero:
                    row[j] -= factor * value
                row[entering] = -factor * scale
        self.rows[leaving] = new_row
        self.basic[leaving], self.nonbasic[entering] = (
            self.nonbasic[entering], self.basic[leaving]
        )

    def optimize(self, objective_row: int, allow_artificial: bool) -> bool:
        """Optimize from a feasible dictionary. Return false if unbounded."""
        while True:
            objective = self.rows[objective_row]
            # Bland's rule prevents cycling at degenerate rational vertices.
            entering = min(
                (j for j, variable in enumerate(self.nonbasic)
                 if objective[j] < ZERO and (allow_artificial or variable != self.artificial)),
                key=self.nonbasic.__getitem__,
                default=None,
            )
            if entering is None:
                return True
            leaving = min(
                (i for i in range(self.row_count) if self.rows[i][entering] > ZERO),
                key=lambda i: (self.rows[i][-1] / self.rows[i][entering], self.basic[i]),
                default=None,
            )
            if leaving is None:
                return False
            self.pivot(leaving, entering)

    def multipliers(self, objective_row: int) -> tuple[Fraction, ...]:
        # A nonbasic slack's reduced-cost entry is its original row multiplier.
        # For a basic slack its reduced cost, hence the multiplier, is zero.
        start = 2 * self.dimension
        values = [ZERO] * self.row_count
        for j, variable in enumerate(self.nonbasic):
            if start <= variable < self.artificial:
                values[variable - start] = self.rows[objective_row][j]
        return tuple(values)

    def point(self) -> tuple[Fraction, ...]:
        values = [ZERO] * self.dimension
        for i, variable in enumerate(self.basic):
            if variable < self.dimension:
                values[variable] += self.rows[i][-1]
            elif variable < 2 * self.dimension:
                values[variable - self.dimension] -= self.rows[i][-1]
        return tuple(values)

    def solve(self) -> LPResult:
        most_negative = min(range(self.row_count), key=lambda i: self.rows[i][-1],
                            default=None)
        if most_negative is not None and self.rows[most_negative][-1] < ZERO:
            # Inserting the artificial variable in the most negative row
            # makes every basic value nonnegative before the first phase.
            self.pivot(most_negative, len(self.nonbasic) - 1)
            auxiliary = self.row_count + 1
            if not self.optimize(auxiliary, allow_artificial=True):
                raise ArithmeticError("unbounded phase-one objective")
            if self.rows[auxiliary][-1] < ZERO:
                return LPResult("infeasible", None, self.multipliers(auxiliary))

            if self.artificial in self.basic:
                leaving = self.basic.index(self.artificial)
                entering = min(
                    (j for j, value in enumerate(self.rows[leaving][:-1]) if value),
                    key=self.nonbasic.__getitem__,
                    default=None,
                )
                if entering is not None:
                    self.pivot(leaving, entering)
                # Otherwise the basic artificial row is identically zero.
        if not self.optimize(self.row_count, allow_artificial=False):
            return LPResult("unbounded", self.point(), None)
        return LPResult("optimal", self.point(), self.multipliers(self.row_count))


def minimize(
    rows: Sequence[Sequence[Fraction | int]],
    objective: Sequence[Fraction | int],
) -> LPResult:
    """Minimize c·x over unrestricted x with rows representing Ax <= b.

    For an optimum, the returned multipliers y are nonnegative and satisfy
    A^T y = -c and c·x = -b·y. For infeasibility they satisfy A^T y = 0
    and b·y < 0. An unbounded result returns the current feasible point.
    """
    dimension = len(objective)
    if any(len(row) != dimension + 1 for row in rows):
        raise ValueError("each constraint must have one coefficient per variable and a bound")
    if any(type(value) not in (int, Fraction) for value in objective) or any(
        type(value) not in (int, Fraction) for row in rows for value in row
    ):
        raise ValueError("LP coefficients must be integers or Fraction values")
    return _Tableau([list(map(Fraction, row)) for row in rows],
                    list(map(Fraction, objective))).solve()

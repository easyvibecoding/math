"""Exact input format and branch specification for width-two reachability."""

import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from math import factorial, lcm

Row = tuple[Fraction, ...]
Layers = tuple[tuple[Row, Row], ...]
FORMAT = "width-two-polyhedral-v1"
ZERO = Fraction(0)


@dataclass(frozen=True)
class Problem:
    dimension: int
    inputs: tuple[Row, ...]
    hidden: Layers
    target: tuple[Row, ...]


@dataclass(frozen=True)
class Branch:
    key: str
    rows: tuple[Row, ...]
    axes: tuple[tuple[int, Row], ...] | None
    suffix: Layers
    target: tuple[Row, ...]


def enable_large_cli_rationals():
    # Exact compositions can need more decimal digits than any input entry.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)


def load_json(path):
    def unique_object(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("duplicate JSON object key")
            result[key] = value
        return result

    return json.loads(path.read_text(), object_pairs_hook=unique_object)


def rational_row(values, size):
    if type(values) is not list or len(values) != size:
        raise ValueError(f"expected an array of {size} rational entries")
    if any(type(value) not in (int, str) for value in values):
        raise ValueError("entries must be integers or rational strings")
    try:
        return tuple(Fraction(value) for value in values)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError("invalid rational entry") from error


def parse_problem(data):
    if type(data) is not dict or set(data) != {"dimension", "input", "hidden", "target"}:
        raise ValueError("expected exactly dimension, input, hidden, and target")
    dimension = data["dimension"]
    if type(dimension) is not int or dimension < 0:
        raise ValueError("dimension must be a nonnegative integer")
    for name in ("input", "hidden", "target"):
        if type(data[name]) is not list:
            raise ValueError(f"{name} must be an array")
    inputs = tuple(rational_row(row, dimension + 1) for row in data["input"])
    width = dimension
    hidden = []
    for layer in data["hidden"]:
        if type(layer) is not list or len(layer) not in (1, 2):
            raise ValueError("each hidden layer must have one or two rows")
        rows = tuple(rational_row(row, width + 1) for row in layer)
        if hidden and width == 1:
            rows = tuple((row[0], ZERO, row[-1]) for row in rows)
        width = len(rows)
        if width == 1:
            rows += ((ZERO,) * len(rows[0]),)
        hidden.append(rows)
    target = tuple(rational_row(row, width + 1) for row in data["target"])
    if hidden and width == 1:
        target = tuple((row[0], ZERO, row[1]) for row in target)
    return Problem(dimension, inputs, tuple(hidden), target)


def dot(coefficients, point):
    return sum((a * x for a, x in zip(coefficients, point, strict=True)), ZERO)


def evaluate(problem, point):
    for layer in problem.hidden:
        point = tuple(max(ZERO, dot(row[:-1], point) + row[-1]) for row in layer)
    return point


def bounded_inputs(problem):
    """Add a safe input box if the rows do not already supply an axis bound."""
    lower, upper = set(), set()
    for row in problem.inputs:
        support = [j for j, coefficient in enumerate(row[:-1]) if coefficient]
        if len(support) == 1:
            j = support[0]
            (lower if row[j] < 0 else upper).add(j)
    if len(lower) == len(upper) == problem.dimension:
        return problem.inputs

    # Each mask feasibility system can use original input and hidden states
    # as variables. After splitting free variables and adding slacks, these
    # magnitudes bound every entry in that standard-form integer system.
    height = 1
    for row in (*problem.inputs, *(r for layer in problem.hidden for r in layer), *problem.target):
        denominator = lcm(*(value.denominator for value in row))
        height = max(height, denominator, *(abs(int(denominator * value)) for value in row))
    row_bound = len(problem.inputs) + len(problem.target) + 6 * len(problem.hidden)
    bound = Fraction(factorial(row_bound) * height ** row_bound)
    box = tuple(tuple(Fraction(sign if j == i else 0) for j in range(problem.dimension)) + (bound,)
                for i in range(problem.dimension) for sign in (1, -1))
    return problem.inputs + box


def compose_row(row, prefix):
    """Substitute the two preceding affine forms into one affine row."""
    p, q = prefix
    a, b, offset = row
    terms = tuple(a * left + b * right for left, right in zip(p, q, strict=True))
    return terms[:-1] + (terms[-1] + offset,)


def _sign_rows(affine, mode):
    return tuple(tuple(-x for x in row[:-1]) + (row[-1],)
                 if active else row[:-1] + (-row[-1],)
                 for row, active in zip(affine, mode, strict=True))


def branches(problem):
    """Enumerate the closed convex cells of the first non-all-active mask."""
    rows = bounded_inputs(problem)
    prefix = None
    for i, layer in enumerate(problem.hidden):
        affine = layer if prefix is None else tuple(compose_row(row, prefix) for row in layer)
        for mode in ((False, False), (False, True), (True, False)):
            bits = "".join("1" if active else "0" for active in mode)
            axes = tuple((j, affine[j]) for j, active in enumerate(mode) if active)
            yield Branch(f"{i + 1}:{bits}", rows + _sign_rows(affine, mode),
                         axes, problem.hidden[i + 1:], problem.target)
        rows += _sign_rows(affine, (True, True))
        prefix = affine
    if prefix is None:
        rows += problem.target
    else:
        for target in problem.target:
            applied = compose_row(target[:-1] + (ZERO,), prefix)
            rows += (applied[:-1] + (target[-1] - applied[-1],),)
    yield Branch("all-active", rows, None, (), ())

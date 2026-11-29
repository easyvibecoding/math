"""Recover an ordered scalar edit response using bounded-support exact queries."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import ceil, comb


class RecoveryFailure(ValueError):
    """A sampled context failed one of the recovery checks."""


@dataclass
class Recovery:
    center: tuple
    value: Fraction
    order: tuple
    sources: dict
    readouts: dict
    transfers: dict
    queries: int
    support_cap: int
    largest_support: int
    failure_bound: Fraction

    def evaluate(self, amounts):
        if len(amounts) != len(self.center):
            raise ValueError("The response expects one magnitude per edit")
        emitted = {}
        for i in self.order:
            incoming = self.sources[i] + sum(self.transfers[i, j] * signal for j, signal in emitted.items())
            emitted[i] = (amounts[i] - self.center[i]) * incoming
        return self.value + sum(self.readouts[i] * signal for i, signal in emitted.items())


class Measurements:
    def __init__(self, oracle):
        self.oracle = oracle
        self.values = {}
        self.largest_support = 0
        self.support_cap = None

    def __call__(self, point):
        key = tuple(point)
        if key not in self.values:
            support = sum(bool(value) for value in key)
            if self.support_cap is not None and support > self.support_cap:
                raise RecoveryFailure("The query would exceed the support cap")
            self.largest_support = max(self.largest_support, support)
            self.values[key] = Fraction(self.oracle(key))
        return self.values[key]


STEP = Fraction(1, 2)


def centered_at(center, context):
    point = list(center)
    for i in context:
        point[i] = Fraction(1)
    return point


def single_difference(measure, point, i, step=STEP):
    base = measure(point)
    changed = list(point)
    changed[i] += step
    return (measure(changed) - base) / step


def pair_difference(measure, point, i, j, step_i, step_j):
    moved = list(point)
    moved[j] += step_j
    return (single_difference(measure, moved, i, step_i) - single_difference(measure, point, i, step_i)) / step_j


def witness(measure, center, context, i, step):
    left = tuple(j for j in context if j < i)
    right = tuple(j for j in context if j > i)
    if len(left) <= 1 and len(right) <= 1:
        score = single_difference(measure, centered_at(center, context), i, step)
        if score:
            return left, right, score
    else:
        # If both anchors are on one side, a nonzero two-anchor context
        # implies a nonzero empty or singleton context on that side.
        for candidate in [(), *((j,) for j in context)]:
            score = single_difference(measure, centered_at(center, candidate), i, step)
            if score:
                return (candidate, (), score) if left else ((), candidate, score)
    raise RecoveryFailure("A discovered edit had no usable context")


def recover(oracle, size, rng, *, error_probability=Fraction(1, 1_000_000), grid_size=None,
            binary_nonnegative=False):
    """Use known edit order and an exact scalar oracle on the unit box.

    The oracle sees only queries with at most h+2 nonzero coordinates.
    Recovery can fail with the stated probability, or return a candidate
    missing an edit if a nonzero test happened to vanish.

    Under the promise of nonnegative nonconstant response coefficients,
    binary_nonnegative uses deterministic on/off queries. It does not use rng.
    """
    if size < 0 or not 0 < error_probability <= 1:
        raise ValueError("Use a nonnegative size and a failure probability in (0, 1]")
    measure = Measurements(oracle)
    zero = (Fraction(0),) * size
    origin = measure(zero)
    first = {}
    for i in range(size):
        point = list(zero)
        point[i] = Fraction(1)
        first[i] = measure(point) - origin
    visible = tuple(i for i in range(size) if first[i])
    silent = tuple(i for i in range(size) if not first[i])
    h = len(silent)
    measure.support_cap = min(size, h + 2)
    depth = max(0, h - 1).bit_length()
    contexts = 1 + len(visible) + comb(len(visible), 2)
    test_cap = contexts + 2 * h * depth
    failure_numerator = 0 if binary_nonnegative else h * (len(visible) + contexts * h + test_cap)
    if grid_size is None:
        grid_size = max(1, ceil(Fraction(failure_numerator) / error_probability))
    if grid_size < 1:
        raise ValueError("The random grid must have positive size")

    def draw():
        return Fraction(rng.randrange(1, grid_size + 1), 4 * grid_size)

    center = list(zero)
    steps = [STEP if silent and not binary_nonnegative else Fraction(1)] * size
    for i in silent:
        if binary_nonnegative:
            center[i], steps[i] = Fraction(1), Fraction(-1)
        else:
            center[i] = draw()
    center_value = measure(center)

    found = {}
    for i in visible:
        shifted_score = single_difference(measure, center, i, steps[i]) if silent else first[i]
        if not shifted_score:
            raise RecoveryFailure("A visible edit vanished at the sampled center")
        found[i] = (), (), shifted_score

    pending = set(silent)
    tests = 0

    def locate(indices, point, baseline):
        nonlocal tests
        if not indices:
            return
        tests += 1
        if tests > test_cap:
            raise RecoveryFailure("The group test budget was exceeded")
        trial = list(point)
        for i in indices:
            trial[i] += -1 if binary_nonnegative else draw()
        if measure(trial) == baseline:
            return
        if len(indices) == 1:
            yield indices[0]
        else:
            middle = len(indices) // 2
            yield from locate(indices[:middle], point, baseline)
            yield from locate(indices[middle:], point, baseline)

    for degree in range(3):
        for context in combinations(visible, degree):
            if not pending:
                break
            point = centered_at(center, context)
            baseline = measure(point)
            for i in locate(tuple(sorted(pending)), point, baseline):
                found[i] = witness(measure, center, context, i, steps[i])
                pending.remove(i)

    sources, readouts, transfers = {}, {}, {}
    order = tuple(sorted(found))
    for i in order:
        left, right, pivot = found[i]
        sources[i] = single_difference(measure, centered_at(center, right), i, steps[i]) / pivot
        readouts[i] = single_difference(measure, centered_at(center, left), i, steps[i])
    for j, i in combinations(order, 2):
        left = found[j][0]
        right, pivot = found[i][1:]
        point = centered_at(center, left + right)
        transfers[i, j] = pair_difference(measure, point, j, i, steps[j], steps[i]) / pivot
    return Recovery(
        tuple(center), center_value, order, sources, readouts, transfers, len(measure.values),
        measure.support_cap, measure.largest_support, min(Fraction(1), Fraction(failure_numerator, grid_size)),
    )

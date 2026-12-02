"""Outward rational envelopes for fixed-value attention with quadratic logits."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

# Use the same Taylor-tail rule as the previous activation benchmarks.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verify import exp_envelope


EXP_BITS = 40
EXP_ORDER = 12
SCALE = 1 << EXP_BITS


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def scaled(self, coefficient):
        a, b = coefficient * self.lo, coefficient * self.hi
        return Interval(min(a, b), max(a, b))

    def times(self, other):
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        return Interval(min(products), max(products))

    def square(self):
        a, b = self.lo**2, self.hi**2
        lower = Q(0) if self.lo <= 0 <= self.hi else min(a, b)
        return Interval(lower, max(a, b))

    def abs_max(self):
        return max(abs(self.lo), abs(self.hi))

    def intersection(self, other):
        lower, upper = max(self.lo, other.lo), min(self.hi, other.hi)
        if lower > upper:
            raise ArithmeticError("two certified intervals are disjoint")
        return Interval(lower, upper)

    def json(self):
        return [str(self.lo), str(self.hi)]


def point(value):
    return Interval(Q(value), Q(value))


def sum_intervals(items):
    return sum(items, point(0))


@lru_cache(maxsize=8192)
def exp_point(value):
    """Enclose exp on rationals by Taylor, range reduction and integer rounding."""
    if value < 0:
        positive = exp_point(-value)
        return Interval(1 / positive.hi, 1 / positive.lo)
    squarings = 0
    reduced = Q(value)
    while reduced > Q(1, 2):
        reduced /= 2
        squarings += 1
    lower, upper = exp_envelope(reduced, EXP_ORDER)
    lo = (lower * SCALE).__floor__()
    hi = (upper * SCALE).__ceil__()
    for _ in range(squarings):
        lo = lo * lo // SCALE
        hi = (hi * hi + SCALE - 1) // SCALE
    return Interval(Q(lo, SCALE), Q(hi, SCALE))


def exp_interval(interval):
    return Interval(exp_point(interval.lo).lo, exp_point(interval.hi).hi)


@dataclass(frozen=True)
class Quadratic:
    bias: Q
    linear: tuple
    terms: tuple  # (i, j, coefficient), i <= j, counted once.

    def evaluate(self, inputs):
        return (self.bias + sum(a * x for a, x in zip(self.linear, inputs))
                + sum(a * inputs[i] * inputs[j] for i, j, a in self.terms))

    def enclose(self, box):
        linear_part = sum_intervals(interval.scaled(a)
                                    for interval, a in zip(box, self.linear))
        return point(self.bias) + linear_part + quadratic_interval(self.terms, box)

    def gradient(self, center):
        result = list(self.linear)
        for i, j, weight in self.terms:
            result[i] += weight * center[j]
            result[j] += weight * center[i]
        return result


def quadratic_interval(terms, box):
    return sum_intervals((box[i].square() if i == j else box[i].times(box[j])).scaled(a)
                         for i, j, a in terms)


def qk_logit(query, key):
    """Each query or key row is an affine function, with its bias first."""
    assert query and len(query) == len(key)
    width = len(query[0])
    assert all(len(row) == width for row in (*query, *key))
    pairs = tuple(zip(query, key))
    return Quadratic(
        sum((q[0] * k[0] for q, k in pairs), Q(0)),
        tuple(sum((q[i] * k[0] + q[0] * k[i] for q, k in pairs), Q(0))
              for i in range(1, width)),
        tuple((i - 1, j - 1,
               sum((q[i] * k[j] if i == j else q[i] * k[j] + q[j] * k[i]
                    for q, k in pairs), Q(0)))
              for i in range(1, width) for j in range(i, width)),
    )


@dataclass(frozen=True)
class Attention:
    logits: tuple
    values: tuple

    def point_residual(self, theta, position):
        return sum_intervals(exp_point(logit.evaluate(position)).scaled(value - theta)
                             for logit, value in zip(self.logits, self.values))

    def bounds(self, theta, box, method):
        logit_boxes = tuple(logit.enclose(box) for logit in self.logits)
        mass = tuple(exp_interval(bounds) for bounds in logit_boxes)
        weights = tuple(value - theta for value in self.values)
        independent = sum_intervals(e.scaled(c) for e, c in zip(mass, weights))
        if method == "interval":
            return independent, sum_intervals(mass)
        if method != "taylor":
            raise ValueError(f"unknown method: {method}")
        shared = self.taylor_residual(box, logit_boxes, weights)
        return shared.intersection(independent), sum_intervals(mass)

    def taylor_residual(self, box, logit_boxes, weights):
        center = tuple((x.lo + x.hi) / 2 for x in box)
        radii = tuple((x.hi - x.lo) / 2 for x in box)
        zero_box = tuple(Interval(-r, r) for r in radii)
        constant = point(0)
        linear = [point(0) for _ in box]
        quadratic = {}
        remainder = point(0)
        for logit, bounds, weight in zip(self.logits, logit_boxes, weights):
            if weight == 0:
                continue
            at_center = logit.evaluate(center)
            coefficient = exp_point(at_center).scaled(weight)
            constant += coefficient
            gradient = logit.gradient(center)
            for j, partial in enumerate(gradient):
                linear[j] += coefficient.scaled(partial)
            for i, j, value in logit.terms:
                quadratic[i, j] = quadratic.get((i, j), point(0)) + coefficient.scaled(value)

            # Bound each convex exponential remainder along the whole segment.
            centered = (sum_intervals(u.scaled(a) for u, a in zip(zero_box, gradient))
                        + quadratic_interval(logit.terms, zero_box))
            difference = centered.intersection(Interval(bounds.lo - at_center,
                                                       bounds.hi - at_center))
            cap = exp_point(max(at_center, bounds.hi)).hi * difference.abs_max()**2 / 2
            remainder += Interval(Q(0), cap).scaled(weight)
        variation = sum(r * coeff.abs_max() for r, coeff in zip(radii, linear))
        quadratic_part = sum_intervals(
            coefficient.times(zero_box[i].square() if i == j
                              else zero_box[i].times(zero_box[j]))
            for (i, j), coefficient in quadratic.items()
        )
        return constant + Interval(-variation, variation) + quadratic_part + remainder

    def output_bounds(self, theta, residual, mass):
        assert mass.lo > 0
        reciprocals = Interval(1 / mass.hi, 1 / mass.lo)
        return (point(theta) + residual.times(reciprocals)).intersection(
            Interval(min(self.values), max(self.values)))


def bisect(box):
    """Longest side first, breaking ties by the input coordinate."""
    axis = max(range(len(box)), key=lambda j: box[j].hi - box[j].lo)
    current = box[axis]
    mid = (current.lo + current.hi) / 2
    return (box[:axis] + (Interval(current.lo, mid),) + box[axis + 1:],
            box[:axis] + (Interval(mid, current.hi),) + box[axis + 1:])


def search(model, theta, domain, method, budget):
    assert budget > 0
    pending = deque([("", domain)])
    leaves = []
    root_metrics = None
    visits = 0
    while pending and visits < budget:
        path, box = pending.popleft()
        residual, total = model.bounds(theta, box, method)
        visits += 1
        if not path:
            root_metrics = {"residual": residual.json(),
                            "output": model.output_bounds(theta, residual, total).json()}
        if residual.lo >= 0:
            leaves.append(path)
            continue
        center = tuple((x.lo + x.hi) / 2 for x in box)
        witness = model.point_residual(theta, center)
        if witness.hi < 0:
            return {"verdict": "refuted", "method": method, "visits": visits,
                    "point": [str(x) for x in center], "point_residual": witness.json(),
                    "root": root_metrics}
        left, right = bisect(box)
        pending.append((path + "0", left))
        pending.append((path + "1", right))
    return {"verdict": "unknown" if pending else "proved", "method": method,
            "visits": visits, "leaves": leaves, "frontier": [path for path, _ in pending],
            "root": root_metrics}


def verify_search(model, theta, domain, certificate):
    if certificate["verdict"] == "refuted":
        position = tuple(map(Q, certificate["point"]))
        return (len(position) == len(domain)
                and all(box.lo <= p <= box.hi for box, p in zip(domain, position))
                and model.point_residual(theta, position).hi < 0)
    if certificate["verdict"] != "proved":
        return False
    leaves = set(certificate["leaves"])
    prefixes = {leaf[:length] for leaf in leaves for length in range(len(leaf))}
    if len(leaves) != len(certificate["leaves"]) or leaves & prefixes:
        return False
    reached = set()
    pending = [("", domain)]
    while pending:
        path, box = pending.pop()
        if path in leaves:
            reached.add(path)
            if model.bounds(theta, box, certificate["method"])[0].lo < 0:
                return False
        elif path in prefixes:
            left, right = bisect(box)
            pending.extend(((path + "0", left), (path + "1", right)))
        else:
            return False
    return reached == leaves and not certificate["frontier"]

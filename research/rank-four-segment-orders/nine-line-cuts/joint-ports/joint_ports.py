"""Exact strict-order composition of two correlated chord-port relations."""

import sys
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import inf
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from chord_windows import Window, between, branch_systems, eliminate_last, middle_at, parameters
from two_wings import meet, transported


def sign(x):
    return (x > 0) - (x < 0)


def as_linear(t, x):
    return t[0]+t[1]*x


def crossed(left, right):
    a, b = left
    c, d = right
    return a*c, a*d+b*c, b*d


def nonempty(w):
    return w.lower is None or w.upper is None or w.lower < w.upper


@dataclass(frozen=True)
class Curve:
    numerator: tuple
    denominator: tuple = (F(1), F(0))

    def at(self, x):
        return F(as_linear(self.numerator, x))/as_linear(self.denominator, x)

    def direction(self):
        a, b = self.numerator
        c, d = self.denominator
        return sign(b*c-a*d)

    def limit(self, end, side):
        """Limit at an endpoint approached from the indicated side."""
        a, b = self.numerator
        c, d = self.denominator
        if end is None:
            if d:
                return F(b)/d
            return -side*sign(b)*sign(c)*inf if b else F(a)/c
        denominator = as_linear(self.denominator, end)
        numerator = as_linear(self.numerator, end)
        if denominator:
            return F(numerator)/denominator
        return F(b)/d if not numerator else side*sign(numerator*d)*inf

    def on_axes(self, x_offset, x_scale, y_offset, y_scale):
        def substitute(row):
            const, slope = row
            slope = F(slope)/x_scale
            return const-x_offset*slope, slope
        num = substitute(self.numerator)
        den = substitute(self.denominator)
        return Curve(tuple(y_offset*d+y_scale*n for n, d in zip(num, den)), den)


@dataclass(frozen=True)
class Strip:
    horizontal: Window
    lower: Curve | None
    upper: Curve | None

    def at(self, x):
        return Window(None if self.lower is None else self.lower.at(x),
                      None if self.upper is None else self.upper.at(x))

    def on_axes(self, x_offset=0, x_scale=1, y_offset=0, y_scale=1):
        if not (x_scale and y_scale):
            raise ValueError("axis maps must be invertible")
        lower, upper = (self.lower, self.upper) if y_scale > 0 else (self.upper, self.lower)
        curves = [None if p is None else p.on_axes(x_offset, x_scale, y_offset, y_scale)
                  for p in (lower, upper)]
        return Strip(transported(self.horizontal, x_offset, x_scale), *curves)


def switch_points(rows, interval):
    for (a, b), (c, d) in combinations(set(rows), 2):
        if b != d:
            x = F(c-a)/(b-d)
            if interval.contains(x):
                yield x


def c_from_m(edge):
    if edge is None:
        return Curve((F(1), F(0)))  # Unbounded m gives the endpoint c=1.
    if edge == (0, 0):
        return None                  # m approaching zero gives an infinite endpoint.
    offset, slope = edge
    return Curve((offset, slope-1), edge)


def strips(A, D, B, C, p_single=None, q_single=None, anchor_order=None):
    """Joint port strips, omitting finitely many vertical switch coordinates.

    The strips suffice for any finite set of open constraints. They retain the
    conditional c interval at each included b rather than a c marginal.
    """
    result = {}
    for _, rows, *_ in branch_systems(A, D, B, C, p_single, q_single, anchor_order):
        projection = eliminate_last([(k, v, u-v) for k, u, v in rows])
        if projection is None:
            continue
        base, lows, highs = projection
        cuts = sorted(set(switch_points(lows, base)) | set(switch_points(highs, base)))
        ends = [base.lower, *cuts, base.upper]
        for lo, hi in zip(ends, ends[1:]):
            x = between(lo, hi)
            edge_lo = max(lows, key=lambda t: as_linear(t, x), default=None)
            edge_hi = min(highs, key=lambda t: as_linear(t, x), default=None)
            if x < 0:
                edge_lo, edge_hi = edge_hi, edge_lo
            result[Strip(Window(lo, hi), c_from_m(edge_lo), c_from_m(edge_hi))] = None
    return tuple(result)


def at_ports(A, D, b, c, p_single=None, q_single=None, anchor_order=None):
    """Recover the anchors for specified b,c, including b/(1-c)=1.

    This tests the two marked lines before excluding incidental degeneracies
    with the fixed arrangement.
    """
    if b == 0 or c == 1:
        return None
    allowed = {None, "common", "remote", "mutual"}
    if p_single not in allowed or q_single not in allowed or anchor_order not in (None, -1, 1):
        raise ValueError("unknown contact order")
    bounds = [(w.lower, w.upper) for w in (A, D)]
    fixed_rows = []
    for i, (lo, hi) in enumerate(bounds):
        for end, side in ((lo, 1), (hi, -1)):
            if end is not None:
                fixed_rows.append((-side*end, side if i == 0 else 0, side if i == 1 else 0))
    for direction, determinant in product((-1, 1), repeat=2):
        if anchor_order is not None and direction != anchor_order:
            continue
        possibilities = []
        for scale, singled in ((1-c, p_single), (b, q_single)):
            positive = sign(scale)*direction*determinant > 0
            middles = ("mutual", "remote") if positive else ("common",)
            possibilities.append([j for j in middles if j != singled])
        for p, q in product(*possibilities):
            rows = [*fixed_rows, (0, direction, -direction),
                    (determinant*b*c, determinant*(1-c), -determinant*b)]
            for is_first, middle in ((True, p), (False, q)):
                factor = determinant if middle == "remote" else -determinant
                coefficient = factor*(b+c-1)
                rows.append((-factor*b*c, 0 if is_first else coefficient,
                             coefficient if is_first else 0))
            projection = eliminate_last(rows)
            if projection is None:
                continue
            x, lows, highs = projection
            a = between(x.lower, x.upper, avoid=(0, 1))
            d = between(max((as_linear(t, a) for t in lows), default=None),
                        min((as_linear(t, a) for t in highs), default=None), avoid=(0, 1))
            if tuple(map(middle_at, parameters(a, d, b, c))) != (p, q):
                raise ArithmeticError("the recovered fixed-port anchors do not verify")
            return a, d, b, c
    return None


def quadratic_at(p, x, side):
    a, b, c = p
    if x is not None:
        return a+x*(b+x*c)
    if c:
        return sign(c)*inf
    return -side*sign(b)*inf if b else a


def near_endpoint(w, side, accept):
    """Get an interior rational witness for a strict condition near an endpoint."""
    bound = w.lower if side > 0 else w.upper
    x = between(w.lower, w.upper)
    step = F(1)
    while not accept(x):
        x = x-side*step if bound is None else (x+bound)/2
        step *= 2
    return x


def positive_quadratic(p, w):
    if not nonempty(w):
        return None
    for endpoint, side in ((w.lower, 1), (w.upper, -1)):
        if quadratic_at(p, endpoint, side) > 0:
            return near_endpoint(w, side, lambda x: quadratic_at(p, x, side) > 0)
    if p[2] < 0:
        vertex = -F(p[1])/(2*p[2])
        if w.contains(vertex) and quadratic_at(p, vertex, 1) > 0:
            return vertex
    return None


def above(other, target, w):
    """Find x in w with other(x)>target(x). Both denominators stay nonzero."""
    if not nonempty(w):
        return None
    x = between(w.lower, w.upper)
    if target == inf:
        return None
    if other is None or target == -inf:  # No upper bound, or no lower bound.
        return x
    if not isinstance(target, Curve):
        target = Curve((target, 0))
    p = crossed(other.numerator, target.denominator)
    q = crossed(target.numerator, other.denominator)
    s = sign(as_linear(other.denominator, x)*as_linear(target.denominator, x))
    if s == 0:
        raise ArithmeticError("a pole occurs inside an open strip")
    return positive_quadratic(tuple(s*(a-b) for a, b in zip(p, q)), w)


def earlier(left, right):
    """Choose points of the two strips strictly ordered on both coordinates."""
    x_domain = meet(right.horizontal, Window(lower=left.horizontal.lower))
    if not nonempty(x_domain):
        return None
    low = left.lower
    if low is None or low.direction() >= 0:
        prefix = [(x_domain, -inf if low is None else low.limit(left.horizontal.lower, 1))]
    else:
        end = left.horizontal.upper
        prefix = [(meet(x_domain, Window(upper=end)), low)]
        if end is not None:
            prefix.append((meet(x_domain, Window(lower=end)), low.limit(end, -1)))
    for w, target in prefix:
        x2 = above(right.upper, target, w)
        if x2 is None:
            continue
        candidates = meet(left.horizontal, Window(upper=x2))
        second = right.at(x2)
        side = 1 if low is None or low.direction() >= 0 else -1
        x1 = near_endpoint(candidates, side, lambda x: second.upper is None
                           or low is None or low.at(x) < second.upper)
        first = left.at(x1)
        y2 = between(meet(second, Window(lower=first.lower)).lower, second.upper)
        y1 = between(first.lower, meet(first, Window(upper=y2)).upper)
        if not (x1 < x2 and y1 < y2 and first.contains(y1) and second.contains(y2)):
            raise ArithmeticError("ordered strip witness does not verify")
        return (x1, y1), (x2, y2)
    return None


def compose(first, second, x_order, y_order):
    """Signs +1 specify first<second. None leaves the corresponding order free."""
    if x_order not in (-1, 1, None) or y_order not in (-1, 1, None):
        raise ValueError("comparison must be -1, 1, or None")
    first, second = tuple(first), tuple(second)
    for sx, sy in product((-1, 1) if x_order is None else (x_order,),
                          (-1, 1) if y_order is None else (y_order,)):
        a = tuple(t.on_axes(x_scale=sx, y_scale=sy) for t in first)
        b = tuple(t.on_axes(x_scale=sx, y_scale=sy) for t in second)
        for left, right in product(a, b):
            found = earlier(left, right)
            if found is not None:
                return tuple((sx*x, sy*y) for x, y in found)
    return None

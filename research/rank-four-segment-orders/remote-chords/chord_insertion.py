"""Exact insertion into the half-line windows of the original X blocks."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "nine-line-cuts"))
from chord_windows import Window, between, middle_at, parameters, strict_point


SINGLETONS = (None, "common", "remote", "mutual")


def sign(a):
    return (a > 0) - (a < 0)


@dataclass(frozen=True)
class Anchors:
    """A shared half-line, or lower/upper blocks with a strict overlap gap."""

    lower: F | None = None
    upper: F | None = None
    order: int | None = None  # sign of a-d if the X contacts are in different blocks

    def windows(self):
        if self.order is None:
            if self.lower is not None and self.upper is not None:
                raise ValueError("a shared window must be a half-line or the whole line")
            both = Window(self.lower, self.upper)
            return both, both
        if self.order not in (-1, 1):
            raise ValueError("the X block order must be -1 or +1")
        if self.lower is not None and self.upper is not None and self.lower >= self.upper:
            raise ValueError("the surviving X blocks lack a strict separation gap")
        low, high = Window(upper=self.upper), Window(lower=self.lower)
        return (low, high) if self.order < 0 else (high, low)


def window_rows(window, reciprocal_sign, axis):
    """Convert conditions on 1/x to affine conditions on the chosen sign of x."""
    unit = (1, 0) if axis == 0 else (0, 1)
    if window.lower is not None:
        yield reciprocal_sign, *(-reciprocal_sign*window.lower*i for i in unit)
    if window.upper is not None:
        yield -reciprocal_sign, *(reciprocal_sign*window.upper*i for i in unit)


def height_in_gap(b, e, cell):
    levels = (None, *sorted((F(0), b, e)), None)
    return between(levels[cell], levels[cell+1])


def chord_bounds(anchors, p, q):
    """The chord bound depends only on the chamber for b, e, and y."""
    opposite_slopes = (1-p)*(1-q) < 0
    if anchors.order is None:
        return Window(anchors.lower, anchors.upper) if opposite_slopes else Window()
    if opposite_slopes:
        return Window()
    side = anchors.order * sign((p-q)/(1-p))
    return Window(lower=anchors.lower) if side < 0 else Window(upper=anchors.upper)


def reciprocal_systems(anchors, B, E, p_choice, q_choice):
    """At most six height orders times four cells, in reciprocal coordinates."""
    for ordering in permutations(("zero", "b", "e")):
        representative = {v: F(i-ordering.index("zero")) for i, v in enumerate(ordering)}
        b, e = representative["b"], representative["e"]
        bs, es = sign(b), sign(e)
        ds = sign(b-e)*bs*es
        base = [(0, bs, 0), (0, 0, es), (0, -ds, ds),
                *window_rows(B, bs, 0), *window_rows(E, es, 1)]
        for cell in range(4):
            y = height_in_gap(b, e, cell)
            p, q = y/b, y/e
            if p_choice == middle_at(p) or q_choice == middle_at(q):
                continue
            bounds = chord_bounds(anchors, p, q)
            rows = list(base)
            for bound, polarity in ((bounds.lower, 1), (bounds.upper, -1)):
                if bound is not None:
                    s = ds*polarity
                    rows.append((-s, s*bound, s*(1-bound)))
            yield rows, cell, bounds


def position_in_windows(anchors, r, p, q):
    slopes = F(1)/(1-p), F(1)/(1-q)
    lows, highs = [], []
    for window, slope in zip(anchors.windows(), slopes, strict=True):
        low, high = (lows, highs) if slope > 0 else (highs, lows)
        if window.lower is not None:
            low.append((window.lower-r)/slope)
        if window.upper is not None:
            high.append((window.upper-r)/slope)
    if anchors.order is not None:
        (lows if anchors.order*(slopes[0]-slopes[1]) > 0 else highs).append(F(0))
    avoid = (F(0), *(-r/s for s in slopes), *((1-r)/s for s in slopes))
    w = between(max(lows, default=None), min(highs, default=None), avoid=avoid)
    if w is None:
        raise ValueError("the chord criterion did not reconstruct the anchor coordinates")
    return tuple(r+s*w for s in slopes)


def solve_chords(anchors, B, E, p_choice=None, q_choice=None):
    """Return rational a,d,b,c, or None. E is the height window 1-c on Z."""
    a_win, d_win = anchors.windows()
    if p_choice not in SINGLETONS or q_choice not in SINGLETONS:
        raise ValueError("unknown singleton")
    for rows, cell, bounds in reciprocal_systems(anchors, B, E, p_choice, q_choice):
        solution = strict_point(rows)
        if solution is None:
            continue
        beta, gamma = solution
        b, e = 1/beta, 1/gamma
        c = 1-e
        r = (gamma-1)/(gamma-beta)
        y = height_in_gap(b, e, cell)
        a, d = position_in_windows(anchors, r, y/b, y/e)
        p, q = parameters(a, d, b, c)
        if not (bounds.contains(r) and p == y/b and q == y/e and a_win.contains(a)
                and d_win.contains(d) and B.contains(b) and E.contains(e)
                and (anchors.order is None or sign(a-d) == anchors.order)
                and middle_at(p) != p_choice and middle_at(q) != q_choice):
            raise ValueError("invalid rational reconstruction")
        return a, d, b, c
    return None


def transversal(rays):
    """Return the normal and offset of a line meeting three open rays transversely."""
    for signs in product((-1, 1), repeat=len(rays)):
        lower = [p for (p, _), s in zip(rays, signs, strict=True) if s > 0]
        upper = [p for (p, _), s in zip(rays, signs, strict=True) if s < 0]
        rows = [(0, s*u, s*v) for (_, (u, v)), s in zip(rays, signs, strict=True)]
        rows.extend((0, q[0]-p[0], q[1]-p[1]) for p in lower for q in upper)
        normal = strict_point(rows)
        if normal is None:
            continue
        def dot(p):
            return normal[0]*p[0] + normal[1]*p[1]
        offset = between(max(map(dot, lower), default=None), min(map(dot, upper), default=None))
        if offset is None or not all((offset-dot(p))/dot(d) > 0 for p, d in rays):
            raise ValueError("invalid ray transversal")
        return normal, offset
    return None

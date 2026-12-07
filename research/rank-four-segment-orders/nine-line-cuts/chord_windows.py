"""Decide two-support insertion into four open rational contact intervals."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product


@dataclass(frozen=True)
class Window:
    lower: F | None = None
    upper: F | None = None

    def contains(self, value):
        return (self.lower is None or self.lower < value) and (
            self.upper is None or value < self.upper)


def between(lower, upper, avoid=()):
    if lower is None:
        value = F(0) if upper is None else upper - 1
    elif upper is None:
        value = lower + 1
    elif lower < upper:
        value = F(lower + upper) / 2
    else:
        return None
    while value in avoid:
        value = value + 1 if upper is None else F(value+upper)/2
    return F(value)


def eliminate_last(rows):
    """Project c + u*m + v*n > 0 onto m and retain the bounds for n."""
    lows, highs = [], []
    one_variable = []
    for c, u, v in rows:
        if not v:
            one_variable.append((c, u))
        else:
            bounds = lows if v > 0 else highs
            bounds.append((-F(c)/v, -F(u)/v))
    one_variable.extend((hi_c-lo_c, hi_u-lo_u)
                        for lo_c, lo_u in lows for hi_c, hi_u in highs)
    lo, hi = [], []
    for c, u in one_variable:
        if u:
            (lo if u > 0 else hi).append(-F(c)/u)
        elif c <= 0:
            return None
    window = Window(max(lo, default=None), min(hi, default=None))
    if window.lower is not None and window.upper is not None and window.lower >= window.upper:
        return None
    return window, lows, highs


def strict_point(rows):
    projection = eliminate_last(rows)
    if projection is None:
        return None
    window, lows, highs = projection
    m = between(window.lower, window.upper)
    if m is None:
        raise ArithmeticError("empty projected first interval")
    n = between(max((c+u*m for c, u in lows), default=None),
                min((c+u*m for c, u in highs), default=None))
    if n is None:
        raise ArithmeticError("inconsistent elimination")
    return m, n


@dataclass(frozen=True)
class Endpoint:
    # A constant k, the fixed point r, or the preimage of the constant k.
    kind: str
    k: F = F(0)

    def at(self, m, n):
        if self.kind == "root":
            return n / (1-m)
        if self.kind == "inverse":
            return (self.k-n) / m
        return self.k


ROOT = Endpoint("root")


def const(k):
    return Endpoint("constant", F(k))


def preimage(endpoint):
    return ROOT if endpoint == ROOT else Endpoint("inverse", endpoint.k)


def evaluate(endpoint, apply_g):
    if endpoint == ROOT:
        return None
    if apply_g and endpoint.kind == "constant":
        return (0, endpoint.k, 1)
    return (endpoint.k, 0, 0)


def ordered(lhs, rhs, slope, one_minus_slope):
    """Express lhs < rhs as one strict affine inequality in m,n."""
    if lhs == rhs:
        return (0, 0, 0)
    apply_g = lhs.kind == "inverse" or rhs.kind == "inverse"
    if apply_g and slope < 0:
        lhs, rhs = rhs, lhs
    left, right = evaluate(lhs, apply_g), evaluate(rhs, apply_g)
    if left is None:
        k, _, _ = right
        return (one_minus_slope*k, -one_minus_slope*k, -one_minus_slope)
    if right is None:
        k, _, _ = left
        return (-one_minus_slope*k, one_minus_slope*k, one_minus_slope)
    return tuple(r-l for l, r in zip(left, right))


def bounds(window, above_root):
    lows = [] if window.lower is None else [const(window.lower)]
    highs = [] if window.upper is None else [const(window.upper)]
    (lows if above_root > 0 else highs).append(ROOT)
    return lows, highs


def anchor_projection(A, D, slope, one_minus_slope, order, side, a_root, d_root):
    """Project a,d constraints onto the g parameters, retaining reconstruction bounds."""
    a_lows, a_highs = bounds(A, a_root)
    d_lows, d_highs = bounds(D, d_root)
    if order != side and -one_minus_slope*d_root != order:
        return None
    if order > 0:
        d_highs.extend(a_highs)
    else:
        d_lows.extend(a_lows)
    if side > 0:
        targets = d_highs if slope > 0 else d_lows
        targets.extend(map(preimage, a_highs))
    else:
        targets = d_lows if slope > 0 else d_highs
        targets.extend(map(preimage, a_lows))
    rows = [ordered(lo, hi, slope, one_minus_slope)
            for lows, highs in ((a_lows, a_highs), (d_lows, d_highs))
            for lo in lows for hi in highs]
    return rows, (a_lows, a_highs), (d_lows, d_highs)


def middle(t_sign, above_one_sign):
    if t_sign < 0:
        return "common" if above_one_sign < 0 else None
    return "remote" if above_one_sign > 0 else "mutual"


def parameters(a, d, b, c):
    determinant = a*(1-c) + b*(c-d)
    return F((1-c)*(a-d))/determinant, F(b*(a-d))/determinant


def middle_at(t):
    if t in (0, 1):
        raise ValueError("coincident marks")
    return middle(1 if t > 0 else -1, 1 if t > 1 else -1)


def branch_systems(A, D, B, C, p_single, q_single, anchor_order):
    if {p_single, q_single} - {None, "common", "remote", "mutual"}:
        raise ValueError("unknown singleton")
    if anchor_order not in (None, -1, 1):
        raise ValueError("anchor_order must be -1, 1, or None")
    if any(w.lower is not None and w.upper is not None and w.lower >= w.upper
           for w in (A, D, B, C)):
        return

    signs = (-1, 1)
    orders = signs if anchor_order is None else (anchor_order,)
    for slope, one_minus_slope in ((-1, 1), (1, 1), (1, -1)):
        remote_rows = [(0, slope, 0), (one_minus_slope, -one_minus_slope, 0)]
        if B.lower is not None:
            remote_rows.append((-F(B.lower), 1, 1))
        if B.upper is not None:
            remote_rows.append((F(B.upper), -1, -1))
        if C.lower is not None:
            remote_rows.append((0, -slope*F(C.lower), -slope))
        if C.upper is not None:
            remote_rows.append((0, slope*F(C.upper), slope))
        for order, side, a_root, d_root in product(orders, signs, signs, signs):
            p_middle = middle(order*side, -one_minus_slope*d_root*side)
            q_middle = middle(slope*order*side, -one_minus_slope*a_root*side)
            if p_middle is None or q_middle is None or p_middle == p_single or q_middle == q_single:
                continue
            branch = anchor_projection(A, D, slope, one_minus_slope, order, side, a_root, d_root)
            if branch is None:
                continue
            rows, (a_lows, a_highs), (d_lows, d_highs) = branch
            for b_sign in signs:
                yield (slope, [*remote_rows, *rows, (0, b_sign, b_sign)],
                       (a_lows, a_highs), (d_lows, d_highs), order, side, p_middle, q_middle)


def solve(A, D, B, C, p_single=None, q_single=None, anchor_order=None):
    """Return rational (a,d,b,c), or None, with no corner-limit assumption.

    On P join (a,0) to (0,b), and on Q join (d,0) to (c,1-c).
    A singleton may be common, remote, mutual, or None (unrestricted).
    anchor_order, when specified, is the sign of a-d.
    """
    for _, rows, (a_lows, a_highs), (d_lows, d_highs), order, side, pm, qm in branch_systems(
            A, D, B, C, p_single, q_single, anchor_order):
        g = strict_point(rows)
        if g is None:
            continue
        m, n = g
        d = between(max((e.at(m, n) for e in d_lows), default=None),
                    min((e.at(m, n) for e in d_highs), default=None), avoid=(0, 1))
        if d is None:
            raise ArithmeticError("projected d interval is empty")
        lows = [e.at(m, n) for e in a_lows]
        highs = [e.at(m, n) for e in a_highs]
        (lows if order > 0 else highs).append(d)
        (lows if side > 0 else highs).append(m*d+n)
        a = between(max(lows, default=None), min(highs, default=None), avoid=(0, 1))
        if a is None:
            raise ArithmeticError("projected a interval is empty")
        b, c = m+n, -n/m
        p, q = parameters(a, d, b, c)
        if not (all(w.contains(x) for w, x in zip((A, D, B, C), (a, d, b, c)))
                and order*(a-d) > 0 and middle_at(p) == pm and middle_at(q) == qm):
            raise ArithmeticError("insertion reconstruction does not verify")
        return a, d, b, c
    return None


def remote_choices(A, D, B, C, p_single=None, q_single=None, anchor_order=None, port="b"):
    """Project onto b=m+n or c=-n/m on the open nonexceptional chambers."""
    if port not in ("b", "c"):
        raise ValueError("port must be b or c")
    result = set()
    for slope, rows, *_ in branch_systems(A, D, B, C, p_single, q_single, anchor_order):
        if port == "b":
            # Substitute (m,n) = (y,x-y).
            flat = [(constant, v, u-v) for constant, u, v in rows]
        else:
            # Substitute (m,n) = (1/y,-x/y), with slope*y>0.
            flat = [(slope*u, -slope*v, slope*constant) for constant, u, v in rows]
            flat.append((0, 0, slope))
        projection = eliminate_last(flat)
        if projection is not None:
            result.add(projection[0])
    return result


def interior_possible(A, D, B, C, p_single=None, q_single=None, anchor_order=None):
    """Closed form when all four windows are contained in (0,1)."""
    if not all(w.lower is not None and w.upper is not None and
               0 <= w.lower < w.upper <= 1 for w in (A, D, B, C)):
        raise ValueError("interior test requires nonempty subintervals of (0,1)")
    singles = {p_single, q_single}
    interleaves = A.upper > D.lower and anchor_order != -1 and "mutual" not in singles
    if interleaves:
        return True
    if A.lower >= D.upper or anchor_order == 1:
        return False
    # For a<d, Ddet<0 makes the remote the middle contact on each new support.
    negative = ("remote" not in singles and
                A.lower*(1-C.lower) < B.upper*(D.upper-C.lower))
    # For a<d, Ddet>0 makes the common neighbor the middle.
    positive = ("common" not in singles and (
        A.upper > D.lower or C.upper >= D.lower or
        A.upper*(1-C.upper) > B.lower*(D.lower-C.upper)))
    return bool(negative or positive)

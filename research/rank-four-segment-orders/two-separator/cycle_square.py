"""Exact controls for the cycle-square parity and deletion-minimality lemmas."""

import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from probe import at, det, intersection, param, sub
from segment_lift import lift_deletion


def pencil_lines(n):
    if n < 6 or n % 2:
        raise ValueError("the alternating layout requires an even cycle of length at least six")
    result = []
    for i in range(n):
        v = F(i + 1, 8 * (n + 1))
        x = F(1, 2)
        if i % 2:
            result.append(((1 + v * (x - 1) + v**2, x), (-v, F(-1))))
        else:
            result.append(((x, v * x + v**2), (F(1), v)))
    return result


def far_near_valid(lines, free=None, deleted=None):
    """Check genericity and the marked signs using rational intersections."""
    n = len(lines)
    for i, j in combinations(range(n), 2):
        if det(lines[i][1], lines[j][1]) == 0:
            return False
    crossings = {}
    for i, j in combinations(range(n), 2):
        p = intersection(lines[i], lines[j])
        crossings[i, j] = crossings[j, i] = p
    for i, line in enumerate(lines):
        if len({p for (j, _), p in crossings.items() if i == j}) != n - 1:
            return False
        if i == free:
            continue
        for delta in (-2, -1, 1, 2):
            j = (i + delta) % n
            if deleted == frozenset({i, j}):
                continue
            t = param(line, crossings[i, j])
            if not (t > 0 if abs(delta) == 1 else t < 0):
                return False
    return True


def parity_identity(lines):
    """Cross-check each scalar determinant recurrence independently."""
    n = len(lines)
    P = [intersection(lines[i], lines[(i + 1) % n]) for i in range(n)]
    Q = [intersection(lines[i], lines[(i + 2) % n]) for i in range(n)]
    e = [sub(P[i], P[i - 1]) for i in range(n)]
    far_sides = []
    for i in range(n):
        j, k = (i + 1) % n, (i + 2) % n
        a = param((P[i], e[i]), Q[i])
        b = param((P[j], e[k]), Q[i])
        assert at((0, 0), e[i], a) == at(e[j], e[k], b)
        assert det(e[j], e[k]) * b == -a * det(e[i], e[j])
        far_sides.append((a, b))
    return far_sides


def base_control(kind):
    path = Path(__file__).resolve().parents[1] / "five-lines.json"
    slopes, intercepts = json.loads(path.read_text())["5"]["pentagon_deletion_witnesses"][kind]
    free = 0 if kind == "one_split:0" else None
    deleted = None if free is not None else frozenset(map(int, kind.split(":")[1].split(",")))
    lines = [((F(0), F(b)), (F(1), F(m))) for m, b in zip(slopes, intercepts)]
    result = []
    for i, (q, d) in enumerate(lines):
        if i == free:
            result.append((q, d))
            continue
        old = [(param(lines[i], intersection(lines[i], lines[j])), abs(k) == 1)
               for k in (-2, -1, 1, 2) for j in [(i + k) % len(lines)]
               if deleted != frozenset({i, j})]
        for t in (1, -1):
            end = max(t * x for x, near in old if not near)
            start = min(t * x for x, near in old if near)
            if end < start:
                result.append((at(q, d, t * (end + start) / 2), tuple(t * x for x in d)))
                break
        else:
            raise AssertionError("old rational witness fails")
    assert far_near_valid(result, free, deleted)
    return result, free, deleted


def insert_pair(lines, free, deleted, B=3):
    """Replace B,C by B,C',B',C. Our examples keep indices 0,1,2 fixed."""
    C = B + 1
    assert C < len(lines) and B > 2
    forbidden = [{B, C}, {B - 1, C}, {B, (C + 1) % len(lines)}]
    assert free not in (B, C) and deleted not in map(frozenset, forbidden)
    def point_in_far_block(i):
        old = {intersection(lines[i], row) for j, row in enumerate(lines) if i != j}
        q, d = lines[i]
        k = 1
        while at(q, d, -k) in old:
            k += 1
        return at(q, d, -k), k

    p_B, k_B = point_in_far_block(B)
    p_C, k_C = point_in_far_block(C)
    def tilt(i, p, k, e):
        x, y = lines[i][1]
        d = x - e * y, y + e * x
        return at(p, d, k), d

    e = F(1, 16)
    # The proof gives an open interval of successful tilts. This bound is
    # only for the frozen replay cases, not used by the geometric theorem.
    for _ in range(200):
        added = [tilt(C, p_C, k_C, e), tilt(B, p_B, k_B, e)]
        witness = lines[:C] + added + lines[C:]
        if far_near_valid(witness, free, deleted):
            return witness
        e /= 2
    raise AssertionError("replay did not find a small enough exact tilt")


def cycle_controls():
    even = (6, 8, 10, 12, 20)
    for n in even:
        lines = pencil_lines(n)
        assert far_near_valid(lines)
        signs = parity_identity(lines)
        for i, (a, _) in enumerate(signs):
            b = signs[i - 2][1]
            assert (a > 0 and b > 1) or (a < -1 and b < 0)
    lengths = (5, 7, 9, 11, 13)
    controls, incidence = {}, {}
    for kind in ("one_split:0", "one_contact:0,1", "one_contact:0,2"):
        lines, free, deleted = base_control(kind)
        point_type = "private" if free is not None else kind
        checks = [lift_deletion(lines, deleted, free is not None)]
        for n in lengths[1:]:
            lines = insert_pair(lines, free, deleted)
            assert len(lines) == n
            parity_identity(lines)
            checks.append(lift_deletion(lines, deleted, free is not None))
        incidence[point_type] = checks
        controls[kind] = lengths
    return {"even_rational_layouts": even, "rational_deletion_layouts": controls,
            "incidence_after_one_vertex_deletion": incidence,
            "complete_odd_cycle_nonexistence": "analytic and Lean parity, not a search"}

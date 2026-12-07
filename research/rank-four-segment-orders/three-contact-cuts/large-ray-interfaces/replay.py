"""Check a six-contact obstruction and all six five-contact deletions."""

import json
import runpy
from fractions import Fraction as Q
from itertools import combinations, count
from pathlib import Path

HERE = Path(__file__).resolve().parent
G = runpy.run_path(str(HERE.parents[1] / "fixed-free-layouts" / "replay.py"))
U = ((1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1))
V = ((1, -3), (1, 3), (2, 3), (-3, -1), (-3, 1), (2, -3))
SOURCE_ANCHORS = ((0, 0), (1, 0), (0, 0))
WITNESSES = (
    ((-1, 0), (-1, 2, -2, 1)),
    ((-1, 0), (1, 1, -2, 1)),
    ((1, -2), (0, 1, -1, 0)),
    ((1, -2), (13, 23, -84, 57)),
    ((1, 2), (-13, 36, -84, 27)),
    ((1, 2), (0, 1, -1, 1)),
)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def scale(k, a):
    return tuple(k*x for x in a)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def applies(matrix, point):
    return dot(matrix[:2], point), dot(matrix[2:], point)


def line(point, ray):
    return G["through"](point, add(point, ray))


def line_contains(equation, point):
    return not dot(equation, (*point, 1))


def ray_solution(keep, c, matrix):
    if not det(matrix[:2], matrix[2:]):
        return None
    data = {}
    for label in keep:
        u, v = U[label], V[label]
        d = applies(matrix, u)
        D = det(d, v)
        if not D:
            return None
        t, s = Q(det(v, c), D), Q(det(d, c), D)
        if min(t, s) <= 0:
            return None
        assert add(c, scale(t, d)) == scale(s, v)
        data[label] = (t, s)
    return data


def choose_source():
    return {i: line(anchor, U[2*i]) for i, anchor in enumerate(SOURCE_ANCHORS)}


def sector(label, point):
    x, y = point
    return (x > 0 and y < -2*x, x > 0 and y > 2*x,
            x > 0 and x < y < 2*x, x < 0 and x < y < 0,
            x < 0 and 0 < y < -x, x > 0 and -2*x < y < -x)[label]


def valid_anchor(lines, prior, equation, two_marks):
    return (G["generic"](lines | {max(lines, default=-1)+1: equation})
            and all(not line_contains(equation, p) for pair in prior.values() for p in pair)
            and all(not line_contains(other, p) for other in lines.values() for p in two_marks))


def fixed_receivers():
    lines, thresholds = {}, {}
    for label, direction in enumerate(V):
        for j in count(1):
            anchor = add(scale(j*j, direction), (1, j))
            two_marks = (anchor, add(anchor, direction))
            equation = line(anchor, direction)
            if sector(label, anchor) and valid_anchor(lines, thresholds, equation, two_marks):
                lines[3+label], thresholds[label] = equation, two_marks
                break
        assert sector(label, direction)
    return attach_leaves(lines, thresholds), thresholds


def attach_leaves(lines, thresholds):
    placed = dict(lines)
    pins = {p for two_marks in thresholds.values() for p in two_marks}
    for label, two_marks in thresholds.items():
        for slot, p in enumerate(two_marks):
            for j in count(1):
                equation = line(p, (1, j))
                if any(line_contains(equation, q) for q in pins if q != p):
                    continue
                new = placed | {9+2*label+slot: equation}
                if G["generic"](new):
                    placed = new
                    break
    for label, two_marks in thresholds.items():
        assert all(G["meeting"](placed, 3+label, 9+2*label+slot) == p
                   for slot, p in enumerate(two_marks))
    return placed


def constraint_profile(source, keep):
    profile = {}
    for v in source:
        low, high = sorted((w for w in source if w != v),
                           key=lambda w: dot(G["meeting"](source, v, w), U[2*v]))
        neg, pos = 2*v+1, 2*v
        profile[v] = ((low, *([3+neg] if neg in keep else [])),
                      (high, *([3+pos] if pos in keep else [])))
    assert profile[0][0][0] == 2 and profile[0][1][0] == 1
    for label in range(6):
        r, lo, hi = 3+label, 9+2*label, 10+2*label
        profile[r] = ((lo,), (hi, *([label//2] if label in keep else [])))
        profile[lo] = ((r,),)
        profile[hi] = ((r,),)
    return profile


def seek_affine(old_source, targets, profile, keep, c, matrix):
    def nonparallel(trial):
        return all(det((applies(trial, u)[1], -applies(trial, u)[0]), v[:2])
                   for u in U[::2] for v in targets.values())
    for num in (0, *range(1, 16)):
        for den in (1024, 2048, 8192):
            eps = Q(num, den)
            a, b, d, e = matrix
            trial = (a-eps*d, b-eps*e, d+eps*a, e+eps*b)
            if not ray_solution(keep, c, trial) or not nonparallel(trial):
                continue
            for mag in (128, 256, 512, 1024, 2048, 4096, 8192):
                for k in range(8):
                    t = add(scale(mag, c), (Q(k, 1024), Q(k*k, 1024)))
                    moved = {i: line(add(t, applies(trial, p)), applies(trial, U[2*i]))
                             for i, p in enumerate(SOURCE_ANCHORS)}
                    joined = moved | targets
                    if G["generic"](joined) and G["orders_valid"](profile, joined):
                        assert all(joined[v] == e for v, e in targets.items())
                        return joined, {"linear": trial, "translate": t}
    raise AssertionError("Expected an exact positive deletion")


def free_solution(source):
    placed, pins = dict(source), {}
    for label, u in enumerate(U):
        for speed in count(11):
            q = add(SOURCE_ANCHORS[label//2], scale(speed, u))
            if all(not line_contains(e, q) for j, e in placed.items() if j != label//2):
                break
        for j in count(1):
            direction = (1, j)
            two_marks = (add(q, scale(-3, direction)), add(q, scale(-2, direction)))
            equation = line(q, direction)
            if valid_anchor(placed, pins, equation, two_marks):
                placed[3+label], pins[label] = equation, two_marks
                break
    joined = attach_leaves(placed, pins)
    profile = constraint_profile(source, set(range(6)))
    assert G["generic"](joined) and G["orders_valid"](profile, joined)
    return {"layout": joined, "profile": profile, "literal": G["literal"](profile, joined)}


def main():
    source = choose_source()
    fixed, thresholds = fixed_receivers()
    answers = []
    for delete, (c, matrix) in enumerate(WITNESSES):
        keep = set(range(6)) - {delete}
        ray = ray_solution(sorted(keep), c, matrix)
        assert ray and len(ray) == 5
        profile = constraint_profile(source, keep)
        layout, transform = seek_affine(source, fixed, profile, keep, c, matrix)
        for label in keep:
            x = G["meeting"](layout, label//2, 3+label)
            assert sector(label, x)
            assert dot(x, V[label]) > dot(thresholds[label][0], V[label])
        answers.append({"deleted_label": delete, "rays_translate": c, "rays_linear": matrix,
                        "ray_radii": ray, "transform": transform, "layout": layout,
                        "profile": profile, "literal": G["literal"](profile, layout)})
    assert det(*V[2:4]) == det(*V[4:6]) == 7
    print(json.dumps({"source_rays": U, "target_rays": V, "fixed_receivers": fixed,
                      "thresholds": thresholds, "deletions": answers,
                      "fully_movable": free_solution(source)}, indent=2, default=str, sort_keys=True))


if __name__ == "__main__":
    main()

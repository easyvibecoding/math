"""Exact repeated-receiver spectra and four-contact join controls."""

import json
import runpy
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
OLD = runpy.run_path(str(HERE.parent / "ray-glue-replay.py"))
G = OLD["LAYOUT"]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def scale(p, k):
    return tuple(k * x for x in p)


def add(p, q):
    return tuple(x + y for x, y in zip(p, q, strict=True))


def inside(label):
    return "I", label


def diagonal(a, b):
    pair = tuple(sorted((a, b)))
    other = tuple(i for i in range(4) if i not in pair)
    return "C", *min(pair, other)


def cycle(a, b, c, d):
    return diagonal(a, c)


def spectrum(vectors, repeated, near=None):
    i, j = repeated
    k, l = [v for v in range(4) if v not in repeated]
    d, u, v = vectors[i], vectors[k], vectors[l]
    if d == vectors[j]:
        rays = (d, u, v)
        order = OLD["angular_order"](rays)
        gaps = [s for s, label in enumerate(order) if det(rays[order[s - 1]], rays[label]) < 0]
        if not gaps:
            return "same_enclosing", ({inside(near)} if near is not None else {inside(i), inside(j)})
        (s,) = gaps
        middle = (order[s:] + order[:s])[1]
        if middle == 0:
            return "same_middle", {inside(i), inside(j), diagonal(i, j)}
        middle_label = k if middle == 1 else l
        return "same_extreme", {inside(middle_label), diagonal(i, k), diagonal(i, l)}
    assert d == scale(vectors[j], -1)
    du, dv = det(d, u), det(d, v)
    if du * dv < 0:
        above, below = (k, l) if du > 0 else (l, k)
        sign = -det(vectors[above], vectors[below])
        return "opposite_enclosing", {diagonal(i, j), inside(i if sign > 0 else j)}
    if du < 0:
        i, j = j, i
    if det(u, v) < 0:
        k, l = l, k
    return "opposite_boundary", {cycle(i, k, l, j), inside(k), inside(l)}


def flip(vectors, indices):
    return tuple(scale(v, -1) if i in indices else v for i, v in enumerate(vectors))


def repeated_cases(pair):
    unused = [i for i in range(4) if i not in pair]
    for d, u, v in permutations(((1, 0), (1, 1), (0, 1))):
        directions = [None] * 4
        directions[pair[0]] = directions[pair[1]] = d
        directions[unused[0]], directions[unused[1]] = u, v
        for signs in product((-1, 1), repeat=4):
            yield tuple(scale(x, s) for x, s in zip(directions, signs, strict=True))


def area(a, b, c):
    return det((b[0] - a[0], b[1] - a[1]), (c[0] - a[0], c[1] - a[1]))


def mode(points):
    minors = [(-1)**i * area(*(p for k, p in enumerate(points) if k != i)) for i in range(4)]
    if not all(minors):
        return None
    positive = [i for i, v in enumerate(minors) if v > 0]
    negative = [i for i, v in enumerate(minors) if v < 0]
    if len(positive) == 1:
        return inside(positive[0])
    if len(negative) == 1:
        return inside(negative[0])
    assert len(positive) == len(negative) == 2
    return diagonal(*positive)


def double_pair_check(grid):
    tests = 0
    for signs in product((-1, 1), repeat=4):
        a, b = signs[0] == signs[1], signs[2] == signs[3]
        choices = product((0, 1) if a else (None,), (2, 3) if b else (None,))
        vectors = ((signs[0], 0), (signs[1], 0), (0, signs[2]), (0, signs[3]))
        for near_a, near_b in choices:
            if a and b:
                expected = diagonal(near_a, 5 - near_b)
            elif a:
                expected = inside(near_a)
            elif b:
                expected = inside(near_b)
            else:
                expected = diagonal(0, 1)
            found = set()
            for radii in product(grid, repeat=4):
                if a and radii[near_a] >= radii[1 - near_a]:
                    continue
                if b and radii[near_b] >= radii[5 - near_b]:
                    continue
                candidate = mode(tuple(scale(v, r) for v, r in zip(vectors, radii, strict=True)))
                if candidate:
                    found.add(candidate)
            assert found == {expected}
            tests += 1
    return tests


def check_finite():
    pair = (0, 1)
    sizes, joint_sizes, observed = Counter(), Counter(), Counter()
    grid = (1, 2, 3, 4, 6, 9, 16)
    for vectors in repeated_cases(pair):
        same = vectors[0] == vectors[1]
        name, modes = spectrum(vectors, pair)
        if same:
            assert len(modes | spectrum(flip(vectors, pair), pair)[1]) in (3, 4)
        for single in (2, 3):
            one = modes | spectrum(flip(vectors, (single,)), pair)[1]
            sizes[len(one)] += 1
            if same:
                together = (one | spectrum(flip(vectors, pair), pair)[1]
                            | spectrum(flip(vectors, (*pair, single)), pair)[1])
                assert len(together) == 7
                joint_sizes[len(together)] += 1
        assert len(set.union(*(spectrum(flip(vectors, x), pair)[1]
                               for x in ((), (2,), (3,), (2, 3))))) == 7
        for near in (pair if same else (None,)):
            seen = set()
            for radii in product(grid, repeat=4):
                if near is not None and radii[near] >= radii[1 - near]:
                    continue
                current = mode(tuple(scale(v, r) for v, r in zip(vectors, radii, strict=True)))
                if current:
                    seen.add(current)
            assert seen == spectrum(vectors, pair, near)[1]
            observed[name] += 1

    paired = {}
    for other in ((0, 2), (2, 3)):
        lefts = [v for v in repeated_cases(pair) if v[0] == v[1]]
        rights = [v for v in repeated_cases(other) if v[other[0]] == v[other[1]]]
        count = 0
        for a, b in product(lefts, rights):
            left = spectrum(a, pair)[1] | spectrum(flip(a, pair), pair)[1]
            right = spectrum(b, other)[1] | spectrum(flip(b, other), other)[1]
            assert left & right
            count += 1
        paired[str(other)] = count
    return {"fixed_types_checked": observed, "single_reversal_size": sizes,
            "joint_plus_single_size": joint_sizes, "same_blocks_pairs": paired,
            "double_pair_types": double_pair_check(grid)}


LEFT = (0, 0, 1, 2)
RIGHT = (3, 4, 3, 5)
LA = ((0, 0), (0, 0), (1, 0), (2, 0))
RA = ((0, 0), (0, -4), (0, 0), (1, 0))


def local_lines(owners, directions, anchors):
    return {j: G["through"](a, add(a, d)) for j, d, a in zip(owners, directions, anchors, strict=True)}


def local_blocks(left, right, left_directions, right_directions):
    out = {}
    for lines, labels, receivers, directions in (
        (left, LEFT, RIGHT, left_directions), (right, RIGHT, LEFT, right_directions)
    ):
        for support in lines:
            ports = [i for i, j in enumerate(labels) if j == support]
            ray = directions[ports[0]]
            inside_marks = sorted(
                (j for j in lines if j != support),
                key=lambda j: sum(a*b for a, b in zip(ray, G["meeting"](lines, support, j), strict=True))
            )
            lower, upper = inside_marks
            if len(ports) == 1:
                out[support] = ((lower,), (upper, receivers[ports[0]]))
            elif directions[ports[0]] == directions[ports[1]]:
                out[support] = (tuple(inside_marks), tuple(receivers[i] for i in ports))
            else:
                out[support] = ((lower, receivers[ports[1]]), (upper, receivers[ports[0]]))
    return out


def weak_control():
    ld = ((1, 0), (1, 0), (1, 1), (1, -1))
    rd = ((1, 0), (1, 1), (-1, 0), (0, 1))
    left = local_lines(LEFT, ld, LA)
    right = local_lines(RIGHT, rd, RA)
    target = tuple(add(a, scale(d, 40 * r)) for a, d, r in zip(LA, ld, (4, 2, 1, 1), strict=True))
    source = tuple(add(a, scale(d, 40 * r)) for a, d, r in zip(RA, rd, (2, Q(1, 4), 3, 3), strict=True))
    assert mode(source) == mode(target) == inside(1)
    assert spectrum(rd, (0, 2))[0] == "opposite_boundary"
    assert spectrum(ld, (0, 1))[0] == "same_middle"
    transform, scales = OLD["projectivity"](source, target)
    marks = [G["meeting"](right, i, j) for i, j in combinations(right, 2)]
    assert any(y < 0 for _, y in marks) and all(y >= 0 for _, y in source)
    origin = (Q(0), Q(0))
    denominator = sum(x*y for x, y in zip(scales, OLD["barycentric"](source[:3], origin), strict=True))
    assert denominator > 0
    assert all(transform(p) == q for p, q in zip(source, target, strict=True))
    moved = {i: G["through"](*(transform(G["meeting"](right, i, j)) for j in right if j != i))
             for i in right}
    joined = {**left, **moved}
    assert G["generic"](joined)
    profile = local_blocks(left, right, ld, rd)
    assert G["orders_valid"](profile, joined)
    return {"mode": mode(source), "origin_denominator": str(denominator),
            "old_marks": [list(map(str, p)) for p in marks],
            "source": [list(map(str, p)) for p in source], "target": [list(map(str, p)) for p in target],
            "literal": G["literal"](profile, joined)}


def angular_margin(directions, anchors, cutoff):
    for i, j in combinations(range(4), 2):
        u, v = directions[i], directions[j]
        a, b = anchors[i], anchors[j]
        lead = abs(det(u, v))
        if lead:
            error = Q(abs(det(u, b)) + abs(det(a, v)), cutoff) + Q(abs(det(a, b)), cutoff**2)
            assert lead > error
        else:
            assert a == b == (0, 0)


def method_failure():
    ld = ((-1, 0), (-1, 0), (-1, -1), (0, 1))
    rd = ((-1, 0), (1, 1), (1, 0), (0, -1))
    possible_left = spectrum(ld, (0, 1))[1] | spectrum(flip(ld, (0, 1)), (0, 1))[1]
    possible_right = spectrum(rd, (0, 2))[1]
    assert possible_left.isdisjoint(possible_right)
    cutoff = 32
    angular_margin(ld, LA, cutoff)
    angular_margin(flip(ld, (0, 1)), LA, cutoff)
    angular_margin(rd, RA, cutoff)
    blocks = local_blocks(local_lines(LEFT, ld, LA), local_lines(RIGHT, rd, RA), ld, rd)
    lines = {i: (Q(m), Q(-1), Q(b)) for i, (m, b) in
             enumerate(((2, 6), (0, -10), (-3, -10), (10, 3), (5, -3), (6, 8)))}
    assert G["generic"](lines) and G["orders_valid"](blocks, lines)
    return {"left_types": sorted(possible_left), "right_types": sorted(possible_right),
            "sufficient_far_parameter": cutoff,
            "free_lines": [list(map(str, lines[i])) for i in sorted(lines)],
            "literal": G["literal"](blocks, lines)}


if __name__ == "__main__":
    print(json.dumps({"finite": check_finite(), "weak_chart": weak_control(),
                      "method_failure": method_failure()}, indent=2, sort_keys=True))

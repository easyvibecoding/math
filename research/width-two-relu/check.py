#!/usr/bin/env python3
"""Cross-check the compressed images against a separate input partition."""

from fractions import Fraction as Q
from itertools import pairwise
from random import Random

from verify import analyze, carrier, parse_network, reachable, scalar_range


def evaluate(pair, t):
    slope, intercept = pair
    return slope * t + intercept


def input_partition(initial, layers):
    """Retain affine formulas on intervals of the original scalar input."""
    start, end = initial
    cells = [(Q(0), Q(1), (end[0] - start[0], start[0]), (end[1] - start[1], start[1]))]
    yield cells
    for layer in layers:
        refined = []
        for left, right, p, q in cells:
            equations = [
                (a * p[0] + b * q[0], a * p[1] + b * q[1] + c)
                for a, b, c in layer
            ]
            roots = [-b / a for a, b in equations if a]
            cuts = sorted({left, right} | {r for r in roots if left < r < right})
            for lo, hi in pairwise(cuts):
                mid = (lo + hi) / 2
                first, second = [pair if evaluate(pair, mid) >= 0 else (Q(0), Q(0))
                                 for pair in equations]
                refined.append((lo, hi, first, second))
        cells = refined
        yield cells


def images(cells):
    return [((evaluate(p, left), evaluate(q, left)),
             (evaluate(p, right), evaluate(q, right)))
            for left, right, p, q in cells]


def on_segment(x, segment):
    a, b = segment
    return ((b[0] - a[0]) * (x[1] - a[1]) == (b[1] - a[1]) * (x[0] - a[0])
            and all(min(p, q) <= t <= max(p, q) for p, q, t in zip(a, b, x)))


def covered(segment, cover):
    """Independent containment check using exact intersections on the segment."""
    a, b = segment
    if a == b:
        return any(on_segment(a, other) for other in cover)

    dx, dy = b[0] - a[0], b[1] - a[1]
    axis = 0 if dx else 1
    extent = b[axis] - a[axis]
    intervals = []
    for u, v in cover:
        if any(dx * (p[1] - a[1]) != dy * (p[0] - a[0]) for p in (u, v)):
            continue
        start, end = sorted(((u[axis] - a[axis]) / extent, (v[axis] - a[axis]) / extent))
        if start <= 1 and end >= 0:
            intervals.append((max(Q(0), start), min(Q(1), end)))

    through = Q(0)
    for left, right in sorted(intervals):
        if left > through:
            return False
        through = max(through, right)
    return through == 1


def compare(spec):
    initial, layers, output = parse_network(spec)
    partitions = input_partition(initial, layers)
    layer_images = reachable(initial, layers)
    for depth, (cells, compressed) in enumerate(zip(partitions, layer_images, strict=True)):
        separate = images(cells)
        assert all(covered(s, separate) for s in compressed), (depth, spec, separate, compressed)
        assert all(covered(s, compressed) for s in separate), (depth, spec, separate, compressed)
        carriers = {carrier(a, b) for a, b in compressed if a != b}
        assert len(carriers) <= 1 + 2 * depth, (depth, spec)
        assert len(compressed) <= 1 + len(carriers) * (len(carriers) - 1) // 2
        assert scalar_range(separate, output) == scalar_range(compressed, output)
    return scalar_range(compressed, output)


def tent_network(depth):
    return {"hidden": [[[2, -4, 0], [2, -4, -1]]] * depth, "output": [1, -2, "-1/2"]}


def gap_network():
    return {
        "hidden": [
            [[2, 0, 0], [2, 0, -1]],
            [[1, 0, 0], [1, -2, "-1/2"]],
            [[-1, 1, "3/4"], [1, 1, "-5/4"]],
        ],
        "output": [1, 1, 0],
    }


def check_examples():
    no_root = gap_network()
    prefix = {**no_root, "hidden": no_root["hidden"][:2]}
    initial, layers, _ = parse_network(prefix)
    before_last = list(reachable(initial, layers))[-1]
    assert ((Q(0), Q(0)), (Q(1, 2), Q(0))) in before_last
    assert ((Q(3, 2), Q(0)), (Q(2), Q(0))) in before_last
    assert not any(on_segment((Q(1), Q(0)), s) for s in before_last)
    # Interpolating between (0, 0) and (2, 0) invents a zero at (1, 0).
    assert max(Q(0), Q(3, 4) - 1) + max(Q(0), 1 - Q(5, 4)) == 0
    assert compare(no_root) == (Q(1, 4), Q(3, 4))
    assert not analyze(no_root)["zero_exists"]
    yes_root = {**no_root, "output": [1, 1, "-1/4"]}
    assert analyze(yes_root)["zero_exists"]

    collapsed = {"hidden": [[[0, 0, 0], [0, 0, -1]]] * 3, "output": [1, 2, 0]}
    assert compare(collapsed) == (0, 0)
    assert compare({**collapsed, "output": [1, 2, -1]}) == (-1, -1)

    scene = tent_network(10)
    start, layers, _ = parse_network(scene)
    assert len(list(input_partition(start, layers))[-1]) == 2**10
    replay = analyze(tent_network(128))
    assert replay["minimum"] == "-1/2" and replay["maximum"] == "1/2"
    assert replay["segments_after_each_layer"] == [1] + [2] * 128
    print("Exact regression: the gap example has range [1/4, 3/4].")
    print("Tent iterates: 1024 input cells at depth 10, 2 image segments at depth 128.")


def check_random():
    prng = Random(20261202)
    candidates = ["-3", "-2", "-1", "-2/3", "-1/2", "0", "0", "1/7", "1/2", "1", "2", "3"]
    for case in range(640):
        depth = case % 10
        spec = {
            "input_affine": [[prng.choice(candidates) for _ in range(2)] for _ in range(2)],
            "hidden": [[[prng.choice(candidates) for _ in range(3)] for _ in range(2)]
                       for _ in range(depth)],
            "output": [prng.choice(candidates) for _ in range(3)],
        }
        compare(spec)
    print("640 seeded rational networks agree at every layer with a separate input partition.")


if __name__ == "__main__":
    check_examples()
    check_random()

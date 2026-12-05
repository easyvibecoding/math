"""Planar exact replay of the first-exit argument for convex inputs."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "width-two-relu"))
from verify import reachable, scalar_range


ZERO = (Q(0), Q(0), Q(0))
IDENTITY = ((Q(1), Q(0), Q(0)), (Q(0), Q(1), Q(0)))
MODES = tuple(product((False, True), repeat=2))


def eval_row(row, point):
    a, b, c = row
    return a * point[0] + b * point[1] + c


def compose_row(row, prefix):
    a, b, c = row
    p, q = prefix
    return a * p[0] + b * q[0], a * p[1] + b * q[1], a * p[2] + b * q[2] + c


def clip(vertices, row, sign):
    """Closed half-plane clipping, preserving degenerate cells."""
    output = []
    for start, end in zip(vertices, vertices[1:] + vertices[:1], strict=True):
        left, right = sign * eval_row(row, start), sign * eval_row(row, end)
        if left >= 0:
            output.append(start)
        if left * right < 0:
            alpha = left / (left - right)
            output.append(tuple(a + alpha * (b - a) for a, b in zip(start, end, strict=True)))
    return list(dict.fromkeys(output))


def branch(vertices, affine, mode):
    for row, active in zip(affine, mode, strict=True):
        vertices = clip(vertices, row, 1 if active else -1)
    return vertices


def affine_range(vertices, row):
    values = [eval_row(row, point) for point in vertices]
    return min(values), max(values)


def combine(ranges):
    return None if not ranges else (min(lo for lo, _ in ranges), max(hi for _, hi in ranges))


def first_exit_range(vertices, layers, final_row):
    prefix = IDENTITY
    ranges = []
    for i, layer in enumerate(layers):
        if not vertices:
            break
        affine = tuple(compose_row(row, prefix) for row in layer)
        for mode in MODES:
            if all(mode):
                continue
            cell = branch(vertices, affine, mode)
            if not cell:
                continue
            if any(mode):
                axis = mode.index(True)
                lo, hi = affine_range(cell, affine[axis])
                segment = ((lo, Q(0)), (hi, Q(0))) if axis == 0 else ((Q(0), lo), (Q(0), hi))
            else:
                segment = ((Q(0), Q(0)), (Q(0), Q(0)))
            for image in reachable(segment, layers[i + 1:]):
                last_image = image
            ranges.append(scalar_range(last_image, final_row))
        vertices = branch(vertices, affine, (True, True))
        prefix = affine
    if vertices:
        ranges.append(affine_range(vertices, compose_row(final_row, prefix)))
    return combine(ranges)


def exhaustive_range(vertices, layers, output):
    cells = [(vertices, IDENTITY)] if vertices else []
    for layer in layers:
        children = []
        for polygon, prefix in cells:
            affine = tuple(compose_row(row, prefix) for row in layer)
            for mode in MODES:
                cell = branch(polygon, affine, mode)
                if cell:
                    children.append((cell, tuple(row if active else ZERO
                                                for row, active in zip(affine, mode, strict=True))))
        cells = children
    return combine([affine_range(poly, compose_row(output, pair)) for poly, pair in cells])


def rational_vertices(vertices):
    return [tuple(map(Q, point)) for point in vertices]


def check():
    triangle = rational_vertices([(0, 0), (1, 0), (0, 1)])
    square = rational_vertices([(0, 0), (1, 0), (1, 1), (0, 1)])
    layer = [IDENTITY]
    row = Q(1), Q(1), Q(-3, 2)
    assert first_exit_range(triangle, layer, row) == (Q(-3, 2), Q(-1, 2))
    assert first_exit_range(square, layer, row) == (Q(-3, 2), Q(1, 2))
    domains = [
        triangle, square, rational_vertices([(-1, 0), (1, -2), (2, 3), (0, 2)]),
        rational_vertices([(-1, 3), (2, -1)]), rational_vertices([(0, 0)]), [],
    ]
    values = [Q(-2), Q(-1), Q(-1, 3), Q(0), Q(0), Q(1, 2), Q(1), Q(2)]
    rng = Random(20261202)
    for case in range(240):
        poly = domains[case % len(domains)]
        layers = [tuple(tuple(rng.choice(values) for _ in range(3)) for _ in range(2))
                  for _ in range(case % 7)]
        output = tuple(rng.choice(values) for _ in range(3))
        assert first_exit_range(poly, layers, output) == exhaustive_range(poly, layers, output)
    print("240 exact planar cases agree; replacing the triangle by its bounding box invents a zero.")


if __name__ == "__main__":
    check()

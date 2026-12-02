"""Exact rational witness from row 67 of Corey and Luber's public dataset."""

import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path


LINE_POINTS = (
    (1, 2, 3, 4), (1, 5, 6), (2, 5, 7), (3, 5, 8),
    (4, 5, 9), (2, 6, 10), (7, 8, 10, 12), (6, 7, 11),
    (8, 9, 11), (1, 10, 11), (3, 9, 12), (4, 11, 12),
)
SOURCE_ROW_SHA256 = "00cbae8591c033956bf7381c0e8e3216af1b3d0d1e6efdb95da0ab1217f07dc2"
CENTER = (-2, Fraction(-1, 3), -2)
TRANSFORM = ((-1, -1, 0), (-1, -1, -1), (0, -1, -1))
ORTHOGONAL_RAYS = (
    (1, 1, 0), (1, 1, 1), (4, 4, 3), (3, 3, 1),
    (2, 3, 3), (3, 4, 3), (0, 1, 1), (2, 1, 0),
    (5, 6, 4), (2, 3, 2), (3, 5, 4), (6, 8, 5),
    (1, -1, 0), (3, -3, 1), (0, 1, -1), (3, -6, 4),
    (6, -7, 3), (1, 0, -1), (1, -2, 2), (1, -3, 3),
    (4, -8, 7), (2, -2, 1), (2, 1, -4), (7, -9, 6),
)


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def primitive(v):
    denominator = lcm(*(Fraction(q).denominator for q in v))
    vector = tuple(int(denominator * q) for q in v)
    sign = 1 if next(q for q in vector if q) > 0 else -1
    divisor = gcd(*vector)
    return tuple(sign * q // divisor for q in vector)


def chart(x, y, z):
    p1, p2, p7, p10 = (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)
    l1 = cross(p1, p2)
    l3 = cross(p2, p7)
    l6 = cross(p2, p10)
    l7 = cross(p7, p10)
    l10 = cross(p1, p10)
    p5 = (0, -x, 1)
    l2 = cross(p1, p5)
    p6 = cross(l2, l6)
    l8 = cross(p6, p7)
    p11 = cross(l8, l10)
    p3 = (-y, 1, 0)
    l4 = cross(p3, p5)
    p8 = cross(l4, l7)
    l9 = cross(p8, p11)
    p4 = (-z, 1, 0)
    l5 = cross(p4, p5)
    p9 = cross(l5, l9)
    l11 = cross(p3, p9)
    p12 = cross(l7, l11)
    l12 = cross(p4, p11)
    points = (p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12)
    lines = (l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12)
    return points, lines


def factors(x, y, z):
    common = -x * (x + 1) * y * z + y + 1
    return common - x * (x + 2) * z + x * y, common - x * (x + 1) * y


def check_symbolic_identity():
    # Propagate coordinatewise degree bounds in the raw formulas, then use
    # tensor-product interpolation to check the polynomial identity exactly.
    empty = (-1, -1, -1)

    class Degree:
        def __init__(self, bounds):
            self.bounds = bounds

        @classmethod
        def of(cls, value):
            if isinstance(value, cls):
                return value
            return cls((0, 0, 0) if value else empty)

        def __add__(self, value):
            return Degree(tuple(map(max, self.bounds, Degree.of(value).bounds)))

        def __neg__(self):
            return self

        def __sub__(self, value):
            return self + value

        def __rsub__(self, value):
            return self + value

        __radd__ = __add__

        def __mul__(self, value):
            rhs = Degree.of(value).bounds
            if self.bounds == empty or rhs == empty:
                return Degree(empty)
            return Degree(tuple(x + y for x, y in zip(self.bounds, rhs)))

        __rmul__ = __mul__

    variables = tuple(Degree(tuple(int(i == j) for j in range(3))) for i in range(3))
    points, lines = chart(*variables)
    a, b = factors(*variables)
    bounds = (dot(points[-1], lines[-1]) + a * b).bounds
    for x, y, z in product(*(range(n + 1) for n in bounds)):
        points, lines = chart(x, y, z)
        a, b = factors(x, y, z)
        assert dot(points[-1], lines[-1]) == a * b
    return bounds


def check_source(path):
    row = path.read_bytes().splitlines(keepends=True)[66]
    assert sha256(row).hexdigest() == SOURCE_ROW_SHA256
    colex = [(a, b, c) for c in range(3, 13) for b in range(2, c) for a in range(1, b)]
    expected = {triple for points in LINE_POINTS for triple in combinations(points, 3)}
    assert len(row.rstrip()) == len(colex) == 220
    decoded = {triple for triple, marker in zip(colex, row) if marker == ord("0")}
    assert decoded == expected


def projective_jacobian_rank(rays, edges):
    fixed = [next(k for k, value in enumerate(ray) if value) for ray in rays]
    charts = [tuple(k for k in range(3) if k != coordinate) for coordinate in fixed]
    matrix = [[Fraction(0)] * (2 * len(rays)) for _ in edges]
    for row, (i, j) in zip(matrix, sorted(edges)):
        row[2 * i:2 * i + 2] = [Fraction(rays[j][k]) for k in charts[i]]
        row[2 * j:2 * j + 2] = [Fraction(rays[i][k]) for k in charts[j]]

    rank = 0
    for k in range(2 * len(rays)):
        pivot = next((i for i in range(rank, len(matrix)) if matrix[i][k]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        for i in range(rank + 1, len(matrix)):
            multiplier = matrix[i][k] / matrix[rank][k]
            if multiplier:
                matrix[i] = [a - multiplier * b for a, b in zip(matrix[i], matrix[rank])]
        rank += 1
    return rank


def check_witness():
    points, lines = chart(*CENTER)
    assert all(any(ray) for ray in (*points, *lines))
    assert all(dot(p, line) == 0 if i in support else dot(p, line) != 0
               for i, p in enumerate(points, 1) for line, support in zip(lines, LINE_POINTS))
    for a, b, c in combinations(range(1, 13), 3):
        collinear = dot(cross(points[a - 1], points[b - 1]), points[c - 1]) == 0
        assert collinear == any({a, b, c} <= set(support) for support in LINE_POINTS)

    transform = TRANSFORM
    dual = (cross(transform[1], transform[2]), cross(transform[2], transform[0]),
            cross(transform[0], transform[1]))
    determinant = dot(transform[0], dual[0])
    assert determinant == 1
    transformed = tuple(primitive(tuple(dot(row, p) for row in transform)) for p in points)
    transformed += tuple(primitive(tuple(dot(row, line) for row in dual)) for line in lines)
    assert transformed == ORTHOGONAL_RAYS

    edges = {(p - 1, 12 + l) for l, support in enumerate(LINE_POINTS) for p in support}
    assert len(edges) == 38
    assert max(sum(v in edge for edge in edges) for v in range(24)) == 4
    assert all(len(set(a) & set(b)) <= 1 for a, b in combinations(LINE_POINTS, 2))
    reached = {0}
    for _ in range(23):
        reached |= {v for edge in edges if reached.intersection(edge) for v in edge}
    assert reached == set(range(24))
    for i, j in combinations(range(24), 2):
        assert any(cross(transformed[i], transformed[j]))
        assert (dot(transformed[i], transformed[j]) == 0) == ((i, j) in edges)
    assert projective_jacobian_rank(transformed, edges) == 37

    x, y, z = CENTER
    assert factors(x, y, z) == (0, 0)
    ay = -(x * (x + 1)) * z + x + 1
    by = -(x * (x + 1)) * (z + 1) + 1
    dx_difference = (2 * x + 2) * (y - z)
    assert ay == by == 3
    assert ay * dx_difference == -10


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Optional local copy of the pinned upstream .dat file")
    args = parser.parse_args()
    if args.source is not None:
        check_source(args.source)
    check_witness()
    bounds = check_symbolic_identity()
    print(f"24 vertices, 38 edges, maximum degree 4, 276 exact pair checks; "
          f"closing identity degrees bounded by {bounds}; projective Jacobian rank 37; "
          "transverse chart determinant -10")


if __name__ == "__main__":
    main()

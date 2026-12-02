#!/usr/bin/env python3
"""Certified additive approximation of planar Gram completion on a cycle."""

import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import random


def circle_grid(m):
    """Counterclockwise rational points, each encoded by (x numerator, y numerator, denominator)."""
    if type(m) is not int or m < 1:
        raise ValueError("mesh must be a positive integer")
    points = []
    for turn in range(4):
        for j in range(m):
            x, y, denominator = m * m - j * j, 2 * m * j, m * m + j * j
            for _ in range(turn):
                x, y = -y, x
            points.append((x, y, denominator))
    return points


def dot_parts(a, b):
    return a[0] * b[0] + a[1] * b[1], a[2] * b[2]


def dot(a, b):
    return Fraction(*dot_parts(a, b))


def compare_dot(a, b, target):
    numerator, denominator = dot_parts(a, b)
    return numerator * target.denominator - target.numerator * denominator


def first_true(count, predicate):
    left, right = 0, count
    while left < right:
        mid = (left + right) // 2
        if predicate(mid):
            right = mid
        else:
            left = mid + 1
    return left


def successor_table(active):
    """Next active position at or beyond each index in the doubled circle."""
    size = len(active)
    successors = [2 * size] * (2 * size + 1)
    for j in range(2 * size - 1, -1, -1):
        successors[j] = j if active[j % size] else successors[j + 1]
    return successors


def predecessor(points, root, lo, hi, successors):
    size = len(points)
    count = size // 2 + 1
    for direction in (1, -1):
        def compare(offset, target):
            return compare_dot(points[root], points[(root + direction * offset) % size], target)

        first = first_true(count, lambda j: compare(j, hi) <= 0)
        past_last = first_true(count, lambda j: compare(j, lo) < 0)
        if first >= past_last:
            continue
        start = (root + first if direction == 1 else root - past_last + 1) % size
        index = successors[start]
        if index < start + past_last - first:
            return index % size
    return -1


def grid_witness(points, correlations, tolerance):
    """Return an accepted path of grid indices, or None after the exact feasibility scan."""
    active = [True] + [False] * (len(points) - 1)
    provenance = []
    for c in correlations[:-1]:
        successors = successor_table(active)
        previous = [predecessor(points, j, c - tolerance, c + tolerance, successors)
                    for j in range(len(points))]
        active = [j != -1 for j in previous]
        if not any(active):
            return None
        provenance.append(previous)
    c = correlations[-1]
    closing = next((j for j, valid in enumerate(active) if valid
                    and compare_dot(points[0], points[j], c - tolerance) >= 0
                    and compare_dot(points[0], points[j], c + tolerance) <= 0), None)
    if closing is None:
        return None
    path = [closing]
    for previous in reversed(provenance):
        path.append(previous[path[-1]])
    return list(reversed(path))


def path_error(points, correlations, path):
    return max(abs(dot(points[i], points[j]) - c)
               for i, j, c in zip(path, path[1:] + path[:1], correlations, strict=True))


def check_correlations(correlations):
    if len(correlations) < 3 or any(abs(c) > 1 for c in correlations):
        raise ValueError("expected at least three rational correlations in [-1,1]")


def solve(correlations, epsilon):
    check_correlations(correlations)
    if not 0 < epsilon <= 2:
        raise ValueError("accuracy must be in (0,2]")
    m = -(Fraction(-4) // epsilon)
    points = circle_grid(m)
    rejected = Fraction(0)
    path = [0] * len(correlations)
    upper = path_error(points, correlations, path)
    while upper - rejected > epsilon / 2:
        middle = (upper + rejected) / 2
        witness = grid_witness(points, correlations, middle)
        if witness is None:
            rejected = middle
        else:
            path = witness
            upper = path_error(points, correlations, path)
    lower = max(Fraction(0), rejected - Fraction(2, m))
    return {
        "correlations": [str(c) for c in correlations],
        "accuracy": str(epsilon),
        "mesh": m,
        "lower": str(lower),
        "upper": str(upper),
        "grid_lower": str(rejected),
        "path": path,
    }


def check_certificate(cert):
    correlations = [Fraction(c) for c in cert["correlations"]]
    check_correlations(correlations)
    epsilon = Fraction(cert["accuracy"])
    grid_lower = Fraction(cert["grid_lower"])
    lower, upper = Fraction(cert["lower"]), Fraction(cert["upper"])
    if not 0 < epsilon <= 2 or not 0 <= grid_lower <= upper <= 2:
        raise ValueError("invalid accuracy or bracket")
    points = circle_grid(cert["mesh"])
    path = cert["path"]
    if len(path) != len(correlations) or any(type(i) is not int or not 0 <= i < len(points) for i in path):
        raise ValueError("invalid path")
    if path[0] != 0 or path_error(points, correlations, path) != upper:
        raise ValueError("witness does not realize the claimed upper bound")
    if lower != max(Fraction(0), grid_lower - Fraction(2, cert["mesh"])) or upper - lower > epsilon:
        raise ValueError("invalid mesh correction or final accuracy")
    if grid_lower and grid_witness(points, correlations, grid_lower) is not None:
        raise ValueError("claimed infeasible grid tolerance admits an exact path")


def dense_feasible(points, correlations, tolerance):
    """Independent dense exact oracle for the bounded regression fixtures."""
    active = {0}
    for c in correlations[:-1]:
        active = {i for i, p in enumerate(points) if any(abs(dot(p, points[j]) - c) <= tolerance for j in active)}
    return any(abs(dot(points[i], points[0]) - correlations[-1]) <= tolerance for i in active)


def verify():
    rng = random.Random(813)
    count = 0
    for m, n in product(range(1, 6), range(3, 8)):
        points = circle_grid(m)
        assert all(x*x + y*y == d*d for x, y, d in points)
        for _ in range(20):
            correlations = [Fraction(rng.randrange(-6, 7), 6) for _ in range(n)]
            if rng.randrange(2):
                u, v = rng.choices(points, k=2)
                # Hit exact inclusivity boundaries as well as generic tolerances.
                tolerance = abs(correlations[rng.randrange(n)] - dot(u, v))
            else:
                tolerance = Fraction(rng.randrange(0, 9), 6)
            path = grid_witness(points, correlations, tolerance)
            assert (path is not None) == dense_feasible(points, correlations, tolerance)
            assert path is None or path_error(points, correlations, path) <= tolerance
            count += 1

    angle_fixture = [Fraction(-1, 2)] * 3
    zero_fixture = [Fraction(0)] * 3
    half_fixture = list(map(Fraction, ("1", "1/2", "1")))
    exact = solve(angle_fixture, Fraction(1, 16))
    cases = [exact, solve(zero_fixture, Fraction(1, 16)), solve(half_fixture, Fraction(1, 16))]
    for certificate in cases:
        check_certificate(certificate)
    assert cases[0]["lower"] == "0"
    assert Fraction(cases[1]["lower"]) <= Fraction(1, 2) <= Fraction(cases[1]["upper"])

    rejected = 0
    for bad in (
        {**exact, "path": [0, 1 << 80, 0]},
        {**exact, "upper": "1"},
        {**exact, "lower": "1"},
        {**cases[2], "grid_lower": cases[2]["upper"],
         "lower": str(max(Fraction(0), Fraction(cases[2]["upper"]) - Fraction(2, cases[2]["mesh"])))},
    ):
        try:
            check_certificate(bad)
        except ValueError:
            rejected += 1
    assert rejected == 4
    return {"dense_oracle_comparisons": count, "seed": 813, "invalid_certificates_rejected": rejected,
            "examples": cases}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("correlations", nargs="*")
    cli.add_argument("--epsilon", type=Fraction)
    cli.add_argument("--check", type=Path)
    cli.add_argument("--check-certificate", type=Path)
    args = cli.parse_args()
    try:
        if args.check_certificate:
            certificate = json.loads(args.check_certificate.read_text(encoding="utf-8"))
            if args.correlations and [Fraction(c) for c in args.correlations] != [
                Fraction(c) for c in certificate["correlations"]
            ]:
                raise ValueError("certificate input differs from the requested correlations")
            if args.epsilon is not None and args.epsilon != Fraction(certificate["accuracy"]):
                raise ValueError("certificate accuracy differs from the requested accuracy")
            check_certificate(certificate)
            print("Verified rational witness and certified error bracket.")
            return
        epsilon = Fraction(1, 16) if args.epsilon is None else args.epsilon
        report = solve([Fraction(c) for c in args.correlations], epsilon) if args.correlations else verify()
        encoded = json.dumps(report, indent=2, sort_keys=True) + "\n"
        if args.check and args.check.read_text(encoding="utf-8") != encoded:
            raise ValueError("stored replay differs from exact computation")
        print(encoded, end="")
    except (ArithmeticError, KeyError, OSError, TypeError, ValueError) as error:
        cli.exit(1, f"invalid input: {error}\n")


if __name__ == "__main__":
    main()

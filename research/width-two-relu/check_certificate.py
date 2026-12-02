#!/usr/bin/env python3
"""Check exact width-two polyhedral reachability certificates without an LP solver."""

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path

from polyhedral_model import FORMAT, branches, enable_large_cli_rationals, load_json, parse_problem


ZERO = Fraction(0)
ONE = Fraction(1)
MODES = tuple(product((False, True), repeat=2))


def fields(value, expected):
    if type(value) is not dict or value.keys() != expected:
        raise ValueError("unexpected certificate fields")


def rational(value):
    if type(value) is not str:
        raise ValueError("expected a rational string")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError("invalid rational number") from error


def vector(values, length):
    if type(values) is not list or len(values) != length:
        raise ValueError("incorrect certificate vector length")
    return tuple(map(rational, values))


def dot(left, right):
    return sum((a * b for a, b in zip(left, right, strict=True)), ZERO)


def satisfies(point, inequalities):
    return all(dot(row[:-1], point) <= row[-1] for row in inequalities)


def evaluate(point, layers):
    for layer in layers:
        point = tuple(max(ZERO, dot(row[:-1], point) + row[-1]) for row in layer)
    return point


def parameters(start, end, inequalities):
    """Intersect [0,1] with all closed linear inequalities on a segment."""
    lower, upper = ZERO, ONE
    for row in inequalities:
        before = dot(row[:-1], start) - row[-1]
        slope = dot(row[:-1], end) - row[-1] - before
        if slope > 0:
            upper = min(upper, -before / slope)
        elif slope < 0:
            lower = max(lower, -before / slope)
        elif before > 0:
            return None
        if lower > upper:
            return None
    return lower, upper


def interpolate(start, end, parameter):
    return tuple(a + parameter * (b - a) for a, b in zip(start, end, strict=True))


def images(start, end, layer, masks):
    """Map each closed activation cell directly, including zero boundaries."""
    for inequalities, active in masks:
        interval = parameters(start, end, inequalities)
        if interval is None:
            continue
        endpoints = (interpolate(start, end, t) for t in interval)
        yield tuple(
            tuple(dot(row[:-1], point) + row[-1] if retained else ZERO
                  for row, retained in zip(layer, active, strict=True))
            for point in endpoints
        )


def carrier_point(carrier, parameter):
    axis, slope, shift = carrier
    other = slope * parameter + shift
    return (parameter, other) if axis == 0 else (other, parameter)


def merge(pieces):
    """Union collinear portions without filling gaps or taking a convex hull."""
    carriers = defaultdict(list)
    points = set()
    for start, end in pieces:
        if start == end:
            points.add(start)
            continue
        axis = 0 if start[0] != end[0] else 1
        other = 1 - axis
        a, b = start[axis], end[axis]
        slope = (end[other] - start[other]) / (b - a)
        shift = start[other] - slope * a
        carriers[(axis, slope, shift)].append((min(a, b), max(a, b)))

    segments = []
    for carrier, intervals in carriers.items():
        sorted_intervals = iter(sorted(intervals))
        lower, upper = next(sorted_intervals)
        for start, end in sorted_intervals:
            if start > upper:
                segments.append((carrier_point(carrier, lower), carrier_point(carrier, upper)))
                lower, upper = start, end
            else:
                upper = max(upper, end)
        segments.append((carrier_point(carrier, lower), carrier_point(carrier, upper)))

    # An isolated singleton must not be dropped even if another carrier exists.
    isolated = []
    for point in points:
        if not any(
            (end[0] - start[0]) * (point[1] - start[1])
            == (end[1] - start[1]) * (point[0] - start[0])
            and all(min(a, b) <= x <= max(a, b)
                    for a, b, x in zip(start, end, point, strict=True))
            for start, end in segments
        ):
            isolated.append((point, point))
    return segments + isolated


def target_reachable(initial, layers, target):
    segments = [initial]
    for layer in layers:
        masks = []
        for mode in MODES:
            # An active affine row c·x+d has sign >=0, equivalently -c·x<=d.
            inequalities = tuple(
                (*(-x for x in row[:-1]), row[-1]) if active
                else (*row[:-1], -row[-1])
                for row, active in zip(layer, mode, strict=True)
            )
            masks.append((inequalities, mode))
        segments = merge(
            image for start, end in segments for image in images(start, end, layer, masks)
        )
    return any(parameters(start, end, target) is not None for start, end in segments)


def combination(rows, values, dimension):
    weights = vector(values, len(rows))
    if any(weight < 0 for weight in weights):
        raise ValueError("dual multipliers must be nonnegative")
    return tuple(
        sum((weight * row[j] for weight, row in zip(weights, rows, strict=True)), ZERO)
        for j in range(dimension + 1)
    )


def dual_bound(rows, proof, affine, sign):
    fields(proof, {"value", "weights"})
    value = rational(proof["value"])
    coefficients, bias = affine[:-1], affine[-1]
    combined = combination(rows, proof["weights"], len(coefficients))
    if combined[:-1] != tuple(sign * coefficient for coefficient in coefficients):
        raise ValueError("dual projection does not yield the claimed coefficient")
    if bias + sign * combined[-1] != value:
        raise ValueError("dual projection does not yield the claimed bound")
    return value


def check_unsat_branch(branch, proof, dimension):
    if type(proof) is not dict or proof.get("key") != branch.key:
        raise ValueError("incorrect branch key")
    kind = proof.get("kind")
    if kind == "empty":
        fields(proof, {"key", "kind", "weights"})
        combined = combination(branch.rows, proof["weights"], dimension)
        if any(combined[:-1]) or combined[-1] >= 0:
            raise ValueError("Farkas combination must give 0 <= a strictly negative value")
        return
    if kind == "point" and branch.axes == ():
        fields(proof, {"key", "kind", "point"})
        point = vector(proof["point"], dimension)
        if not satisfies(point, branch.rows):
            raise ValueError("invalid primal point for the all-zero branch")
        state = evaluate((ZERO, ZERO), branch.suffix)
        if satisfies(state, branch.target):
            raise ValueError("zero-state suffix reaches the target")
        return
    if kind == "axis" and branch.axes is not None and len(branch.axes) == 1:
        fields(proof, {"key", "kind", "lower", "upper"})
        (axis, affine), = branch.axes
        lower = dual_bound(branch.rows, proof["lower"], affine, -1)
        upper = dual_bound(branch.rows, proof["upper"], affine, 1)
        if lower > upper:
            raise ValueError("projection bounds are reversed")
        initial = ((lower, ZERO), (upper, ZERO)) if axis == 0 else ((ZERO, lower), (ZERO, upper))
        if target_reachable(initial, branch.suffix, branch.target):
            raise ValueError("the axis enclosure reaches the target")
        return
    raise ValueError("certificate kind incompatible with branch")


def check_certificate(problem, certificate):
    if type(problem) is dict:
        problem = parse_problem(problem)
    if type(certificate) is not dict or certificate.get("format") != FORMAT:
        raise ValueError("unrecognized certificate format")
    status = certificate.get("status")
    if status == "sat":
        fields(certificate, {"format", "status", "input"})
        point = vector(certificate["input"], problem.dimension)
        if not satisfies(point, problem.inputs):
            raise ValueError("witness violates an input inequality")
        if not satisfies(evaluate(point, problem.hidden), problem.target):
            raise ValueError("witness does not reach the target")
        return status
    if status == "unsat":
        fields(certificate, {"format", "status", "branches"})
        submitted = certificate["branches"]
        if type(submitted) is not list or len(submitted) != 3 * len(problem.hidden) + 1:
            raise ValueError("certificate must cover every first-clipping branch")
        for branch, proof in zip(branches(problem), submitted, strict=True):
            try:
                check_unsat_branch(branch, proof, problem.dimension)
            except ValueError as error:
                raise ValueError(f"{branch.key}: {error}") from error
        return status
    raise ValueError("unrecognized certificate status")


def main():
    enable_large_cli_rationals()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        instance = load_json(args.instance)
        certificate = load_json(args.certificate)
        status = check_certificate(instance, certificate)
    except (OSError, ValueError) as error:
        parser.exit(1, f"rejected: {error}\n")
    print(json.dumps({"valid": True, "status": status}))


if __name__ == "__main__":
    main()

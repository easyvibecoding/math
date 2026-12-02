#!/usr/bin/env python3
"""Exact scalar range of a width-two rational ReLU network on [0, 1]."""

import argparse
import json
from fractions import Fraction
from itertools import groupby
from pathlib import Path
from typing import Iterable

Point = tuple[Fraction, Fraction]
Segment = tuple[Point, Point]
Row = tuple[Fraction, Fraction, Fraction]
Layer = tuple[Row, Row]
Line = tuple[int, Fraction, Fraction]

ZERO, ONE = Fraction(0), Fraction(1)


def affine(row: Row, point: Point) -> Fraction:
    a, b, c = row
    x, y = point
    return a * x + b * y + c


def clip_segment(segment: Segment, layer: Layer) -> list[Segment]:
    """Split a segment at each preactivation zero and map each part exactly."""
    start, end = segment
    first = tuple(affine(row, start) for row in layer)
    last = tuple(affine(row, end) for row in layer)
    cuts = {ZERO, ONE}
    for left, right in zip(first, last):
        if left * right < 0:
            cuts.add(left / (left - right))

    points = [
        tuple(max(ZERO, left + t * (right - left)) for left, right in zip(first, last))
        for t in sorted(cuts)
    ]
    return list(zip(points, points[1:]))


def carrier(start: Point, end: Point) -> Line:
    x, y = start
    u, v = end
    if x == u:
        return 1, x, ZERO
    slope = (v - y) / (u - x)
    return 0, slope, y - slope * x


def merge_segments(pieces: Iterable[Segment]) -> list[Segment]:
    """Merge intersecting collinear intervals of a nonempty connected union."""
    keyed = []
    single_point = None
    distinct_points = False
    for start, end in pieces:
        if start == end:
            if single_point is None:
                single_point = start
            elif start != single_point:
                distinct_points = True
        else:
            left, right = sorted((start, end))
            keyed.append((carrier(left, right), left, right))

    if not keyed:
        if single_point is None or distinct_points:
            raise ValueError("expected a nonempty connected union of segments")
        return [(single_point, single_point)]

    # Every singleton in a connected finite union with a segment is already
    # covered by a nondegenerate segment. Lexicographic order is monotone on
    # each fixed carrier, including a vertical carrier.
    merged = []
    for _, intervals in groupby(sorted(keyed), key=lambda piece: piece[0]):
        _, start, end = next(intervals)
        for _, next_start, next_end in intervals:
            if next_start <= end:
                end = max(end, next_end)
            else:
                merged.append((start, end))
                start, end = next_start, next_end
        merged.append((start, end))
    return merged


def reachable(initial: Segment, layers: Iterable[Layer]) -> Iterable[list[Segment]]:
    """Yield the exact normalized image of [0, 1] after each layer."""
    pieces = [tuple(sorted(initial))]
    yield pieces
    for layer in layers:
        pieces = merge_segments(
            part for segment in pieces for part in clip_segment(segment, layer)
        )
        yield pieces


def scalar_range(pieces: Iterable[Segment], output: Row) -> tuple[Fraction, Fraction]:
    values = [affine(output, point) for segment in pieces for point in segment]
    return min(values), max(values)


def rational_row(values: list, width: int) -> tuple[Fraction, ...]:
    if len(values) != width or any(type(v) not in (int, str) for v in values):
        raise ValueError(f"expected {width} integers or rational strings")
    return tuple(Fraction(v) for v in values)


def parse_network(spec: dict) -> tuple[Segment, list[Layer], Row]:
    input_rows = spec.get("input_affine", [[1, 0], [0, 0]])
    if len(input_rows) != 2:
        raise ValueError("input_affine must have two rows [slope, intercept]")
    p, q = (rational_row(row, 2) for row in input_rows)
    initial = ((p[1], q[1]), (p[0] + p[1], q[0] + q[1]))
    layers = []
    for layer in spec["hidden"]:
        if len(layer) != 2:
            raise ValueError("each hidden layer must have exactly two rows")
        a, b = (rational_row(row, 3) for row in layer)
        layers.append((a, b))
    return initial, layers, rational_row(spec["output"], 3)


def analyze(spec: dict) -> dict:
    initial, layers, output = parse_network(spec)
    counts = []
    for pieces in reachable(initial, layers):
        counts.append(len(pieces))
    minimum, maximum = scalar_range(pieces, output)
    return {
        "minimum": str(minimum),
        "maximum": str(maximum),
        "zero_exists": minimum <= ZERO <= maximum,
        "segments_after_each_layer": counts,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("network", type=Path, help="JSON network with rational coefficients")
    args = parser.parse_args()
    print(json.dumps(analyze(json.loads(args.network.read_text())), indent=2))


if __name__ == "__main__":
    main()

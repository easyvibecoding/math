"""Exact width-two reachability and witness pullback from one initial segment."""

from collections.abc import Iterable, Sequence
from fractions import Fraction

from verify import ONE, ZERO, Layer, Point, Row, Segment, reachable


def _segment_witness(segment: Segment, constraints: Sequence[Row]) -> Point | None:
    """Find a point on one segment satisfying all closed half-plane constraints."""
    (x, y), (u, v) = segment
    dx, dy = u - x, v - y
    left, right = ZERO, ONE
    for a, b, rhs in constraints:
        slack = rhs - a * x - b * y
        slope = a * dx + b * dy
        if slope > 0:
            right = min(right, slack / slope)
        elif slope < 0:
            left = max(left, slack / slope)
        elif slack < 0:
            return None
        if left > right:
            return None
    return x + left * dx, y + left * dy


def _preimage_constraints(layer: Layer, image: Point) -> list[Row]:
    """Describe the inputs whose ReLU image is this nonnegative point."""
    constraints = []
    for (a, b, bias), value in zip(layer, image, strict=True):
        if value == 0:
            constraints.append((a, b, -bias))
        else:
            constraints.extend(((a, b, value - bias), (-a, -b, bias - value)))
    return constraints


def search_suffix(
    initial: Segment,
    layers: Iterable[Layer],
    target: Sequence[Row],
) -> tuple[Point | None, tuple[int, ...]]:
    """Return an initial point reaching the target, and exact piece counts.

    A row (a, b, rhs) means a*x + b*y <= rhs. Store the normalized reachable
    sets and pull back through them by closed linear inequalities. This
    reconstructs witnesses even when normalization merges segments with
    different parents.
    """
    start, end = initial
    initial = (
        (Fraction(start[0]), Fraction(start[1])),
        (Fraction(end[0]), Fraction(end[1])),
    )
    layers = tuple(layers)
    history = list(reachable(initial, layers))
    counts = tuple(map(len, history))
    for segment in history[-1]:
        point = _segment_witness(segment, target)
        if point is not None:
            break
    else:
        return None, counts

    for before, layer in zip(reversed(history[:-1]), reversed(layers), strict=True):
        constraints = _preimage_constraints(layer, point)
        for segment in before:
            parent = _segment_witness(segment, constraints)
            if parent is not None:
                point = parent
                break
        else:
            raise RuntimeError("reachable point has no preimage in the preceding layer")
    return point, counts

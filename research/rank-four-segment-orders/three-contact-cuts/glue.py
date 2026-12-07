"""Rational construction for compatible cuts with at most three contacts."""

from fractions import Fraction as F
from itertools import combinations, product


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(t, a):
    return tuple(t * x for x in a)


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def at(line, t):
    anchor, direction = line
    return add(anchor, scale(t, direction))


def parameter(line, point):
    anchor, direction = line
    coordinate = 0 if direction[0] else 1
    return F(point[coordinate] - anchor[coordinate]) / direction[coordinate]


def contact(left, right):
    """Return parameters on the two lines at their unique intersection."""
    q, d = left
    r, e = right
    delta = subtract(r, q)
    denominator = det(d, e)
    return F(det(delta, e)) / denominator, F(det(delta, d)) / denominator


def all_transverse(layout):
    return all(det(left[1], right[1]) for left, right in combinations(layout, 2))


def generic(layout):
    lines = list(layout)
    if not all_transverse(lines):
        return False
    crossings = [set() for _ in lines]
    for first, second in combinations(range(len(lines)), 2):
        a, b = contact(lines[first], lines[second])
        if a in crossings[first] or b in crossings[second]:
            return False
        crossings[first].add(a)
        crossings[second].add(b)
    return True


def inside(value, window):
    low, high = window
    return (low is None or low < value) and (high is None or value < high)


def grid(window, count):
    low, high = window
    if low is None:
        low = -1 if high is None else high - count - 1
    if high is None:
        high = low + count + 1
    if low >= high:
        raise ValueError("contact windows must be nonempty and open")
    return [low + F(k, count + 1) * (high - low) for k in range(1, count + 1)]


def points_grid(lines, windows, count):
    choices = [[at(line, t) for t in grid(window, count)]
               for line, window in zip(lines, windows)]
    yield from product(*choices)


def area(points):
    a, b, c = points
    return det(subtract(b, a), subtract(c, a))


def affine_transport(source, target):
    q0, q1, q2 = source
    p0, p1, p2 = target
    u, v = subtract(q1, q0), subtract(q2, q0)
    e, f = subtract(p1, p0), subtract(p2, p0)
    denominator = det(u, v)

    def linear(vector):
        first = F(det(vector, v)) / denominator
        second = F(det(u, vector)) / denominator
        return add(scale(first, e), scale(second, f))

    def transport(line):
        anchor, direction = line
        return add(p0, linear(subtract(anchor, q0))), linear(direction)

    return transport


def helper_support(existing):
    """A proof auxiliary for padding a cut of size one or two."""
    slope = 0
    while any(det(direction, (1, slope)) == 0 for _, direction in existing):
        slope += 1
    intercept = 0
    direction = (1, slope)
    while any(det(subtract(at(a, contact(a, b)[0]), (0, intercept)), direction) == 0
              for a, b in combinations(existing, 2)):
        intercept += 1
    return (0, intercept), direction


def match_open_windows(left, right, contacts):
    """Join rational line layouts along simple prescribed cross contacts.

    A contact is (left key, right key, left open window, right open window).
    Windows use affine parameters in the corresponding input line charts.
    Only the right arrangement moves, globally by one affine map.
    """
    left, right, contacts = dict(left), dict(right), tuple(contacts)
    if left.keys() & right.keys():
        raise ValueError("piece support labels must be disjoint")
    if len(contacts) > 3 or len({(a, b) for a, b, _, _ in contacts}) != len(contacts):
        raise ValueError("require at most three distinct contacts")
    if len(contacts) == 3 and (len({a for a, _, _, _ in contacts}) == 1
                               or len({b for _, b, _, _ in contacts}) == 1):
        raise ValueError("three contacts on one support form the excluded star case")
    if not generic(left.values()) or not generic(right.values()):
        raise ValueError("each input piece must be generic")

    left_lines = [left[a] for a, _, _, _ in contacts]
    right_lines = [right[b] for _, b, _, _ in contacts]
    left_windows = [c for _, _, c, _ in contacts]
    right_windows = [d for _, _, _, d in contacts]
    for lines, windows, piece in ((left_lines, left_windows, left),
                                  (right_lines, right_windows, right)):
        auxiliaries = []
        while len(lines) < 3:
            auxiliary = helper_support([*piece.values(), *auxiliaries])
            auxiliaries.append(auxiliary)
            lines.append(auxiliary)
            windows.append((-1, 1))

    # The non-collinearity polynomial has degree two. At most six linear
    # factors exclude points on another selected right support.
    q = next(points for points in points_grid(right_lines, right_windows, 9)
             if area(points) and all(
                 det(subtract(points[j], right_lines[i][0]), right_lines[i][1])
                 for i in range(3) for j in range(3)
                 if right_lines[i] != right_lines[j]))
    # One degree-two area condition and three linear nonparallel conditions.
    for points in points_grid(left_lines, left_windows, 6):
        if not area(points):
            continue
        transform = affine_transport(q, points)
        if all(det(a[1], transform(b)[1]) for a, b in zip(left_lines, right_lines)):
            candidate = {key: transform(line) for key, line in right.items()}
            break
    else:
        raise AssertionError("three-contact alignment grid exhausted")

    def matches(moving):
        for a, b, lhs, rhs in contacts:
            try:
                s, t = contact(left[a], moving[b])
            except ZeroDivisionError:
                return False
            if not inside(s, lhs) or not inside(t, rhs):
                return False
        return True

    return generic_join(left, candidate, matches)


def generic_join(left, candidate, matches):
    """Move the second part slightly, preserving an open feasibility check."""
    assert matches(candidate)
    if generic([*left.values(), *candidate.values()]):
        return {**left, **candidate}

    # Rotate by the rational linear map I+tJ. The first limit is candidate.
    if not all_transverse([*left.values(), *candidate.values()]):
        t = F(1, 16)
        while True:
            def rotate(point):
                x, y = point
                return x - t * y, y + t * x

            rotated = {key: (rotate(q0), rotate(d0))
                       for key, (q0, d0) in candidate.items()}
            if all_transverse([*left.values(), *rotated.values()]) and matches(rotated):
                candidate = rotated
                break
            t /= 2

    # With directions fixed, mixed triple concurrence excludes a line of
    # translations. The rational parabola is contained in none of these.
    t = F(1, 16)
    while True:
        moved = {key: (add(anchor, (t, t*t)), direction)
                 for key, (anchor, direction) in candidate.items()}
        result = {**left, **moved}
        if matches(moved) and generic(result.values()):
            return result
        t /= 2

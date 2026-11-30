"""Construct finite prefixes of the degree-five orthogonality graph over Q."""

from collections import Counter
from itertools import combinations, count
import json
from math import gcd
from functools import reduce


INCIDENCES = {
    "oe": "oeixb",
    "on": "onjv",
    "en": "endz",
    "in": "iny",
    "ij": "ijd",
    "xd": "xdv",
    "jx": "jxz",
    "ve": "vey",
    "yz": "yzb",
}
PORT_IN = "oeix"
PORT_OUT = "oeib"
ZERO = (0, 0, 0)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def add(u, v):
    return tuple(a + b for a, b in zip(u, v, strict=True))


def scale(s, v):
    return tuple(s * x for x in v)


def cross(u, v):
    return tuple(u[i] * v[j] - u[j] * v[i] for i, j in ((1, 2), (2, 0), (0, 1)))


def direction(v):
    divisor = reduce(gcd, v)
    assert divisor != 0
    if next(x for x in v if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in v)


def avoid(normals):
    normals = set(map(direction, normals))
    for t in count(0):
        u = (1, t, t * t)
        if all(dot(u, v) != 0 for v in normals):
            return u


def tile(s):
    points = {
        "o": (0, 0, 1), "e": (1, 0, 0), "n": (0, 1, 0),
        "i": (1, 0, 1), "j": (0, 1, 1), "d": (1, -1, 0),
        "x": (s, 0, 1), "v": (0, s, 1), "y": (1, s, 1),
        "z": (s, -1, 0), "b": (1 + s * s, 0, 1),
    }
    lines = {name: cross(*[points[p] for p in labels[:2]])
             for name, labels in INCIDENCES.items()}
    return points, lines


def change_point(x, c, b, s):
    return direction(add(x, scale(s * dot(b, x), c)))


def change_normal(n, c, b, s):
    return direction(add(scale(1 + s * dot(b, c), n), scale(-s * dot(c, n), b)))


def choose_change(points, lines, new_points, new_lines):
    old_pts = list(points.values())
    new_pts = list(new_points.values())
    normals = [*lines.values(), *new_lines.values()]
    normals += [cross(p, q) for p in old_pts for q in new_pts if cross(p, q) != ZERO]
    c = avoid(normals)
    b = avoid([*old_pts, *new_pts])
    # Each mixed point-line requirement excludes at most one parameter.
    # Excluding zero also separates any aligned points that originally coincided.
    for s in count(1):
        if 1 + s * dot(b, c) == 0:
            continue
        pts = {k: change_point(p, c, b, s) for k, p in new_points.items()}
        lns = {k: change_normal(n, c, b, s) for k, n in new_lines.items()}
        if (all(dot(p, n) != 0 for p in pts.values() for n in lines.values())
                and all(dot(p, n) != 0 for p in points.values() for n in lns.values())):
            return c, b, s, pts, lns


def exact_incidence(points, lines, edges):
    assert len(set(map(direction, points.values()))) == len(points)
    assert len(set(map(direction, lines.values()))) == len(lines)
    assert edges == {(pk, lk) for pk, p in points.items()
                     for lk, n in lines.items() if dot(p, n) == 0}


def faithful(points, lines, edges):
    for t in count(0):
        u, v = (1, t, t * t), (-t - t**4, 1, t * t)
        if all(dot(v, p) for p in points.values()) and all(dot(u, n) for n in lines.values()):
            break
    assert dot(u, v) == 0
    for s in count(1):
        moved_points = {("point", k): change_point(p, u, v, s) for k, p in points.items()}
        moved_lines = {("line", k): change_normal(n, u, v, s) for k, n in lines.items()}
        rays = moved_points | moved_lines
        if len(set(rays.values())) != len(rays):
            continue
        orthogonal = {frozenset((a, b)) for a, b in combinations(rays, 2)
                      if dot(rays[a], rays[b]) == 0}
        expected = {frozenset((("point", p), ("line", n))) for p, n in edges}
        if orthogonal == expected:
            return t, s


def verify_chain(length):
    values = [2]
    for _ in range(length):
        values.append(values[-1] ** 2 + 1)
    values.reverse()

    points, lines, edges = {}, {}, set()
    charts = []
    changes = []
    for j in range(length):
        base_points, base_lines = tile(values[j + 1])
        new_points = {(j, k): direction(p) for k, p in base_points.items()}
        new_lines = {(j, k): direction(n) for k, n in base_lines.items()}
        for c, b, s in charts:
            new_points = {k: change_point(p, c, b, s) for k, p in new_points.items()}
            new_lines = {k: change_normal(n, c, b, s) for k, n in new_lines.items()}

        if j:
            for p, q in zip(PORT_IN, PORT_OUT, strict=True):
                assert points[(j - 1, p)] == new_points[(j, q)]
            c, b, s, new_points, new_lines = choose_change(points, lines, new_points, new_lines)
            center = ("center", j - 1)
            points[center] = direction(c)
            for p, q in zip(PORT_IN, PORT_OUT, strict=True):
                source = (j - 1, p)
                connector = ("connector", j - 1, p)
                lines[connector] = direction(cross(c, points[source]))
                assert dot(lines[connector], new_points[(j, q)]) == 0
                edges.update((key, connector) for key in (source, (j, q), center))
            charts.append((c, b, s))
            changes.append(s)

        points.update(new_points)
        lines.update(new_lines)
        edges.update(((j, p), (j, l)) for l, labels in INCIDENCES.items() for p in labels)

    exact_incidence(points, lines, edges)
    point_degree = Counter(p for p, _ in edges)
    line_degree = Counter(l for _, l in edges)
    max_degree = max(*point_degree.values(), *line_degree.values())
    assert max_degree <= 5
    t, s = faithful(points, lines, edges)
    return {
        "blocks": length,
        "vertices": len(points) + len(lines),
        "edges": len(edges),
        "maximum_degree": max_degree,
        "central_collineation_parameters": changes,
        "faithful_shear": [t, s],
    }


if __name__ == "__main__":
    print(json.dumps({"prefixes": [verify_chain(n) for n in (1, 2, 4, 7, 12)]}, indent=2))

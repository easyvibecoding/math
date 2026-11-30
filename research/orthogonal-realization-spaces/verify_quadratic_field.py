"""Build and check the incidence graph over Z[sqrt(2)] with integer arithmetic."""

import json
from itertools import combinations, product

ZERO = (0, 0)
ROOT = (0, 1)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def negate(a):
    return -a[0], -a[1]


def multiply(a, b):
    return a[0] * b[0] + 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def scalar(value):
    return value if isinstance(value, tuple) else (value, 0)


def vector(*coordinates):
    return tuple(map(scalar, coordinates))


def dot(u, v):
    total = ZERO
    for a, b in zip(u, v, strict=True):
        total = add(total, multiply(a, b))
    return total


def cross(u, v):
    return tuple(add(multiply(u[i], v[j]), negate(multiply(u[j], v[i])))
                 for i, j in ((1, 2), (2, 0), (0, 1)))


def parallel(u, v):
    return all(a == ZERO for a in cross(u, v))


POINTS = {
    "O": vector(0, 0, 1),
    "E": vector(1, 0, 0),
    "N": vector(0, 1, 0),
    "T": vector(1, 1, 1),
    "I": vector(1, 0, 1),
    "J": vector(0, 1, 1),
    "D": vector(1, -1, 0),
    "B": vector(2, 0, 1),
    "X": vector(ROOT, 0, 1),
    "Y": vector(0, ROOT, 1),
    "Z": vector(ROOT, -1, 0),
}


def incidence_lines():
    lines = {}
    for a, b in combinations(POINTS, 2):
        normal = cross(POINTS[a], POINTS[b])
        assert any(a != ZERO for a in normal)
        labels = tuple(p for p, point in POINTS.items() if dot(point, normal) == ZERO)
        lines.setdefault(labels, normal)
    return lines


def shear(x, u, v, s):
    factor = multiply(scalar(s), dot(v, x))
    return tuple(add(a, multiply(factor, b)) for a, b in zip(x, u, strict=True))


def check_embedding(points, normals):
    all_vertices = [*points.values(), *normals.values()]
    return (
        all(any(a != ZERO for a in v) for v in all_vertices)
        and all(not parallel(v, w) for v, w in combinations(all_vertices, 2))
        and all((dot(p, n) == ZERO) == (name in line)
                for (name, p), (line, n) in product(points.items(), normals.items()))
        and all(dot(v, w) != ZERO for family in (points, normals)
                for v, w in combinations(family.values(), 2))
    )


def main():
    lines = incidence_lines()
    assert all(len(set(a) & set(b)) <= 1 for a, b in combinations(lines, 2))
    assert all(sum(a in line and b in line for line in lines) == 1
               for a, b in combinations(POINTS, 2))
    # The lines force the frame, then 2, the auxiliary coordinates, and x² = 2.
    construction = ("OEI", "TNI", "ONJ", "TEJ", "IJD", "END", "OEB",
                    "TDB", "OEX", "ONY", "XDY", "ENZ", "JXZ", "YZB")
    selected = {line: normal for line, normal in lines.items()
                if any(set(triple) <= set(line) for triple in construction)}
    assert all(any(set(triple) <= set(line) for line in selected) for triple in construction)
    assert len(selected) == 10
    assert sum(map(len, selected)) == 34

    reached = {"O"}
    for _ in POINTS:
        reached.update(p for line in selected if reached.intersection(line) for p in line)
    assert reached == set(POINTS)
    assert all(len(set(a) & set(b)) <= 1 for a, b in combinations(selected, 2))
    frame = ("O", "E", "N", "T")
    assert all(dot(POINTS[c], cross(POINTS[a], POINTS[b])) != ZERO
               for a, b, c in combinations(frame, 3))

    t, s = 2, 1
    u = vector(1, t, t**2)
    v = vector(-t - t**4, 1, t**2)
    assert dot(u, v) == ZERO
    minus_v = tuple(map(negate, v))
    points = {name: shear(x, u, v, s) for name, x in POINTS.items()}
    normals = {line: shear(n, minus_v, u, s) for line, n in selected.items()}
    assert check_embedding(points, normals)
    print(json.dumps({
        "quadratic_ring": "Z[sqrt(2)]",
        "point_labels": list(POINTS),
        "lines": list(selected),
        "vertices": len(POINTS) + len(selected),
        "edges": sum(map(len, selected)),
        "connected": True,
        "bipartite": True,
        "four_cycle_free": True,
        "arithmetic_collinearities_checked": len(construction),
        "shear": {"t": t, "s": s},
        "faithful_embedding_verified": True,
    }, indent=2))


if __name__ == "__main__":
    main()

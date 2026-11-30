"""Exact incidence and Hermitian checks in Z[sqrt(-3)]."""

from itertools import combinations, product
import json

ZERO = (0, 0)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[0], -a[1]


def star(a):
    return a[0], -a[1]


def mul(a, b):
    return a[0] * b[0] - 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def vector(*coordinates):
    return tuple(x if isinstance(x, tuple) else (x, 0) for x in coordinates)


def dot(a, b):
    result = ZERO
    for x, y in zip(a, b, strict=True):
        result = add(result, mul(x, y))
    return result


def cross(a, b):
    return tuple(add(mul(a[i], b[j]), neg(mul(a[j], b[i]))) for i, j in ((1, 2), (2, 0), (0, 1)))


def sheared(a, u, v, s):
    scalar = mul((s, 0), dot(v, a))
    return tuple(add(x, mul(scalar, y)) for x, y in zip(a, u, strict=True))


MACLANE_POINTS = {
    "E": vector(1, 0, 0),
    "O": vector(0, 0, 1),
    "P": vector((1, -1), 2, 2),
    "I": vector(1, 0, 1),
    "Q": vector(2, (1, 1), 2),
    "D": vector(2, (-1, 1), 0),
    "N": vector(0, 1, 0),
    "J": vector(0, 1, 1),
}
MACLANE_LINES = ("EOI", "EPJ", "EDN", "OPQ", "ONJ", "PID", "IQN", "QDJ")

FANO_POINTS = {
    "E": vector(1, 0, 0),
    "O": vector(0, 0, 1),
    "N": vector(0, 1, 0),
    "T": vector(1, 1, 1),
    "I": vector(1, 0, 1),
    "J": vector(0, 1, 1),
    "D": vector(1, 1, 0),
}
FANO_OPEN_LINES = ("EOI", "ONJ", "END", "ETJ", "NTI", "OTD", "IJ")


def faithful(points, lines, t, s):
    normals = {line: cross(*(points[p] for p in line[:2])) for line in lines}
    for point, line in product(points, lines):
        assert (dot(points[point], normals[line]) == ZERO) == (point in line)
    u = vector(1, t, t * t)
    v = vector(-t - t**4, 1, t * t)
    assert dot(u, v) == ZERO
    rows = {("point", label): sheared(a, u, v, s) for label, a in points.items()}
    for line, a in normals.items():
        rows["line", line] = tuple(map(star, sheared(a, tuple(map(neg, v)), u, s)))
    for (first, p), (second, q) in combinations(rows.items(), 2):
        assert any(x != ZERO for x in cross(p, q))
        require_orthogonal = first[0] == "point" and second[0] == "line" and first[1] in second[1]
        assert (dot(tuple(map(star, p)), q) == ZERO) == require_orthogonal
    return [{"part": part, "label": label, "coordinates": row} for (part, label), row in rows.items()]


def graph_properties(points, lines):
    assert all(len(set(a) & set(b)) <= 1 for a, b in combinations(lines, 2))
    reached = {points[0]}
    for _ in points:
        for line in lines:
            if reached.intersection(line):
                reached.update(line)
    assert reached == set(points)
    return {"vertices": len(points) + len(lines), "edges": sum(map(len, lines)),
            "connected": True, "four_cycle_free": True}


def fano_chain(bits):
    points = [(i, p) for i in range(len(bits)) for p in FANO_POINTS]
    lines = []
    for i, closed in enumerate(bits):
        local = (*FANO_OPEN_LINES[:-1], "IJD" if closed else "IJ")
        lines.extend(tuple((i, p) for p in line) for line in local)
        if i:
            lines.append(((i - 1, "E"), (i, "O")))
    return points, lines


def main():
    mk = graph_properties(list(MACLANE_POINTS), MACLANE_LINES)
    mk["neighbourhoods"] = MACLANE_LINES
    mk["hermitian_witness"] = faithful(MACLANE_POINTS, MACLANE_LINES, 2, 1)
    for p, line in product(MACLANE_POINTS, MACLANE_LINES):
        if p not in line:
            assert any(q in line and p in other and q in other for other in MACLANE_LINES for q in other)

    op = graph_properties(list(FANO_POINTS), FANO_OPEN_LINES)
    op["neighbourhoods"] = FANO_OPEN_LINES
    op["witness"] = faithful(FANO_POINTS, FANO_OPEN_LINES, 2, 1)
    checked = 0
    for n in range(1, 5):
        for bits in product((0, 1), repeat=n):
            points, lines = fano_chain(bits)
            props = graph_properties(points, lines)
            assert props["vertices"] == 15 * n - 1
            assert props["edges"] == 22 * n - 2 + sum(bits)
            assert max(sum(p in line for line in lines) for p in points) <= 4
            checked += 1
    print(json.dumps({"ring": "Z[sqrt(-3)]", "maclane": mk, "fano_open": op,
                      "chain_graphs_checked": checked}, indent=2))


if __name__ == "__main__":
    main()

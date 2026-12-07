"""Exact rational feasibility for inserting one line into fixed geometry."""

from fractions import Fraction as F
from itertools import combinations, product


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sign(x):
    return (x > 0) - (x < 0)


def sub(p, q):
    return tuple(x - y for x, y in zip(p, q))


def at(q, d, t):
    return tuple(x + t * y for x, y in zip(q, d))


def param(line, p):
    q, d = line
    k = 0 if d[0] else 1
    return (p[k] - q[k]) / d[k]


def intersection(line, other):
    q, d = line
    r, e = other
    t = F(det((r[0] - q[0], r[1] - q[1]), e)) / det(d, e)
    return tuple(x + t * y for x, y in zip(q, d))


def strict_witness(rows, n):
    """Homogeneous strict inequalities, exact Fourier–Motzkin elimination.

    Each row requires dot(row, x) > 0. Restore one rational solution if
    feasible. The inputs here have just three variables.
    """
    def normalize(row):
        scale = next((abs(a) for a in row if a), None)
        return tuple(a / scale for a in row) if scale else row

    rows = {normalize(tuple(map(F, row))) for row in rows}
    if (0,) * n in rows:
        return None
    if not rows:
        return (F(0),) * n
    def crossings(k):
        return sum(row[k] > 0 for row in rows) * sum(row[k] < 0 for row in rows)

    k = min(range(n), key=crossings)
    pos, neg = [], []
    projected = set()
    for row in rows:
        coeff, rest = row[k], row[:k] + row[k + 1:]
        if coeff == 0:
            projected.add(rest)
        else:
            (pos if coeff > 0 else neg).append(tuple(a / abs(coeff) for a in rest))
    for p, m in product(pos, neg):
        projected.add(tuple(a + b for a, b in zip(p, m)))
    partial = strict_witness(projected, n - 1)
    if partial is None:
        return None
    lo = max((-dot(row, partial) for row in pos), default=None)
    hi = min((dot(row, partial) for row in neg), default=None)
    if lo is None:
        x = F(0) if hi is None else hi - 1
    else:
        x = lo + 1 if hi is None else (lo + hi) / 2
    point = partial[:k] + (x,) + partial[k:]
    assert all(dot(row, point) > 0 for row in rows)
    return point


def forms(lines, endpoint_signs, before, sigma):
    """Linear forms whose signs specify an insertion in one direction chamber.

    W=(a,b,c) is oriented by direction (-b,a). A pair (i,j) in before
    requires the marked crossing on line i to precede the one on line j.
    """
    rows = [(s * d[0], s * d[1], 0) for s, (_, d) in zip(sigma, lines)]
    for i, e in endpoint_signs.items():
        q, _ = lines[i]
        m = -e * sigma[i]
        rows.append((m * q[0], m * q[1], m))
    for i, j in before:
        p = intersection(lines[i], lines[j])
        m = -sign(det(lines[i][1], lines[j][1])) * sigma[i] * sigma[j]
        rows.append((m * p[0], m * p[1], m))
    return rows


def insert_line(lines, endpoint_signs, orders, ambient=None):
    """Return a rational W, or None if every permitted chamber is empty.

    'orders' is a collection of alternative conjunctions. The optional
    ambient is the whole fixed arrangement, including the marked supports.
    Nonparallelism and nonconcurrence with unmarked lines are generic.
    """
    lines = list(lines)
    ambient = lines if ambient is None else list(ambient)
    avoid = [(d[0], d[1], 0) for _, d in ambient]
    avoid += [(*intersection(a, b), 1) for a, b in combinations(ambient, 2)]
    for before, sigma in product(orders, product((-1, 1), repeat=len(lines))):
        rows = forms(lines, endpoint_signs, before, sigma)
        witness = strict_witness(rows, 3)
        if witness is None:
            continue
        e = F(1, 2)
        while True:
            a, b, c = (x + e ** j for j, x in enumerate(witness, 1))
            w = a, b, c
            if ((a or b) and all(dot(row, w) > 0 for row in rows)
                    and all(dot(row, w) != 0 for row in avoid)):
                return w
            e /= 2
    return None


def meeting_parameters(lines, w):
    a, b, c = w
    d_w = -b, a
    q_w = (-c / a, F(0)) if a else (F(0), -c / b)
    positions = []
    for line in lines:
        point = intersection(line, (q_w, d_w))
        parameters = tuple((point[k] - q[k]) / d[k]
                           for q, d in (line, (q_w, d_w))
                           for k in [0 if d[0] else 1])
        positions.append(parameters)
    return positions


def triangle(u, v, s):
    return [((u, 0), (1, 0)), ((0, v), (0, 1)), ((-s, 1 + s), (1, -1))]


def triangle_probe(u, v, s):
    lines = triangle(u, v, s)
    wanted = {0: -1, 1: 1, 2: -1}
    not_middle = [[(2, 0), (2, 1)], [(0, 2), (1, 2)]]
    w = insert_line(lines, wanted, not_middle)
    if w is not None:
        params = meeting_parameters(lines, w)
        assert all(sign(params[i][0]) == wanted[i] for i in wanted)
        assert any(all(params[i][1] < params[j][1] for i, j in b)
                   for b in not_middle)
    return w

"""Exact arithmetic checks for the three sparse-realization manuscripts."""

from fractions import Fraction as Q
from itertools import combinations, product
import json
import random

from rational_planar_gram import cycle_accepts, verify_planar_gram
from verify_intervention_rank import inverse, rank
from verify_sparse_edits import dot, solve, unit


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def times(c, x):
    return tuple(c * a for a in x)


def voltage(baseline, updates, source, edits):
    order = len(source)
    system = inverse([
        [baseline[i][j] + sum(
            z * updates[k][i][j] for k, z in edits
        ) for j in range(order)]
        for i in range(order)
    ])
    return dot(source, [dot(row, source) for row in system])


def outer(x, y):
    return [[a * b for b in y] for a in x]


def identity(n):
    return [unit(n, i) for i in range(n)]


def hidden_checks():
    h, e1, e2, e3, e4 = identity(5)
    visible = [h, *(plus(plus(h, e3), times(scale, e)) for e in (e1, e2)
                   for scale in (Q(3, 5), Q(-3, 5)))]
    assert rank(visible) == 4
    hidden = plus(times(Q(3, 5), e3), times(Q(4, 5), e4))
    columns = visible + [hidden]
    reduced = [outer(w[:4], w[:4]) for w in visible]
    reduced.append([[Q(i == j and i in (1, 2)) for j in range(4)] for i in range(4)])
    queries = 0
    for i, j in combinations(range(6), 2):
        for s, t in product([Q(0), Q(1, 7), Q(3), Q(100)], repeat=2):
            edits = [(i, s), (j, t)]
            assert dot(h, solve(columns, h, edits)) == voltage(identity(4), reduced, h[:4], edits)
            queries += 1
    return {"visible_rank": 4, "hidden_projection_rank": 2, "rational_queries": queries}


def schlafli_factors():
    basis = identity(6)
    rows = [(Q(0), e) for e in basis]
    rows.extend((Q(2), tuple(x - 1 for x in e)) for e in basis)
    rows.extend((Q(1), times(-1, plus(x, y))) for x, y in combinations(basis, 2))
    right = [(-t, *p) for t, p in rows]
    left = [(t, *p) for t, p in rows]
    return left, right


def schlafli_checks():
    left, right = schlafli_factors()
    matrix = [[dot(x, y) for y in left] for x in right]
    assert rank(matrix) == 7
    assert all(sum(row) == -9 for row in matrix)
    port, *leaf_basis = identity(28)
    physical = [port, *(plus(port, times(-1, e)) for e in leaf_basis)]
    lifted_left = [unit(8, 0), *((Q(1), *row) for row in left)]
    lifted_right = [unit(8, 0), *((Q(1), *row) for row in right)]
    updates = [outer(x, y) for x, y in zip(lifted_left, lifted_right, strict=True)]
    for i, row in enumerate(matrix):
        assert row[i] == 1
        assert all(x in (0, -1) for j, x in enumerate(row) if i != j)
        assert sum((1 + x) / 2 for x in row) == 9
    supports = [(0, i + 1) for i in range(27)] + [
        (i + 1, j + 1) for i, j in combinations(range(27), 2) if matrix[i][j] == 0
    ]
    magnitudes = [(Q(1, 3), Q(2)), (Q(7), Q(11, 13))]
    for i, j in supports:
        for s, t in magnitudes:
            edits = [(i, s), (j, t)]
            assert dot(port, solve(physical, port, edits)) == voltage(
                identity(8), updates, unit(8, 0), edits
            )
    return {"labels": 27, "fitting_rank": 7, "witness_row_sum": 9, "allowed_pairs": len(supports),
            "rational_queries": len(supports) * len(magnitudes)}


def field_multiply(a, b, size, polynomial):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
        if a & size:
            a ^= polynomial
    return value


def field_vectors(size, polynomial, labels):
    degree = size.bit_length() - 1

    def mul(a, b):
        return field_multiply(a, b, size, polynomial)

    def character(a):
        trace = 0
        for _ in range(degree):
            trace ^= a
            a = mul(a, a)
        assert trace in (0, 1)
        return 1 - 2 * trace

    chars = [character(a) for a in range(size)]
    return {
        (a, b, c): tuple(chars[mul(mul(a, x), y) ^ mul(b, x) ^ mul(c, y)]
                         for x, y in product(range(size), repeat=2))
        for a, b, c in labels
    }


def phase_code_checks():
    seed = 40017
    randomizer = random.Random(seed)
    tests = []
    for size, polynomial, samples in [(4, 0b111, 64), (16, 0b10011, 128), (32, 0b100101, 96)]:
        labels = randomizer.sample(list(product(range(size), repeat=3)), samples)
        vectors = field_vectors(size, polynomial, labels)
        products = set()
        for x, y in combinations(labels, 2):
            correlation = dot(vectors[x], vectors[y])
            assert correlation == 0 if x[0] == y[0] else abs(correlation) == size
            products.add(correlation)
        assert products == {-size, 0, size}
        tests.append({"field_size": size, "vectors": samples, "tested_products": samples * (samples - 1) // 2})
    return {"seed": seed, "tests": tests, "certified_dimensions": [
        {"branches": q**3, "order": q**2 + 1, "worst_relative_error": str(Q(2, 3*q - 1))}
        for q in (8, 16, 32, 64, 128)
    ]}


def pair_error_checks():
    h, e1, e2 = identity(3)
    tested = 0
    for rho, extra in [(Q(0), Q(1)), (Q(1), Q(0)), (Q(-1), Q(0)),
                       (Q(3, 5), Q(4, 5)), (Q(-3, 5), Q(4, 5)),
                       (Q(4, 5), Q(3, 5)), (Q(-4, 5), Q(3, 5))]:
        w = [plus(h, e1), plus(h, plus(times(rho, e1), times(extra, e2)))]
        for s, t in product([Q(0), Q(1, 13), Q(7, 17), Q(1), Q(9), Q(10000)], repeat=2):
            p, q = s/(1+s), t/(1+t)
            combined = (1-rho*rho*p*q)/(1+p+q-(2*rho+rho*rho)*p*q)
            assert dot(h, solve(w, h, [(0, s), (1, t)])) == combined
            error = combined*(1+p+q)-1
            endpoint = 2*rho/(3+rho)
            assert min(0, endpoint) <= error <= max(0, endpoint)
            tested += 1
    return {"rational_queries": tested}


def physical_lift(gram):
    n = len(gram)
    odd = [[2 * value for value in row] for row in inverse(gram)]
    even = [[odd[i][i] - Q(1, 2) if i == j else -abs(odd[i][j])
             for j in range(n)] for i in range(n)]
    interior = [[(even[i % n][j % n] + (1 if i//n == j//n else -1) * odd[i % n][j % n]) / 2
                 for j in range(2*n)] for i in range(2*n)]
    coupling = [Q(1, 4)] * n + [Q(0)] * n
    network = [[1 + sum(coupling), *(-c for c in coupling)],
               *[[-c, *row] for c, row in zip(coupling, interior, strict=True)]]
    return network


def physical_check(lengths):
    angles = Q(1, 32*(1+sum(lengths)))
    cos = (1-angles*angles)/(1+angles*angles)
    sin = 2*angles/(1+angles*angles)
    sines = {1: sin, 2: 2*sin*cos}
    gram = [list(row) for row in identity(6)]
    for i, length in enumerate(lengths):
        gram[i][i+3] = gram[i+3][i] = sines[length]
    network = physical_lift(gram)
    n = len(gram)
    for i, row in enumerate(network):
        assert sum(row) > 0
        assert all(x <= 0 for j, x in enumerate(row) if j != i)
    assert all(network[i+1][n+i+1] == -Q(1, 4) for i in range(n))
    inv = inverse(network)
    for i in range(n):
        ai = inv[i+1][0] - inv[n+i+1][0]
        assert ai == inv[0][0] * sum(gram[i]) / 8 > 0
        for j in range(n):
            aj = inv[j+1][0] - inv[n+j+1][0]
            moment = inv[i+1][j+1] - inv[n+i+1][j+1] - inv[i+1][n+j+1] + inv[n+i+1][n+j+1]
            assert moment - ai*aj/inv[0][0] == gram[i][j]
    signed = [signs for signs in product([-1, 1], repeat=3) if dot(signs, lengths) == 0]
    if signed:
        planar = [(Q(1), Q(0)), (cos, sin), (2*cos*cos-1, 2*sin*cos)]
        for i, length in enumerate(lengths):
            u, v = planar[i], planar[(i+1) % 3]
            normal = (-v[1], v[0])
            assert abs(dot(u, normal)) == sines[length]
            assert dot(v, normal) == 0
    cycle_edges = [(i, i+3, gram[i][i+3]) for i in range(3)]
    cycle_edges += [((i+1) % 3, i+3, Q(0)) for i in range(3)]
    planar_signs = sum(verify_planar_gram([Q(1)]*6, cycle_edges, s)
                       for s in product([-1, 1], repeat=6))
    assert bool(planar_signs) == bool(signed)
    return {"editable_branches": n, "nodes": len(network), "cycle_lengths": lengths,
            "line_sign_certificates": len(signed), "planar_sign_certificates": planar_signs,
            "conditional_gram_entries_checked": n*n}


def rational_planar_checks():
    coordinates = [(3, 4), (2, -4), (5, 1), (-7, 11)]
    pairs = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
    edges = [(i, j, Q(dot(coordinates[i], coordinates[j]))) for i, j in pairs]
    diagonal = [Q(dot(x, x)) for x in coordinates]
    signs = tuple(1 if coordinates[i][0] * coordinates[j][1] >
                  coordinates[i][1] * coordinates[j][0] else -1 for i, j in pairs)
    assert verify_planar_gram(diagonal, edges, signs)
    assert not verify_planar_gram(diagonal, edges, (-signs[0], *signs[1:]))
    assert verify_planar_gram([0, 2], [(0, 1, 0)], [1])
    assert not verify_planar_gram([0, 2], [(0, 1, 1)], [1])
    # Radical classes 1, 2, 3, and 6 give dependent Galois characters.
    phases = [(Q(1), Q(r), 1) for r in (1, 2, 3, 6)]
    opposite = [(a, r * 4, -sign) for a, r, sign in phases]
    # Scaling each complete numerator by two leaves its phase unchanged.
    opposite = [(2*a, r, sign) for a, r, sign in opposite]
    assert cycle_accepts(phases + opposite)
    assert not cycle_accepts(phases + opposite + [(Q(-1), Q(0), 1)])
    assert not cycle_accepts([(Q(1), Q(1), 1)])
    assert cycle_accepts([(Q(0), Q(3), 1), (Q(0), Q(2), -1)])
    assert not cycle_accepts([(Q(0), Q(3), 1), (Q(0), Q(2), 1)])
    return {"exact_fixtures": 9, "unequal_diagonal_vertices": len(diagonal),
            "tested_dependent_radical_classes": 4}


if __name__ == "__main__":
    results = {
        "hidden_pair": hidden_checks(),
        "schlafli": schlafli_checks(),
        "finite_field_code": phase_code_checks(),
        "calibrated_pair": pair_error_checks(),
        "physical_order_three": [physical_check(case) for case in [(1, 1, 2), (1, 1, 1)]],
        "rational_planar_certificate": rational_planar_checks(),
    }
    print(json.dumps(results, indent=2))

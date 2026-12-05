"""Exact additive, cyclic and non-cubic controls for geometric configurations."""

from itertools import combinations, permutations, product
import json
from math import lcm

from verify_five_cut import null_basis, rank
from verify_open15 import BASIS, change_frame, cross, cyclic_configuration, dot, fano_hole, membership
from verify_six_cut import two_piece_fixture


def incidence_rows(points, lines, edges):
    return [tuple(int((p, l) in edges) for p in points) for l in lines]


def distinct_integer_kernel(rows):
    basis = list(null_basis(rows))
    if any(all(v[i] == v[j] for v in basis) for i, j in combinations(range(len(rows[0])), 2)):
        return None
    limit = len(rows[0]) * (len(rows[0]) - 1) // 2 * (len(basis) - 1)
    for t in range(limit + 1):
        labels = tuple(sum(v[i] * t**j for j, v in enumerate(basis)) for i in range(len(rows[0])))
        if len(set(labels)) == len(labels):
            denominator = lcm(*(v.denominator for v in labels))
            answer = tuple(int(denominator * v) for v in labels)
            assert all(dot(row, answer) == 0 for row in rows)
            return answer
    raise AssertionError("the union of difference-polynomial roots exceeded its bound")


def cremona_richmond():
    pairs = tuple(combinations(range(6), 2))
    matchings = sorted({
        tuple(sorted(tuple(sorted(pair)) for pair in zip(order[::2], order[1::2], strict=True)))
        for order in permutations(range(6))
    })
    edges = {(p, line) for line, matching in enumerate(matchings) for p in matching}
    rows = incidence_rows(pairs, range(len(matchings)), edges)
    assert len(rows) == len(pairs) == 15
    assert all(sum(row) == 3 for row in rows) and all(sum(col) == 3 for col in zip(*rows))
    parameters = tuple(3 * (2**i + 2**j) - 63 for i, j in pairs)
    assert len(set(parameters)) == len(pairs) and all(dot(row, parameters) == 0 for row in rows)
    assert distinct_integer_kernel(rows) is not None
    points = {p: (t, 1, t**3) for p, t in zip(pairs, parameters, strict=True)}
    normals = {l: cross(points[p], points[q]) for l, (p, q, _) in enumerate(matchings)}
    assert membership(points, normals, edges)
    return {"point_pairs": pairs, "parameters": parameters,
            "incidence_matrix_rank": rank(rows), "checked_incidences": len(edges)}


def no_cubic_example():
    A_p, A_l, _, _, _, joined, edges = two_piece_fixture()
    labels = sorted(joined)
    rows = incidence_rows(labels, labels, edges)
    combinations_of_rows = (
        ((0, 0), (1, 3), (0, -1, 0, 1, 1, 0, -1, 1, -1, 0)),
        ((0, 4), (1, 0), (1, 1, 0, -1, -1, 0, 1, -1, 0, 0)),
    )
    for left, right, coefficients in combinations_of_rows:
        assert tuple(dot(coefficients, column) for column in zip(*rows)) == tuple(
            int(p == left) - int(p == right) for p in labels)
    assert distinct_integer_kernel(rows) is None
    dual_collision = (-1, 0, 0, 0, 1, -1, 1, -1, 1, 0)
    assert tuple(dot(dual_collision, row) for row in rows) == tuple(
        int(l == (0, 1)) - int(l == (1, 2)) for l in labels)

    T = ((-3, -10, -2), (3, 0, 6), (9, 16, 2))
    assert dot(T[0], cross(T[1], T[2]))
    B_p, B_l = change_frame(A_p, A_l, BASIS, T)
    points = {(side, i): v for side, family in enumerate((A_p, B_p)) for i, v in family.items()}
    lines = {(side, i): v for side, family in enumerate((A_l, B_l)) for i, v in family.items()}
    assert membership(points, lines, edges)
    monomials = [(a, b, 3 - a - b) for a in range(4) for b in range(4 - a)]
    cubic_evaluation = [tuple(x**a * y**b * z**c for a, b, c in monomials)
                        for x, y, z in points.values()]
    assert rank(cubic_evaluation) == 10
    return {"point_order": labels, "rows": rows, "integer_projectivity_columns": T,
            "checked_incidences": len(edges), "sample_cubic_evaluation_rank": 10,
            "forced_equalities": combinations_of_rows,
            "dual_forced_equality": ((0, 1), (1, 2), dual_collision)}


def cyclic_nine():
    labels = (7, 22, 19, 25, 13, 10, 16, 4, 1)
    rows = incidence_rows(range(9), range(9), cyclic_configuration(9))
    assert len(set(labels)) == 9 and all(dot(row, labels) % 27 == 0 for row in rows)
    return {"modulus": 27, "labels": labels, "zero_line_sums": len(rows)}


def fano_group_only():
    labels, normals, hole = fano_hole()
    fano = hole | {(6, 7)}
    rows = incidence_rows(labels, normals, fano)
    colors = tuple(labels.values())
    assert len(set(colors)) == 7
    assert all(dot(row, axis) % 2 == 0 for row in rows for axis in zip(*colors))
    return {"group": "(Z/2Z)^3", "labels": colors, "zero_line_sums": len(rows)}


def fano_without_matching():
    graph = cyclic_configuration(7)
    remaining = graph - {(i, i) for i in range(7)}
    points = {i: (i, i*i, 1) for i in range(7)}
    lines = {i: cross(points[(i + 1) % 7], points[(i + 3) % 7]) for i in range(7)}
    assert membership(points, lines, remaining)
    # Walking from line to line via the remaining point adds two modulo seven.
    assert len({2*i % 7 for i in range(7)}) == 7
    return {"cycle_length": 14, "deleted_matching_size": 7, "exact_rational_polygon": True}


if __name__ == "__main__":
    print(json.dumps({
        "cuspidal_cremona_richmond": cremona_richmond(), "acnodal_cyclic_nine": cyclic_nine(),
        "realizable_off_every_cubic": no_cubic_example(),
        "nonrealizable_fano_with_injective_abelian_labels": fano_group_only(),
        "nonrealizable_fano_with_realizable_matching_complement": fano_without_matching(),
    }, indent=2, sort_keys=True))

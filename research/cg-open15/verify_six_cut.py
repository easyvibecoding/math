"""Check a sufficient six-contact certificate with exact rational arithmetic."""

from fractions import Fraction
from itertools import product
import json
from random import Random

from verify_four_cut import adjacency, cyclic_cut, has_four_cycle, pieces
from verify_five_cut import apply_matrix, columns, null_basis, rank, tensor_row
from verify_open15 import BASIS, ZERO, add, adjugate, cross, dot, line_basis, membership


def contact_rows(la, pb, lb, carriers):
    forward = [tensor_row(L, p) for L, p in zip(la, pb, strict=True)]
    backward = [tensor_row(N, p) for N, M in zip(carriers, lb, strict=True) for p in line_basis(M)]
    return forward + backward


def first_derivative_guards(T, dT, pa, la, pb, lb, forward=None, backward=None):
    """True if every mixed guard has a nonzero constant or linear term."""
    default_matching = {(i, i) for i in range(3)}
    forward = default_matching if forward is None else forward
    backward = default_matching if backward is None else backward
    point_jets = [(apply_matrix(T, p), apply_matrix(dT, p)) for p in pb]
    d_adj = tuple(add(cross(dT[j], T[k]), cross(T[j], dT[k]))
                  for j, k in ((1, 2), (2, 0), (0, 1)))
    line_jets = [(apply_matrix(adjugate(T), L), apply_matrix(d_adj, L)) for L in lb]
    return (
        all(cross(a, p) != ZERO or cross(a, dp) != ZERO for a, (p, dp) in product(pa, point_jets))
        and all(cross(L, n) != ZERO or cross(L, dn) != ZERO for L, (n, dn) in product(la, line_jets))
        and all(dot(L, p) or dot(L, dp)
                for (i, L), (j, (p, dp)) in product(enumerate(la), enumerate(point_jets))
                if (i, j) not in forward)
        and all(dot(a, n) or dot(a, dn)
                for (i, a), (j, (n, dn)) in product(enumerate(pa), enumerate(line_jets))
                if (i, j) not in backward)
    )


def limiting_certificate(pa, la, pb, lb, N3):
    N = cross(pa[0], pa[1])
    carriers = (N, N, N3)
    assert all(dot(a, c) == 0 and c != ZERO for a, c in zip(pa, carriers, strict=True))
    rows = contact_rows(la, pb, lb, carriers)
    if rank(rows) != 8:
        return None
    flat, = null_basis(rows)
    T = columns(flat)
    if rank(T) != 2:
        return None
    kernel, = null_basis(list(zip(*T, strict=True)))
    if any(dot(M, kernel) == 0 for M in lb[:2]):
        return None
    D1, D2 = [next(v for v in line_basis(p) if cross(v, N) != ZERO) for p in pa[:2]]
    tangent_rows = [row + (0, 0) for row in rows[:3]]
    for i, M in enumerate(lb):
        for row, p in zip(rows[3 + 2 * i:5 + 2 * i], line_basis(M), strict=True):
            image = apply_matrix(T, p)
            tangent_rows.append(row + (dot(D1, image) if i == 0 else 0,
                                       dot(D2, image) if i == 1 else 0))
    assert rank(tangent_rows) == 9
    derivative = next(v for v in null_basis(tangent_rows) if any(v[9:]))
    dT = columns(derivative[:9])
    assert dot(N, apply_matrix(dT, kernel))
    if not first_derivative_guards(T, dT, pa, la, pb, lb):
        return None
    return {
        "coefficient_rank": rank(rows), "rank_at_limit": rank(T),
        "augmented_jacobian_rank": rank(tangent_rows), "mixed_guards": 30,
        "limit_matrix_columns": [tuple(map(str, v)) for v in T],
        "tangent_matrix_columns": [tuple(map(str, v)) for v in dT],
        "pencil_velocity": tuple(map(str, derivative[9:])),
    }


def fixture():
    rng = Random(166)
    labels = range(3)
    port_points = dict(zip(labels, BASIS, strict=True))
    for _ in range(100):
        la = tuple(tuple(rng.randint(-5, 5) for _ in labels) for _ in labels)
        lb = tuple(tuple(rng.randint(-5, 5) for _ in labels) for _ in labels)
        if not all(membership(port_points, dict(zip(labels, family, strict=True)), set())
                   for family in (la, lb)):
            continue
        N3 = (2, 3, 0)
        result = limiting_certificate(BASIS, la, BASIS, lb, N3)
        if result is not None:
            return result | {"A_lines": la, "B_lines": lb, "third_carrier": N3, "seed": 166}
    raise AssertionError("the fixed six-contact certificate search ran out of trials")


def two_piece_fixture():
    points = dict(enumerate((*BASIS, (1, 1, 1))))
    joins = ((0, 1), (2, 3), (0, 2), (0, 3), (1, 2))
    lines = {i: cross(points[u], points[v]) for i, (u, v) in enumerate(joins)}
    points[4] = cross(lines[0], lines[1])
    old = {(p, i) for i, pair in enumerate(joins) for p in pair} | {(4, 0), (4, 1)}
    assert membership(points, lines, old)
    pa_ids, la_ids = (1, 3, 4), (2, 3, 4)
    pb_ids, lb_ids = (1, 3, 4), (3, 4, 2)
    forward, backward = set(zip(la_ids, pb_ids, strict=True)), set(zip(pa_ids, lb_ids, strict=True))
    joined = {(side, i) for side in (0, 1) for i in points}
    edges = ({((side, p), (side, l)) for side in (0, 1) for p, l in old} |
             {((1, p), (0, l)) for l, p in forward} |
             {((0, p), (1, l)) for p, l in backward})
    return points, lines, old, forward, backward, joined, edges


def cyclically_six_control():
    points, lines, old, forward, backward, joined, edges = two_piece_fixture()
    graph = adjacency(joined, joined, edges)
    assert all(len(neighbours) == 3 for neighbours in graph.values())
    assert not has_four_cycle(graph)
    assert len(list(pieces(graph))) == 1
    assert len(list(pieces(adjacency(points, lines, old)))) == 1 and len(old) > 10
    assert cyclic_cut(joined, joined, edges, 5) is None

    N3 = (2, -2, 1)
    la_ids, pb_ids = zip(*sorted(forward), strict=True)
    pa_ids, lb_ids = zip(*sorted(backward), strict=True)
    result = limiting_certificate(tuple(points[p] for p in pa_ids), tuple(lines[l] for l in la_ids),
                                  tuple(points[p] for p in pb_ids), tuple(lines[l] for l in lb_ids), N3)
    assert result is not None
    T = tuple(tuple(map(Fraction, v)) for v in result["limit_matrix_columns"])
    dT = tuple(tuple(map(Fraction, v)) for v in result["tangent_matrix_columns"])
    P, L = tuple(points.values()), tuple(lines.values())
    assert first_derivative_guards(T, dT, P, L, P, L, forward, backward)
    return result | {
        "vertices": len(graph), "incidences": len(edges), "mixed_guards": 94,
        "cyclic_edge_connectivity": 6, "third_carrier": N3,
        "forward_line_to_point": sorted(forward), "backward_point_to_line": sorted(backward),
    }


def main():
    # In the coordinate-triangle control, the imposed first-two carrier
    # collision makes the third forward row redundant. The criterion
    # must refuse it, although this interface has real gluings.
    b_lines, N3 = ((1, 1, 1), (1, 0, 1), (1, 1, 2)), (2, 3, 0)
    rows = contact_rows(BASIS, BASIS, b_lines, (BASIS[2], BASIS[2], N3))
    assert rank(rows) == 7
    assert limiting_certificate(BASIS, BASIS, BASIS, b_lines, N3) is None
    print(json.dumps({"generic_rational_certificate": fixture(), "cyclic_six_edge_cut": cyclically_six_control(),
                      "coordinate_triangle": {"limiting_coefficient_rank": 7,
                                              "criterion_applicable": False}},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

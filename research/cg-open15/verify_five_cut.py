"""Exact rank and deformation controls for a five-edge contact."""

from fractions import Fraction
from itertools import combinations, product
import json
from random import Random

from verify_four_cut import adjacency, cyclic_cut, has_four_cycle, pieces, rational_piece
from verify_open15 import (
    BASIS, ZERO, change_frame, combine, cross, cyclic_configuration, dot, fano_hole, line_basis,
    membership, pappus_configuration,
)


def echelon(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for i in range(len(rows[0])):
        k = len(pivots)
        pivot = next((j for j in range(k, len(rows)) if rows[j][i]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [v / rows[k][i] for v in rows[k]]
        for j, row in enumerate(rows):
            if j != k and row[i]:
                rows[j] = [v - row[i] * w for v, w in zip(row, rows[k], strict=True)]
        pivots.append(i)
    return rows, pivots


def null_basis(rows):
    reduced, pivots = echelon(rows)
    for i in range(len(rows[0])):
        if i not in pivots:
            vector = [int(j == i) for j in range(len(rows[0]))]
            for j, k in enumerate(pivots):
                vector[k] = -reduced[j][i]
            yield tuple(vector)


def rank(rows):
    return len(echelon(rows)[1])


def tensor_row(L, p):
    return tuple(x * y for x, y in product(p, L))


def columns(entries):
    return entries[:3], entries[3:6], entries[6:]


def apply_matrix(T, p):
    return tuple(dot(row, p) for row in zip(*T, strict=True))


def image_matrix(T, a, M):
    quotient_rows = line_basis(a)
    return tuple(dot(row, apply_matrix(T, p)) for row, p in product(quotient_rows, line_basis(M)))


def polar(u, v):
    a, b, c, d = u
    e, f, g, h = v
    return a * h + d * e - b * g - c * f


def rigidity_rows(points, lines, edges):
    cells = [(kind, i, coordinate)
             for kind, family in enumerate((points, lines))
             for i, v in family.items()
             for coordinate in range(3)
             if coordinate != next(j for j, x in enumerate(v) if x)]
    rows = [
        tuple(lines[L][j] if kind == 0 and i == p else
              points[p][j] if kind == 1 and i == L else 0 for kind, i, j in cells)
        for p, L in sorted(edges)
    ]
    return cells, rows


def transverse_rank(points, lines, edges, ports):
    cells, old_rows = rigidity_rows(points, lines, edges)
    transverse_rows = [tuple(int(kind == 0 and i == p and j == 2) for kind, i, j in cells)
                       for p in ports]
    assert rank(old_rows) == len(old_rows)
    return rank(old_rows + transverse_rows) - len(old_rows)


def rational_matrices(rows, a, M, rng):
    for _ in range(20):
        N = cross(a, tuple(rng.randint(-9, 9) for _ in range(3)))
        if N == ZERO:
            continue
        extra = [tensor_row(N, v) for v in line_basis(M)]
        coefficients = list(null_basis(rows + extra))
        weights = [rng.randint(-9, 9) for _ in coefficients]
        T = columns(tuple(sum(w * x for w, x in zip(weights, axis, strict=True))
                          for axis in zip(*coefficients, strict=True)))
        if dot(T[0], cross(T[1], T[2])):
            yield T


def has_exact_gluing(pa, la, pb, lb, T, edges):
    pb, lb = change_frame(pb, lb, BASIS, T)
    points = {(side, i): v for side, family in enumerate((pa, pb)) for i, v in family.items()}
    lines = {(side, i): v for side, family in enumerate((la, lb)) for i, v in family.items()}
    return membership(points, lines, edges)


def stress_dimension(points, lines, edges):
    cells, rows = rigidity_rows(points, lines, edges)
    graph = adjacency(points, lines, edges)
    edge_row = {((0, p), (1, l)): row for (p, l), row in zip(sorted(edges), rows, strict=True)}
    minors = {}
    for vertex, neighbours in graph.items():
        assert len(neighbours) == 3
        local_columns = [j for j, cell in enumerate(cells) if cell[:2] == vertex]
        corners = sorted(neighbours)
        u, v, w = [tuple(edge_row[tuple(sorted((vertex, q)))][j] for j in local_columns)
                   for q in corners]
        signed = (v[0] * w[1] - v[1] * w[0], w[0] * u[1] - w[1] * u[0],
                  u[0] * v[1] - u[1] * v[0])
        assert all(signed)
        minors[vertex] = dict(zip(corners, signed, strict=True))

    root = next(iter(graph))
    weights, pending = {root: Fraction(1)}, [root]
    consistent = True
    while pending:
        u = pending.pop()
        for v in graph[u]:
            required = weights[u] * Fraction(minors[u][v], minors[v][u])
            if v in weights:
                consistent &= weights[v] == required
            else:
                weights[v] = required
                pending.append(v)
    assert len(weights) == len(graph)
    assert int(consistent) == len(edges) - rank(rows)
    return int(consistent)


def five_contact_control():
    labels, ports, opposite = tuple(range(12)), (0, 1, 3, 7), 7
    old = {edge for edge in cyclic_configuration(len(labels)) if edge[1] != 0 and edge != (7, 7)}
    rng = Random(155)
    pb, lb = rational_piece(labels, labels, old | {(p, 0) for p in ports}, rng)
    line_labels = tuple(i for i in labels if i != 0)
    del lb[0]
    U, V = line_basis(lb[opposite])
    edges = ({((0, l), (0, p)) for p, l in old} | {((1, p), (1, l)) for p, l in old} |
             {((1, p), (0, p)) for p in ports} | {((0, opposite), (1, opposite))})
    point_labels = [(0, p) for p in line_labels] + [(1, p) for p in labels]
    normal_labels = [(0, l) for l in labels] + [(1, l) for l in line_labels]
    graph = adjacency(point_labels, normal_labels, edges)
    assert all(len(neighbours) == 3 for neighbours in graph.values())
    assert not has_four_cycle(graph)
    assert len(list(pieces(graph))) == 1
    assert len(old) >= len(labels) + len(line_labels)  # Each connected side contains a cycle.
    assert len(list(pieces(adjacency(labels, line_labels, old)))) == 1

    for _ in range(20):
        center = combine(U, V, rng.randint(-9, 9), rng.randint(-9, 9))
        if not dot(center, cross(pb[0], pb[1])):
            continue
        p, l = change_frame(pb, lb, (pb[0], pb[1], center), BASIS)
        A_lines = {i: (-y, x, z) for i, (x, y, z) in p.items()}
        A_points = {i: (-y, x, z) for i, (x, y, z) in l.items()}
        if has_exact_gluing(A_points, A_lines, p, l, BASIS, edges):
            break
    else:
        raise AssertionError("fixed collinear control ran out of trials")

    a, M = A_points[opposite], l[opposite]
    rows = [tensor_row(A_lines[i], p[i]) for i in ports]
    assert rank(rows) == 3 and all(rank(triple) == 3 for triple in combinations(rows, 3))
    assert transverse_rank(p, l, old, ports) == 4
    contact_basis = [image_matrix(columns(v), a, M) for v in null_basis(rows)]
    image_dimension = rank(contact_basis)
    assert image_dimension >= 3
    identity_contact = image_matrix(BASIS, a, M)
    assert not any(polar(identity_contact, v) for v in contact_basis)
    # The starting placement is a singular point of the restricted quadratic.
    # A shear of the third column preserves all five equations and can regularize it.
    for v in BASIS[:2]:
        regular_T = (BASIS[0], BASIS[1], (v[0] * Fraction(1, 64), v[1] * Fraction(1, 64), 1))
        regular_contact = image_matrix(regular_T, a, M)
        if any(polar(regular_contact, w) for w in contact_basis):
            assert has_exact_gluing(A_points, A_lines, p, l, regular_T, edges)
            break
    else:
        raise AssertionError("no regular shear in the fixed control")

    # Keep A fixed and find an exact noncollinear drawing of the same B graph.
    for _ in range(10):
        p, l = rational_piece(labels, line_labels, old, rng)
        if rank([p[i] for i in ports]) < 3:
            continue
        rows = [tensor_row(A_lines[i], p[i]) for i in ports]
        assert rank(rows) == 4
        M = l[opposite]
        for T in rational_matrices(rows, a, M, rng):
            if has_exact_gluing(A_points, A_lines, p, l, T, edges):
                return {
                    "seed": 155, "vertices": len(graph), "incidences": len(edges),
                    "crossing_incidences": 5, "initial_contact_image_dimension": image_dimension,
                    "initial_forward_row_rank": 3, "transverse_velocity_rank": 4,
                    "singular_relative_placement_regularized": True,
                    "rational_forward_rank_four_placement_same_graph": True,
                    "rank_four_relative_matrix_columns": [tuple(map(str, v)) for v in T],
                }
    raise AssertionError("fixed rank-four control ran out of trials")


def cyclically_five_control():
    """A graph with a five-edge cut and no smaller cyclic edge cut."""
    labels, line_labels = tuple(range(1, 8)), tuple(range(1, 7))
    _, _, hole = fano_hole()
    old = {(p, l) for p, l in hole if l != 7 and (p, l) != (1, 2)}
    ports = ((1, 1), (3, 3), (5, 6), (6, 5))
    edges = ({((0, l), (0, p)) for p, l in old} | {((1, p), (1, l)) for p, l in old} |
             {((1, p), (0, l)) for p, l in ports} | {((0, 2), (1, 2))})
    points = [(0, p) for p in line_labels] + [(1, p) for p in labels]
    lines = [(0, l) for l in labels] + [(1, l) for l in line_labels]
    graph = adjacency(points, lines, edges)
    assert all(len(neighbours) == 3 for neighbours in graph.values())
    assert len(list(pieces(graph))) == 1
    assert not has_four_cycle(graph)
    assert cyclic_cut(points, lines, edges, 4) is None
    assert len(list(pieces(adjacency(labels, line_labels, old)))) == 1
    assert len(old) >= len(labels) + len(line_labels)

    rng = Random(156)
    la, pa = rational_piece(labels, line_labels, old, rng)
    for _ in range(10):
        pb, lb = rational_piece(labels, line_labels, old, rng)
        rows = [tensor_row(la[l], pb[p]) for p, l in ports]
        if rank(rows) != 4:
            continue
        for T in rational_matrices(rows, pa[2], lb[2], rng):
            if has_exact_gluing(pa, la, pb, lb, T, edges):
                pb, lb = change_frame(pb, lb, BASIS, T)
                draw_p = {(side, i): v for side, family in enumerate((pa, pb))
                          for i, v in family.items()}
                draw_l = {(side, i): v for side, family in enumerate((la, lb))
                          for i, v in family.items()}
                stress = stress_dimension(draw_p, draw_l, edges)
                assert stress == 0
                return {"vertices": len(graph), "incidences": len(edges), "seed": 156,
                        "cyclic_edge_connectivity": 5, "rational_drawing": True,
                        "stress_dimension": stress}
    raise AssertionError("fixed cyclically five-edge-connected control ran out of trials")


if __name__ == "__main__":
    pappus_stress = stress_dimension(*pappus_configuration())
    assert pappus_stress == 1
    print(json.dumps({
        "rank_three_deformation": five_contact_control(),
        "cyclic_five_edge_cut": cyclically_five_control(),
        "pappus_stress_dimension": pappus_stress,
    }, indent=2, sort_keys=True))

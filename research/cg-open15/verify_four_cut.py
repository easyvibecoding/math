"""Exact rational controls for four-edge gluing and an adjacent-pair reduction."""

from fractions import Fraction
from itertools import combinations, product
import json
from math import gcd, lcm
from random import Random

from verify_open15 import (
    BASIS, ZERO, change_frame, cross, dot, fano_hole, membership, scale,
)


def primitive(ray):
    denominator = lcm(*(Fraction(x).denominator for x in ray))
    integers = [int(value * denominator) for value in ray]
    divisor = gcd(*integers)
    if not divisor:
        return ZERO
    sign = 1 if next(value for value in integers if value) > 0 else -1
    return tuple(sign * value // divisor for value in integers)


def adjacency(points, lines, edges):
    graph = {(0, p): set() for p in points} | {(1, line): set() for line in lines}
    for p, line in edges:
        graph[0, p].add((1, line))
        graph[1, line].add((0, p))
    return graph


def pieces(graph):
    pending = set(graph)
    while pending:
        start = pending.pop()
        seen = {start}
        queue = [start]
        while queue:
            found = graph[queue.pop()] - seen
            seen.update(found)
            queue.extend(found)
        pending.difference_update(seen)
        yield seen


def has_four_cycle(graph):
    points = [v for v in graph if v[0] == 0]
    return any(len(graph[u] & graph[v]) >= 2 for u, v in combinations(points, 2))


def cyclic_cut(points, lines, edges, bound):
    """Exhaustive small-instance check, including that both sides have cycles."""
    graph = adjacency(points, lines, edges)
    for size in range(1, bound + 1):
        for cut in combinations(sorted(edges), size):
            reduced = {v: set(neighbours) for v, neighbours in graph.items()}
            for p, line in cut:
                reduced[0, p].remove((1, line))
                reduced[1, line].remove((0, p))
            cyclic_parts = [
                part for part in pieces(reduced)
                if sum(len(reduced[v]) for v in part) >= 2 * len(part)
            ]
            if len(cyclic_parts) >= 2:
                return cut
    return None


def rational_piece(points, lines, edges, rng):
    """Evaluate the peeling formulas for a small fixed, geometrically feasible piece."""
    graph = adjacency(points, lines, edges)
    remaining = set(graph)
    order = []
    while remaining:
        vertex = min(remaining, key=lambda v: (len(graph[v] & remaining), v))
        old = sorted(graph[vertex] & remaining)
        assert len(old) <= 2
        order.append((vertex, old))
        remaining.remove(vertex)
    for _ in range(100):
        rays = {}
        for vertex, old in reversed(order):
            if len(old) == 2:
                ray = cross(rays[old[0]], rays[old[1]])
            else:
                free = tuple(rng.randint(-9, 9) for _ in range(3))
                ray = cross(rays[old[0]], free) if old else free
            rays[vertex] = primitive(ray)
        draw_p = {p: rays[0, p] for p in points}
        draw_l = {line: rays[1, line] for line in lines}
        if membership(draw_p, draw_l, edges):
            return draw_p, draw_l
    raise AssertionError("fixed peeling control ran out of trials")


def port_equation(a, X, Y, coefficients):
    m1, m2, m3 = coefficients
    delta = dot(a, cross(X, Y))
    assert delta
    row = tuple(m1 * dot(a, cross(Y, v)) + m2 * dot(a, cross(v, X)) for v in BASIS)
    assert dot(row, X) == -m1 * delta and dot(row, Y) == -m2 * delta
    return row, -m3 * delta


def solve_column(equations, free):
    if len(equations) == 1:
        (r, b), = equations
        j = next(i for i, v in enumerate(r) if v)
        answer = list(free)
        answer[j] += Fraction(b - dot(r, answer), r[j])
    else:
        (r, b), (s, c) = equations
        i, j, d = next((i, j, r[i] * s[j] - r[j] * s[i])
                       for i, j in combinations(range(3), 2)
                       if r[i] * s[j] != r[j] * s[i])
        answer = list(free)
        rb, sb = b - dot(r, answer), c - dot(s, answer)
        answer[i] += Fraction(rb * s[j] - r[j] * sb, d)
        answer[j] += Fraction(r[i] * sb - rb * s[i], d)
    assert all(dot(r, answer) == b for r, b in equations)
    return tuple(answer)


def contact_rows(m, n, slopes, heights):
    return [(-(m + t), s * (n * s - t), s) for s, t in zip(slopes, heights, strict=True)]


def four_ports_only():
    """An exact rank-loss example, its repair, and both rational chart types."""
    points_b = {1: BASIS[0], 2: BASIS[1]}
    points_a = {1: (1, 1, 0), 2: (1, -1, 0)}
    lines_a = {1: (0, 1, 1), 2: (1, 0, 1)}
    lines_b = {1: (1, -1, 0), 2: (-1, -1, -2)}
    aim = {((1, i), (0, i)) for i in (1, 2)} | {((0, i), (1, i)) for i in (1, 2)}

    def complete(pa, la, pb, lb, edges=aim):
        ps = {(side, i): v for side, family in enumerate((pa, pb)) for i, v in family.items()}
        ls = {(side, i): v for side, family in enumerate((la, lb)) for i, v in family.items()}
        return membership(ps, ls, edges)

    assert complete(points_a, lines_a, points_b, lines_b)
    assert cross(*contact_rows(1, 1, (1, -1), (0, -2))) == ZERO
    z = Fraction(1, 16)
    _, shifted = change_frame(points_b, lines_b, BASIS, (*BASIS[:2], (z, 0, 1)))
    assert complete(points_a, lines_a, points_b, shifted)
    assert cross(*contact_rows(1, 1, (1, -1), (-z, -2 + z))) != ZERO

    X, Y = (1, -1, 1), (-2, 1, 2)
    equations = [port_equation(points_a[i], X, Y, shifted[i]) for i in (1, 2)]
    V = solve_column(equations, BASIS[2])
    assert dot(V, cross(X, Y))
    moved_p, moved_l = change_frame(points_b, shifted, BASIS, (X, Y, V))
    assert complete(points_a, lines_a, moved_p, moved_l)

    # Side B now names its carrier. The other A port is off that line.
    carrier_lines = {1: BASIS[2], 2: (1, 2, 3)}
    carrier_points = {1: points_a[1], 2: (1, 1, -1)}
    carrier_a_lines = {1: (0, 1, 2), 2: (1, 0, 3)}
    carrier_aim = aim | {((1, i), (1, 1)) for i in (1, 2)}
    D = cross(carrier_points[1], BASIS[0])
    X, Y = (cross(line, D) for line in carrier_a_lines.values())
    equation = port_equation(carrier_points[2], X, Y, carrier_lines[2])
    V = solve_column([equation], (1, 2, 4))
    assert dot(V, cross(X, Y))
    moved_p, moved_l = change_frame(points_b, carrier_lines, BASIS, (X, Y, V))
    assert complete(carrier_points, carrier_a_lines, moved_p, moved_l, carrier_aim)
    return {
        "accidental_concurrence_rank": 1, "after_carrier_fixing_motion_rank": 2,
        "off_carrier_equations": len(equations), "named_carrier_equations": 1,
    }


def splice_two_fano_pieces():
    points, lines, hole = fano_hole()
    fano = hole | {(6, 7)}
    deleted = {(1, 2), (6, 7)}
    internal = fano - deleted
    group = [(side, i) for side in (0, 1) for i in points]
    crossing = {((side, p), (1 - side, line)) for side in (0, 1) for p, line in deleted}
    edges = crossing | {((side, p), (side, line)) for side in (0, 1) for p, line in internal}
    graph = adjacency(group, group, edges)
    assert len(list(pieces(graph))) == 1
    assert all(len(neighbours) == 3 for neighbours in graph.values())
    assert not has_four_cycle(graph)
    assert cyclic_cut(group, group, edges, 3) is None
    assert len(cyclic_cut(group, group, edges, 4)) == 4
    rng = Random(154)
    pa, la = rational_piece(points, lines, internal, rng)
    pb, lb = rational_piece(points, lines, internal, rng)
    source = next((pb[1], pb[6], v) for v in BASIS if dot(v, cross(pb[1], pb[6])))
    coefficients = {i: tuple(dot(lb[i], v) for v in source) for i in (2, 7)}
    for _ in range(100):
        X, Y = (primitive(cross(la[i], tuple(rng.randint(-9, 9) for _ in range(3))))
                for i in (2, 7))
        if any(not dot(pa[i], cross(X, Y)) for i in (1, 6)):
            continue
        equations = [port_equation(pa[p], X, Y, coefficients[line]) for p, line in ((1, 2), (6, 7))]
        if cross(*(r for r, _ in equations)) == ZERO:
            continue
        V = solve_column(equations, tuple(rng.randint(-9, 9) for _ in range(3)))
        if not dot(V, cross(X, Y)):
            continue
        mp, ml = change_frame(pb, lb, source, (X, Y, V))
        result_p = {(side, i): primitive(v) for side, family in enumerate((pa, mp))
                    for i, v in family.items()}
        result_l = {(side, i): primitive(v) for side, family in enumerate((la, ml))
                    for i, v in family.items()}
        if membership(result_p, result_l, edges):
            return {
                "points": [result_p[key] for key in group],
                "lines": [result_l[key] for key in group],
                "cyclic_edge_connectivity": 4, "incidences": len(edges), "seed": 154,
            }
    raise AssertionError("fixed four-edge gluing control ran out of trials")


def anti_pappian_graph():
    labels = tuple(range(1, 11))
    edges = {(k, k) for k in range(5, 11)}
    pairs = dict(enumerate(combinations(range(1, 5), 2), 5))
    for k, (i, j) in pairs.items():
        edges.update({(i, k), (j, k), (k, i), (k, j)})
    return labels, pairs, edges


def anti_pappian_reduction():
    """The Anti-Pappian adjacent pair whose smaller legal reduction is geometric."""
    labels, pairs, edges = anti_pappian_graph()
    original = adjacency(labels, labels, edges)
    assert all(len(neighbours) == 3 for neighbours in original.values())
    assert not has_four_cycle(original)

    rest = tuple(i for i in labels if i != 5)
    exterior = {(p, line) for p, line in edges if p != 5 and line != 5}
    crossed = exterior | {(1, 2), (2, 1)}
    parallel = exterior | {(1, 1), (2, 2)}
    assert has_four_cycle(adjacency(rest, rest, parallel))

    points = dict(enumerate((*BASIS, (1, 1, 1)), 1))
    lines = {1: (1, 0, 1), 2: (0, 3, -1), 3: (1, -3, 1), 4: (1, 3, -2)}
    for k, (i, j) in pairs.items():
        if k in rest:
            points[k] = primitive(cross(lines[i], lines[j]))
            lines[k] = primitive(cross(points[i], points[j]))
    assert membership(points, lines, crossed)
    assert all(len(neighbours) == 3 for neighbours in adjacency(rest, rest, crossed).values())
    assert dot(cross(lines[1], lines[2]), cross(points[1], points[2]))

    return {
        "original_vertices": len(original), "deleted_point_and_line": 5,
        "crossed_reconnection": [[1, 2], [2, 1]], "ordered_labels": rest,
        "points": [points[i] for i in rest], "lines": [lines[i] for i in rest],
        "diagonal_reconnection_has_four_cycle": True,
    }


def main():
    print(json.dumps({
        "local_charts": four_ports_only(),
        "cyclic_four_edge_cut": splice_two_fano_pieces(),
        "anti_pappian_martinetti_reduction": anti_pappian_reduction(),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

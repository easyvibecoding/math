"""Replay exact ranks, forbidden incidences, and two complete pinned fibers."""

from fractions import Fraction
from itertools import product
import json

from verify_five_cut import null_basis
from verify_four_cut import adjacency, anti_pappian_graph, cyclic_cut, has_four_cycle, pieces
from verify_open15 import BASIS, change_frame, cross, dot, membership, pappus_configuration
from verify_six_cut import two_piece_fixture


def row(x, triple):
    i, j, k = triple
    entries = [0] * len(x)
    entries[i], entries[j], entries[k] = x[j] - x[k], x[k] - x[i], x[i] - x[j]
    return entries


def triples_of(points, lines, incidences):
    index = {p: i for i, p in enumerate(points)}
    triples = [tuple(sorted(index[p] for p, l in incidences if l == named)) for named in lines]
    assert all(len(s) == 3 for s in triples) and len(set(triples)) == len(triples)
    return triples


def inspect(x, triples, *, witness=False):
    assert len(set(x)) == len(x)
    rows = [row(x, s) for s in triples]
    basis = list(null_basis(rows))
    guards = [row(x, (i, j, p)) for (i, j, k), p in product(triples, range(len(x)))
              if p not in (i, j, k)]
    live = sum(any(dot(g, v) for v in basis) for g in guards)
    result = {"rank": len(x) - len(basis), "guards_raising_rank": live, "total_guards": len(guards)}
    if witness:
        assert live == len(guards) and len(basis) >= 3
        for t in range(1 + (len(basis) - 1) * len(guards)):
            y = [sum(t**k * v[i] for k, v in enumerate(basis)) for i in range(len(x))]
            if all(dot(g, y) for g in guards):
                points = {i: (x[i], y[i], 1) for i in range(len(x))}
                lines = {l: cross(points[i], points[j]) for l, (i, j, _) in enumerate(triples)}
                incidences = {(p, l) for l, s in enumerate(triples) for p in s}
                assert membership(points, lines, incidences)
                return result | {"rational_drawing_checked": True}
        raise AssertionError("the height-parameter search exceeded its root bound")
    return result


def determinant(rows):
    rows = [list(map(Fraction, r)) for r in rows]
    value = Fraction(1)
    for i in range(len(rows)):
        p = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if p is None:
            return Fraction(0)
        if p != i:
            rows[i], rows[p] = rows[p], rows[i]
            value = -value
        pivot = rows[i][i]
        value *= pivot
        for j in range(i + 1, len(rows)):
            factor = rows[j][i] / pivot
            for k in range(i + 1, len(rows)):
                rows[j][k] -= factor * rows[i][k]
    return value


def certify_minor(pins, triples, row_ids, column_ids, scale, roots):
    assert sum(len(pins) in s for s in triples) <= 3
    for t in range(4):
        x = [*pins, t]
        minor = determinant([[row(x, triples[i])[j] for j in column_ids] for i in row_ids])
        predicted = scale
        for root in roots:
            predicted *= t - root
        assert minor == predicted
    return {str(t): inspect([*pins, t], triples, witness=(t == roots[0]))
            for t in roots if t not in pins}


def anti_pappian_control():
    labels, pairs, incidences = anti_pappian_graph()
    graph = adjacency(labels, labels, incidences)
    assert len(list(pieces(graph))) == 1 and not has_four_cycle(graph)
    assert cyclic_cut(labels, labels, incidences, 5) is None
    cycle = {(0, p) for p in (1, 2, 3)} | {(1, l) for l in (5, 6, 8)}
    assert all(len(graph[v] & cycle) == 2 for v in cycle)
    rest = graph.keys() - cycle
    assert sum(len(graph[v] & rest) for v in rest) >= 2 * len(rest)

    # Keep the prescribed triples but make all four original line
    # directions coincide, without identifying any labelled points.
    old_points = dict(enumerate((*BASIS, (1, 1, 1)), 1))
    carrier = (2, 3, 5)
    points = old_points | {
        p: cross(cross(old_points[i], old_points[j]), carrier) for p, (i, j) in pairs.items()
    }
    x = [Fraction(dot((1, 3, 7), points[p]), dot((1, 11, 17), points[p])) for p in labels]
    triples = triples_of(labels, labels, incidences)
    ordinary, rejected = inspect(tuple(range(10)), triples), inspect(x, triples)
    assert ordinary == {"rank": 8, "guards_raising_rank": 0, "total_guards": 70}
    assert rejected == {"rank": 7, "guards_raising_rank": 58, "total_guards": 70}
    return {"cyclic_edge_connectivity": 6, "ordinary": ordinary, "exceptional_rejected": rejected}


def main():
    p, l, incidences = pappus_configuration()
    pappus = triples_of(sorted(p), sorted(l), incidences)
    pappus_pins = (0, 2, 5, 14, 17, 21, Fraction(34, 5), Fraction(35, 4))
    pappus_roots = (Fraction(71, 7),)
    pappus_fiber = certify_minor(pappus_pins, pappus, (0, 1, 2, 3, 4, 6, 7), range(2, 9),
                                Fraction(-359856, 5), pappus_roots)

    pa, la, _, _, _, labels, edges = two_piece_fixture()
    T = ((-3, -10, -2), (3, 0, 6), (9, 16, 2))
    pb, _ = change_frame(pa, la, BASIS, T)
    ordered = sorted(labels)
    points = {(s, i): v for s, family in enumerate((pa, pb)) for i, v in family.items()}
    x = [Fraction(dot((1, 3, 7), points[p]), dot((1, 11, 17), points[p])) for p in ordered]
    cyclic_six = triples_of(ordered, ordered, edges)
    cyclic_fiber = certify_minor(
        x[:-1], cyclic_six, range(8), range(8), Fraction(-1024 * 21 * 23 * 59, 24106312598907),
        (Fraction(1, 21), Fraction(11, 23), Fraction(23, 59)),
    )
    assert x[-1] == Fraction(1, 21) and cyclic_fiber["11/23"]["guards_raising_rank"] == 0

    print(json.dumps({
        "pappus_ordinary": inspect(tuple(range(9)), pappus), "pappus_pinned": pappus_fiber,
        "cyclic_six_ordinary": inspect(tuple(range(10)), cyclic_six), "cyclic_six_pinned": cyclic_fiber,
        "anti_pappian": anti_pappian_control(),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

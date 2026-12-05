"""Replay stress circulations, the Pappus boundary and a girth-12 certificate."""

from fractions import Fraction
from itertools import combinations
import json
from random import Random

from verify_cycle_sign import gray_grid, minimum_cycles, parts, polynomial_remainder
from verify_five_cut import null_basis, rank, rigidity_rows, stress_dimension
from verify_four_cut import adjacency, cyclic_cut, pieces
from verify_open15 import (
    BASIS, cross, cycle_lift, dot, line_basis, membership, pappus_configuration,
)


def chart_velocity(ray, at_zero, at_infinity):
    pivot = next(i for i, x in enumerate(ray) if x)
    factor = Fraction(ray[pivot], at_zero[pivot])
    slope = Fraction(at_infinity[pivot], at_zero[pivot])
    assert tuple(factor * v for v in at_zero) == ray
    return tuple(factor * (v - slope * u)
                 for u, v in zip(at_zero, at_infinity, strict=True))


def replay_circulations():
    points, lines, edges = gray_grid()
    _, rows = rigidity_rows(points, lines, edges)
    stress, = tuple(null_basis(list(zip(*rows, strict=True))))
    assert all(stress)
    cycles = minimum_cycles(adjacency(points, lines, edges))
    columns = []
    for cp, cl in cycles:
        pp, ll, carriers, _, _ = parts(edges, points, lines, (cp, cl))
        u = points[cp[0]]
        v = next(x for x in line_basis(ll[carriers[0]]) if any(cross(u, x)))
        follow = cycle_lift(edges, cp, cl, pp, ll, (u, v))
        p0, l0, (a, c) = follow(1, 0)
        p1, l1, (b, d) = follow(0, 1)
        assert a == d and a and b == c == 0
        point_motion = {p: chart_velocity(points[p], p0[p], p1[p]) for p in cp}
        line_motion = {l: chart_velocity(lines[l], l0[l], l1[l]) for l in cl}
        zero = (0, 0, 0)
        flux = {}
        for (p, l), weight in zip(sorted(edges), stress, strict=True):
            left = dot(lines[l], point_motion.get(p, zero))
            right = dot(points[p], line_motion.get(l, zero))
            assert left + right == 0
            flux[p, l] = weight * left
        assert {(p, l) for (p, l), f in flux.items() if f} == {
            (p, l) for i, l in enumerate(cl) for p in (cp[i], cp[(i + 1) % len(cp)])
        }
        assert all(sum(f for (q, _), f in flux.items() if q == p) == 0 for p in points)
        assert all(sum(f for (_, m), f in flux.items() if m == l) == 0 for l in lines)
        columns.append(list(flux.values()))

    assert rank(columns) == len(cycles) == 28
    return {"basis_circulations": len(cycles), "rank": rank(columns),
            "relaxed_dimension": 2 * (len(points) + len(lines)) - (len(edges) - 1)}


def pappus_boundary():
    points, lines, edges = pappus_configuration()
    cycles = minimum_cycles(adjacency(points, lines, edges))
    girth = 2 * len(cycles[0][0])
    cut = cyclic_cut(points, lines, edges, 6)
    stress = stress_dimension(points, lines, edges)
    assert girth == 6 and cut is not None and len(cut) == 6 and stress == 1
    return {"girth": girth, "minimum_cyclic_cut": len(cut),
            "cut_witness": list(cut), "sample_stress_dimension": stress}


def split_hexagon():
    # LCF presentation of the Tutte 12-cage in the Maple GraphTheory manual.
    offsets = (17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17)
    n = 126
    root = 0
    original = [{(i - 1) % n, (i + 1) % n, (i + offsets[i % len(offsets)]) % n} for i in range(n)]
    assert all(len(ns) == 3 and all(i in original[j] for j in ns) for i, ns in enumerate(original))
    star = {root} | original[root]
    keep = set(range(n)) - star
    terminals = sorted({j for i in star for j in original[i]} - star)
    assert len(terminals) == 6 and all(i % 2 == 0 for i in terminals)
    assert all(len(original[i] & star) == int(i in terminals) for i in keep)

    def color(side, i):
        return (i + side) % 2

    points = {(side, i) for side in (0, 1) for i in keep if not color(side, i)}
    lines = {(side, i) for side in (0, 1) for i in keep if color(side, i)}
    edges = {(p, (p[0], j)) for p in points for j in original[p[1]] & keep}
    seam = {((0, i), (1, i)) for i in terminals}
    edges |= seam
    graph = adjacency(points, lines, edges)
    assert all(len(ns) == 3 for ns in graph.values()) and len(list(pieces(graph))) == 1
    cycles = minimum_cycles(graph)
    assert len(cycles[0][0]) == 6
    cut = adjacency(points, lines, edges - seam)
    assert sorted(map(len, pieces(cut))) == [122, 122]
    assert all(len(ns) >= 2 for ns in cut.values())
    return points, lines, edges, cycles[0]


def prime_certificate(points, lines, edges, cycle):
    cp, cl = cycle
    remaining_p = sorted(points - set(cp))
    remaining_l = sorted(lines - set(cl))
    ext_edges = {(p, l) for p, l in edges if p not in cp and l not in cl}
    graph = adjacency(remaining_p, remaining_l, ext_edges)
    pending, order = set(graph), []
    while pending:
        v = min(pending, key=lambda u: (len(graph[u] & pending), u))
        parents = sorted(graph[v] & pending)
        assert len(parents) <= 2
        order.append((v, parents))
        pending.remove(v)
    carriers = [next(l for l in remaining_l if (p, l) in edges) for p in cp]
    centers = [next(p for p in remaining_p if (p, l) in edges) for l in cl]
    assert len(set(carriers)) == len(carriers) and len(set(centers)) == len(centers)
    prime, rng = 1_000_003, Random(120506)

    def mod(vec):
        return tuple(v % prime for v in vec)

    def cross_mod(u, v):
        return mod(cross(u, v))

    for attempt in range(1, 101):
        rays = {}
        for v, parents in reversed(order):
            if len(parents) == 2:
                rays[v] = cross_mod(*(rays[parent] for parent in parents))
            else:
                free = tuple(rng.randrange(prime) for _ in range(3))
                rays[v] = cross_mod(rays[parents[0]], free) if parents else free
        pp = {p: rays[0, p] for p in remaining_p}
        ll = {l: rays[1, l] for l in remaining_l}
        if any(not any(v) for v in rays.values()):
            continue
        if any(not (dot(pp[b], ll[carriers[j]]) % prime) for i, b in enumerate(centers)
               for j in (i, (i + 1) % len(cp))):
            continue
        a0 = ll[carriers[0]]
        u, v = next((v1, v2) for v1, v2 in combinations(
            [cross_mod(a0, e) for e in BASIS], 2) if any(cross_mod(v1, v2)))
        i, j = next((i, j) for i, j in combinations(range(3), 2) if (u[i] * v[j] - u[j] * v[i]) % prime)
        inv = pow((u[i] * v[j] - u[j] * v[i]) % prime, -1, prime)

        def follow(x, y):
            p, l = dict(pp), dict(ll)
            ray = mod(x * a + y * b for a, b in zip(u, v, strict=True))
            for k, (s, t) in enumerate(zip(cp, cl, strict=True)):
                p[s] = ray
                l[t] = cross_mod(pp[centers[k]], ray)
                ray = cross_mod(ll[carriers[(k + 1) % len(cp)]], l[t])
            return p, l, ((ray[i] * v[j] - ray[j] * v[i]) * inv % prime,
                          (u[i] * ray[j] - u[j] * ray[i]) * inv % prime)

        try:
            _, remainder = polynomial_remainder(follow, edges, prime)
        except ValueError:
            continue
        if any(remainder):
            return {"seed": 120506, "prime": prime, "attempt": attempt,
                    "guard_remainder": list(remainder), "cycle_points": list(cp), "cycle_lines": list(cl)}
    raise AssertionError("the bounded replay found no modular nonidentity certificate")


def main():
    points, lines, edges, cycle = split_hexagon()
    print(json.dumps({"gray_stress_circulations": replay_circulations(),
                      "pappus_boundary": pappus_boundary(),
                      "spliced_tutte_12_cages": {"vertices": len(points) + len(lines),
                                               "girth": 2 * len(cycle[0]),
                                               "cyclic_cut": 6,
                                               "certificate": prime_certificate(points, lines, edges, cycle)}},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

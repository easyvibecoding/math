"""Exact rational controls for the geometric 3-configuration recognition problem."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import isqrt, lcm
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "locally-finite-orthogonality"))
from verify_chain import add, cross, direction, dot, exact_incidence, scale, ZERO  # noqa: E402


BASIS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def cyclic_configuration(n):
    return {(i, j) for j in range(n) for i in (j, (j + 1) % n, (j + 3) % n)}


def line_basis(normal):
    candidates = [cross(normal, axis) for axis in BASIS]
    return next((u, v) for u, v in combinations(candidates, 2) if cross(u, v) != ZERO)


def combine(u, v, x, y):
    return add(scale(x, u), scale(y, v))


def adjugate(frame):
    a, b, c = frame
    return cross(b, c), cross(c, a), cross(a, b)


def change_frame(points, lines, source, target):
    source_adj, target_adj = adjugate(source), adjugate(target)

    def apply(basis, rows, ray):
        x, y, z = (dot(row, ray) for row in rows)
        return add(combine(basis[0], basis[1], x, y), scale(z, basis[2]))

    image_p = {label: apply(target, source_adj, ray) for label, ray in points.items()}
    image_l = {label: apply(target_adj, source, ray) for label, ray in lines.items()}
    return image_p, image_l


def membership(points, lines, edges):
    return (
        all(vec != ZERO for vec in (*points.values(), *lines.values()))
        and all(cross(u, v) != ZERO
                for family in (points, lines) for u, v in combinations(family.values(), 2))
        and {(p, l) for p, l in product(points, lines) if dot(points[p], lines[l]) == 0} == edges
    )


def cyclic_exterior(n):
    """For the specified six-cycle, the exterior faces give the same projective frame."""
    assert n in (7, 8)
    points = {3: BASIS[0], 4: (1, 0, 1), 5: BASIS[1], 6: BASIS[2]}
    lines = {2: (0, 0, 1), 3: (0, 1, 0)}
    if n == 7:
        lines.update({4: (-1, 0, 1), 5: BASIS[0]})
        return points, lines, ((1, 0, 1), (0, 1, 0))
    points[7] = (1, 1, 1)
    lines.update({4: (-1, 0, 1), 5: BASIS[0], 6: (-1, 1, 0)})
    return points, lines, ((0, 1, 0), (0, 0, 1))


def pappus_configuration():
    points = {
        0: (0, 0, 1), 1: (2, 0, 1), 2: (5, 0, 1),
        3: (1, 1, 1), 4: (4, 1, 1), 5: (8, 1, 1),
    }
    joins = [(0, 1), (3, 4), (0, 4), (3, 1), (0, 5), (3, 2), (1, 5), (4, 2)]
    lines = {i: cross(points[p], points[q]) for i, (p, q) in enumerate(joins)}
    points.update({i: cross(lines[j], lines[j + 1]) for i, j in enumerate((2, 4, 6), 6)})
    lines[8] = cross(points[6], points[7])
    triples = ((0, 1, 2), (3, 4, 5), (0, 4, 6), (3, 1, 6), (0, 5, 7),
               (3, 2, 7), (1, 5, 8), (4, 2, 8), (6, 7, 8))
    edges = {(p, l) for l, triple in enumerate(triples) for p in triple}
    assert membership(points, lines, edges)
    return points, lines, edges


def guards(points, lines, edges):
    for family in (points, lines):
        for v in family.values():
            yield v
        for u, v in combinations(family.values(), 2):
            yield cross(u, v)
    for p, l in product(points, lines):
        if (p, l) not in edges:
            yield (dot(points[p], lines[l]),)


def sqrt_rational(q):
    q = Fraction(q)
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    return Fraction(a, b) if a * a == q.numerator and b * b == q.denominator else None


def primitive_quadratic(coefficients):
    factor = lcm(*(coefficient.denominator for coefficient in coefficients))
    return direction(tuple(int(factor * coefficient) for coefficient in coefficients))


def cycle_lift(edges, cycle_points, cycle_lines, outside_points, outside_lines, basis):
    """Reconstruct a moving cycle and its return vector in the given basis."""
    assert len(cycle_points) == len(cycle_lines) >= 3
    inner = {(p, l) for p, l in edges if p in cycle_points and l in cycle_lines}
    expected_cycle = {(p, l) for i, l in enumerate(cycle_lines)
                      for p in (cycle_points[i], cycle_points[(i + 1) % len(cycle_points)])}
    assert inner == expected_cycle
    assert membership(outside_points, outside_lines,
                      {(p, l) for p, l in edges if p in outside_points and l in outside_lines})
    point_carriers, line_centers = [], []
    for point, line in zip(cycle_points, cycle_lines, strict=True):
        carrier, = [l for l in outside_lines if (point, l) in edges]
        center, = [p for p in outside_points if (p, line) in edges]
        point_carriers.append(outside_lines[carrier])
        line_centers.append(outside_points[center])
    for i, center in enumerate(line_centers):
        assert dot(point_carriers[i], center) and dot(point_carriers[(i + 1) % len(cycle_points)], center)
    u, v = basis
    assert cross(u, v) != ZERO and dot(point_carriers[0], u) == dot(point_carriers[0], v) == 0
    m, n = next((i, j) for i, j in combinations(range(3), 2) if u[i] * v[j] - u[j] * v[i])
    denom = u[m] * v[n] - u[n] * v[m]

    def follow(x, y):
        points, lines = dict(outside_points), dict(outside_lines)
        ray = combine(u, v, x, y)
        for i, (point, line) in enumerate(zip(cycle_points, cycle_lines, strict=True)):
            points[point] = ray
            lines[line] = cross(line_centers[i], ray)
            ray = cross(point_carriers[(i + 1) % len(cycle_points)], lines[line])
        return points, lines, (Fraction(ray[m] * v[n] - ray[n] * v[m], denom),
                               Fraction(u[m] * ray[n] - u[n] * ray[m], denom))

    return follow


def analyze_cycle(edges, cycle_points, cycle_lines, outside_points, outside_lines, basis):
    """Decide gluing over a fixed rational exterior, including irrational real roots."""
    follow = cycle_lift(edges, cycle_points, cycle_lines, outside_points, outside_lines, basis)

    def checked_root(x, y):
        points, lines, (s, t) = follow(x, y)
        assert x * t == y * s
        return membership(points, lines, edges)

    first_points, first_lines, (a, c) = follow(1, 0)
    second_points, second_lines, (b, d) = follow(0, 1)
    assert a * d - b * c != 0
    equation = (c, d - a, -b)
    discriminant = equation[1] ** 2 - 4 * equation[0] * equation[2]
    result = {"matrix": [[str(a), str(b)], [str(c), str(d)]],
              "quadratic": [str(x) for x in equation], "discriminant": str(discriminant)}
    if any(equation):
        const, linear, quadratic = equation
        if not quadratic:
            roots = [(0, 1)] + ([(1, -const / linear)] if linear else [])
        elif discriminant < 0:
            return result | {"root_kind": "none-real", "valid": 0}
        elif (square := sqrt_rational(discriminant)) is not None:
            roots = [(1, (-linear + sign * square) / (2 * quadratic)) for sign in (-1, 1)]
        else:
            # A rational polynomial vanishes at either irrational root iff it is
            # divisible by the defining irreducible quadratic. The probe at x=0
            # gives the leading coefficient for a degree-two guard. Degrees for
            # the coordinates of each guard are fixed by the moving vertices below.
            degree = guard_degrees(first_points, first_lines, edges, cycle_points, cycle_lines)
            sum_points, sum_lines, _ = follow(1, 1)
            allowed = True
            for items in zip(guards(first_points, first_lines, edges),
                             guards(second_points, second_lines, edges),
                             guards(sum_points, sum_lines, edges), degree, strict=True):
                at_zero, leading, at_one, deg = items
                coefficients = []
                for u0, u1, u01 in zip(at_zero, leading, at_one, strict=True):
                    if deg == 0:
                        coefficients.append((u0, 0, 0))
                    elif deg == 1:
                        coefficients.append((u0, u1, 0))
                    else:
                        coefficients.append((u0, u01 - u0 - u1, u1))
                if all(f0 * quadratic == f2 * const and f1 * quadratic == f2 * linear
                       for f0, f1, f2 in coefficients):
                    allowed = False
                    break
            return result | {"root_kind": "quadratic-irrational", "valid": 2 if allowed else 0}
        roots = sorted(set(roots))
        validated = [[str(x), str(y), checked_root(x, y)] for x, y in roots]
        return result | {"root_kind": "rational",
                         "roots": validated, "valid": sum(accepted for _, _, accepted in validated)}

    # For the identity, a coordinate polynomial from a guard is nonzero
    # exactly when at least one of the three probes is nonzero.
    sum_points, sum_lines, _ = follow(1, 1)
    probes = list(zip(guards(first_points, first_lines, edges),
                      guards(second_points, second_lines, edges),
                      guards(sum_points, sum_lines, edges), strict=True))
    if any(all(not any(value) for value in row) for row in probes):
        return result | {"root_kind": "identity", "valid": 0}
    index = next(t for t in range(2 * len(probes) + 1) if checked_root(1, t))
    return result | {"root_kind": "identity", "witness": ["1", str(index)], "valid": "infinitely many"}


def guard_degrees(points, lines, edges, moving_points, moving_lines):
    """The matching degree for each coordinate vector yielded by guards."""
    for labels, moving in ((points, moving_points), (lines, moving_lines)):
        yield from (int(p in moving) for p in labels)
        yield from (int(p in moving) + int(q in moving) for p, q in combinations(labels, 2))
    yield from (int(p in moving_points) + int(l in moving_lines)
                for p, l in product(points, lines) if (p, l) not in edges)


def fano_hole():
    vectors = [None, *[(1 & i, (i >> 1) & 1, (i >> 2) & 1) for i in range(1, 8)]]
    points = {i: vectors[i] for i in range(1, 8)}
    normals = {
        1: (1, 0, 0), 2: (0, 1, 0), 3: (1, -1, 0),
        4: (0, 0, 1), 5: (1, 0, -1), 6: (0, 1, -1), 7: (1, -1, -1),
    }
    fano = {(i, j) for i, j in product(points, normals) if dot(vectors[i], vectors[j]) % 2 == 0}
    edges = fano - {(6, 7)}
    assert membership(points, normals, edges)
    assert dot(points[6], normals[7]) == -2
    return points, normals, edges


def complete_graph(points, lines, edges):
    """Return a prescribed cubic supergraph and the point and line used by each pad."""
    points, lines, edges = list(points), list(lines), set(edges)
    difference = len(points) - len(lines)
    if difference > 0:
        lines.extend(("balance", i) for i in range(difference))
    if difference < 0:
        points.extend(("balance", i) for i in range(-difference))
    point_degree = Counter(p for p, _ in edges)
    line_degree = Counter(l for _, l in edges)
    assert max((*point_degree.values(), *line_degree.values()), default=0) <= 3
    lack_points = [p for p in points for _ in range(3 - point_degree[p])]
    lack_lines = [l for l in lines for _ in range(3 - line_degree[l])]
    pads = list(zip(lack_points, lack_lines, strict=True))
    _, _, hole = fano_hole()
    for i, (point, line) in enumerate(pads):
        points.extend(("pad", i, p) for p in range(1, 8))
        lines.extend(("pad", i, l) for l in range(1, 8))
        edges.update((("pad", i, p), ("pad", i, l)) for p, l in hole)
        edges.update({(point, ("pad", i, 7)), (("pad", i, 6), line)})
    assert all(n == 3 for n in Counter(p for p, _ in edges).values())
    assert all(n == 3 for n in Counter(l for _, l in edges).values())
    return points, lines, edges, pads


def position_pads(points, lines, edges, pads):
    """Find exact integer placements for the fixed demo. The proof handles all inputs."""
    points, lines = dict(points), dict(lines)
    source_points, source_lines, hole = fano_hole()
    u, v = line_basis(source_lines[7])
    p0 = source_points[6]
    source_presentation = u, v, p0
    rng = random.Random(15)
    for i, (point, line) in enumerate(pads):
        target_carrier = lines[line]
        r, s = line_basis(target_carrier)
        for _ in range(1000):
            d = combine(r, s, rng.randint(-29, 29), rng.randint(-29, 29))
            n = cross(points[point], tuple(rng.randint(-29, 29) for _ in range(3)))
            if not dot(n, d):
                continue
            w1, w2 = line_basis(n)
            x, y, z, w, k = (rng.randint(-29, 29) for _ in range(5))
            t1, t2, t3 = combine(w1, w2, x, y), combine(w1, w2, z, w), scale(k, d)
            if not dot(t1, cross(t2, t3)):
                continue
            pnew, lnew = change_frame(source_points, source_lines, source_presentation, (t1, t2, t3))
            all_p = points | {("pad", i, p): v for p, v in pnew.items()}
            all_l = lines | {("pad", i, l): v for l, v in lnew.items()}
            if membership(all_p, all_l, {(p, l) for p, l in edges if p in all_p and l in all_l}):
                points, lines = all_p, all_l
                break
        else:
            raise AssertionError("fixed certificate search ran out of trials")
    exact_incidence(points, lines, edges)
    return points, lines


def connected(points, lines, edges):
    adj = {("p", p): set() for p in points} | {("l", l): set() for l in lines}
    for p, l in edges:
        a, b = ("p", p), ("l", l)
        adj[a].add(b)
        adj[b].add(a)
    seen = {next(iter(adj))}
    pending = list(seen)
    while pending:
        for vertex in adj[pending.pop()] - seen:
            seen.add(vertex)
            pending.append(vertex)
    return len(seen) == len(adj)


def fano_missing_point():
    points, lines, hole = fano_hole()
    point_port = points.pop(6)
    assert dot(lines[7], point_port)
    ports = sorted({l for p, l in hole if p == 6} | {7})
    internal = {(p, l) for p, l in hole if p != 6}
    return points, lines, internal, ports


def three_edge_control():
    # Dualize the second copy. Its three point ports form a frame.
    points, lines, internal, ports = fano_missing_point()
    source = tuple(lines[port] for port in ports)
    assert dot(source[0], cross(source[1], source[2]))
    first_points = {("A", p): value for p, value in points.items()}
    first_lines = {("A", l): value for l, value in lines.items()}
    first_edges = {(("A", p), ("A", l)) for p, l in internal}
    second_edges = {(("B", l), ("B", p)) for p, l in internal}
    cut = {(("B", l), ("A", l)) for l in ports}
    edges = first_edges | second_edges | cut
    rng = random.Random(15)
    for _ in range(1000):
        target = tuple(cross(lines[l], tuple(rng.randint(-17, 17) for _ in range(3))) for l in ports)
        if not dot(target[0], cross(target[1], target[2])):
            continue
        moved_p, moved_l = change_frame(lines, points, source, target)
        all_p = first_points | {("B", p): value for p, value in moved_p.items()}
        all_l = first_lines | {("B", l): value for l, value in moved_l.items()}
        if membership(all_p, all_l, edges):
            break
    else:
        raise AssertionError("fixed three-edge certificate search ran out of trials")
    assert all(n == 3 for n in Counter(a for a, _ in edges).values())
    assert all(n == 3 for n in Counter(b for _, b in edges).values())
    for first, second in combinations(edges, 2):
        assert connected(all_p, all_l, edges - {first, second})
    assert not connected(all_p, all_l, edges - cut)
    return {"side_vertices": [13, 13], "cut_edges": len(cut), "edge_connectivity": 3,
            "exactly_realized": True}


def collinear_cut_control():
    a_points, a_lines, a_edges, a_ports = fano_missing_point()
    b_points, b_lines, b_edges = pappus_configuration()
    b_ports = (6, 7, 8)
    del b_lines[8]
    b_edges = {(p, l) for p, l in b_edges if l != 8}
    p, q, r = (b_points[i] for i in b_ports)
    assert dot(cross(p, q), r) == 0 and dot(cross(p, q), b_points[0]) != 0
    source = p, q, b_points[0]
    u, v, _ = adjugate(source)
    alpha, beta = dot(u, r), dot(v, r)
    a_points = {("A", p): value for p, value in a_points.items()}
    edges = {(("A", p), ("A", l)) for p, l in a_edges}
    edges.update((("B", p), ("B", l)) for p, l in b_edges)
    cut = {(("B", p), ("A", l)) for p, l in zip(b_ports, a_ports, strict=True)}
    edges.update(cut)

    def full_drawing(first, second, third):
        new_p, new_l = change_frame(b_points, b_lines, source, (first, second, third))
        all_p = a_points | {("B", p): value for p, value in new_p.items()}
        all_l = {("A", l): value for l, value in a_lines.items()}
        all_l.update({("B", l): value for l, value in new_l.items()})
        assert all(dot(all_p[p], all_l[l]) == 0 for p, l in edges)
        return all_p, all_l

    rng = random.Random(15)
    for _ in range(1000):
        carrier = tuple(rng.randint(-17, 17) for _ in range(3))
        x, y, z = (cross(a_lines[i], carrier) for i in a_ports)
        if cross(x, y) == ZERO or cross(x, z) == ZERO or cross(y, z) == ZERO:
            continue
        axis = next(e for e in BASIS if dot(carrier, e))
        u, v, _ = adjugate((x, y, axis))
        c, d = dot(u, z), dot(v, z)
        first, second = scale(c * beta, x), scale(d * alpha, y)
        third = tuple(rng.randint(-17, 17) for _ in range(3))
        if not dot(carrier, third):
            continue
        placed_p, placed_l = full_drawing(first, second, third)
        if membership(placed_p, placed_l, edges):
            break
    else:
        raise AssertionError("fixed collinear certificate search ran out of trials")

    wrong_image = next(a for a in a_points.values() if dot(carrier, a))
    colliding_p, colliding_l = full_drawing(first, second, wrong_image)
    assert not membership(colliding_p, colliding_l, edges)
    return {"vertices": len(placed_p) + len(placed_l), "cut_edges": len(cut),
            "exactly_realized": True, "collision_despite_all_edges": "rejected"}


def main():
    results = {}
    for n, name in ((7, "fano"), (8, "moebius-kantor")):
        points, lines, basis = cyclic_exterior(n)
        results[name] = analyze_cycle(cyclic_configuration(n), (0, 1, 2), (0, 1, n - 1),
                                      points, lines, basis)
    assert results["fano"]["roots"] == [["0", "1", False], ["1", "0", False]]
    assert results["moebius-kantor"]["discriminant"] == "-3"
    assert results["moebius-kantor"]["valid"] == 0

    # A rational exterior for the cyclic 9_3 structure. This freezes the
    # exterior, so it says nothing about rational realizability of the whole graph.
    cp, cl = (0, 1, 2), (0, 1, 8)
    exterior_p = {3: (2, 1, -2), 4: (1, 0, 0), 5: (0, 0, 1),
                  6: (0, 1, -2), 7: (1, 0, -1), 8: (0, 1, -1)}
    exterior_l = {2: (1, -2, 0), 3: (0, 2, 1), 4: (0, 1, 0),
                  5: (1, 0, 0), 6: (1, 2, 1), 7: (1, 1, 1)}
    golden = analyze_cycle(cyclic_configuration(9), cp, cl, exterior_p, exterior_l,
                           ((2, -1, 0), (0, 1, -2)))
    q = primitive_quadratic(tuple(map(Fraction, golden["quadratic"])))
    assert q == (1, 1, -1)
    assert golden["root_kind"] == "quadratic-irrational" and golden["valid"] == 2
    results["cyclic_nine_fixed_exterior"] = golden | {"primitive_quadratic": q,
                                                      "primitive_discriminant": 5}

    points, lines, edges = pappus_configuration()
    cp, cl = (0, 1, 6), (0, 3, 2)
    results["pappus"] = analyze_cycle(edges, cp, cl,
                                     {p: v for p, v in points.items() if p not in cp},
                                     {l: v for l, v in lines.items() if l not in cl},
                                     line_basis(lines[4]))
    assert results["pappus"]["valid"] != 0
    old_points, old_lines = points, lines
    reduced = edges - {(6, 8), (7, 8), (8, 8)}
    # Place the now isolated line generically. The three points may still be
    # collinear on their unnamed Pappus carrier.
    lines = old_lines | {8: (1, 101, 997)}
    assert membership(points, lines, reduced)
    out_p, out_l, completed, pads = complete_graph(points, lines, reduced)
    full_points, full_lines = position_pads(points, lines, completed, pads)
    assert set(out_p) == set(full_points) and set(out_l) == set(full_lines)
    assert all(full_points[p] == old_points[p] for p in old_points)
    assert all(full_lines[l] == lines[l] for l in lines)
    assert len(out_p) == len(out_l) == 30 and len(completed) == 90
    results["cubic_completion"] = {"input_points": len(points), "input_lines": len(lines),
                                   "pads": len(pads), "output_points": len(out_p),
                                   "output_lines": len(out_l), "output_edges": len(completed)}

    points, lines, edges = fano_hole()
    out_p, out_l, completed, pads = complete_graph(points, lines, edges)
    assert pads == [(6, 7)]
    position_pads(points, lines, completed, pads)
    cut = {(p, l) for p, l in completed if (p in points) != (l in lines)}
    assert len(out_p) == len(out_l) == 14 and cut == {(6, ("pad", 0, 7)), (("pad", 0, 6), 7)}
    results["two_edge_cut"] = {"side_vertices": [14, 14], "cut_edges": len(cut),
                               "exactly_realized": True}
    results["three_edge_cut"] = three_edge_control()
    results["collinear_cut"] = collinear_cut_control()
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

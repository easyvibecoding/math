"""Exact controls for sign changes and cycle closure in triangle-free configurations."""

from collections import deque
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement, product
import json
from random import Random

from verify_five_cut import stress_dimension
from verify_four_cut import adjacency, pieces, primitive, rational_piece
from verify_open15 import analyze_cycle, cross, cycle_lift, dot, guards, line_basis, membership


def pairings(labels):
    if not labels:
        yield ()
        return
    first, *rest = labels
    for second in rest:
        for tail in pairings([x for x in rest if x != second]):
            yield ((first, second), *tail)


def cremona_richmond():
    vectors = ((3, -1, 5), (5, 6, 4), (-1, 4, 3), (7, 0, -2), (-7, 0, 4), (-7, -9, -14))
    assert not any(map(sum, zip(*vectors, strict=True)))
    points = {(i, j): tuple(a + b for a, b in zip(vectors[i], vectors[j], strict=True))
              for i, j in combinations(range(6), 2)}
    triples = tuple(pairings(range(6)))
    lines = {i: cross(points[t[0]], points[t[1]]) for i, t in enumerate(triples)}
    return points, lines, {(p, i) for i, t in enumerate(triples) for p in t}


def gray_grid():
    coordinates = ((0, 1, 3), (0, 1, 4), (0, 1, 5))
    points = {p: (dot(p, (17, 11, 7)), dot(p, (2, 23, 37)), 1) for p in product(*coordinates)}
    triples = tuple(tuple(p for p in points if p[d] == x and p[e] == y)
                    for d, e in combinations(range(3), 2)
                    for x, y in product(coordinates[d], coordinates[e]))
    lines = {i: cross(points[t[0]], points[t[1]]) for i, t in enumerate(triples)}
    return points, lines, {(p, i) for i, t in enumerate(triples) for p in t}


def minimum_cycles(graph):
    """Horton cycles with symbolic integer edge weights as a tie break."""
    edges = sorted((v, w) for v in graph for w in graph[v] if v < w)
    base = 1 << len(edges)
    bit = {edge: 1 << i for i, edge in enumerate(edges)}
    candidates = set()
    for start in sorted(graph):
        distances = {start: 0}
        queue = [(0, start)]
        while queue:
            d, v = heappop(queue)
            if d != distances[v]:
                continue
            for w in sorted(graph[v]):
                to = d + base + bit[tuple(sorted((v, w)))]
                if w not in distances or to < distances[w]:
                    distances[w] = to
                    heappush(queue, (to, w))
        paths = {v: d % base for v, d in distances.items()}
        candidates.update(paths[v] ^ paths[w] ^ bit[v, w] for v, w in edges)
    pivots, chosen = {}, []
    for mask in sorted(candidates - {0}, key=lambda x: (x.bit_count(), x)):
        reduced = mask
        while reduced and reduced.bit_length() in pivots:
            reduced ^= pivots[reduced.bit_length()]
        if reduced:
            pivots[reduced.bit_length()] = reduced
            chosen.append(mask)
    assert len(chosen) == len(edges) - len(graph) + 1

    def ordered(mask):
        local = {}
        for i, (v, w) in enumerate(edges):
            if mask >> i & 1:
                local.setdefault(v, set()).add(w)
                local.setdefault(w, set()).add(v)
        assert all(len(neighbours) == 2 for neighbours in local.values())
        start = min(local)
        cycle = [start, min(local[start])]
        while (nxt := next(iter(local[cycle[-1]] - {cycle[-2]}))) != start:
            cycle.append(nxt)
        assert len(cycle) == len(local) and start[0] == 0
        for i, source in enumerate(cycle):
            dist = {source: 0}
            queue = deque([source])
            while queue:
                v = queue.popleft()
                for w in graph[v] - dist.keys():
                    dist[w] = dist[v] + 1
                    queue.append(w)
            assert all(dist[v] == min(abs(j - i), len(cycle) - abs(j - i))
                       for j, v in enumerate(cycle))
        return tuple(v[1] for v in cycle[::2]), tuple(v[1] for v in cycle[1::2])

    return [ordered(mask) for mask in chosen]


def parts(edges, points, lines, cycle):
    cp, cl = cycle
    p = {v: points[v] for v in sorted(points.keys() - set(cp))}
    l = {v: lines[v] for v in sorted(lines.keys() - set(cl))}
    carriers = tuple(next(a for a in l if (v, a) in edges) for v in cp)
    centers = tuple(next(b for b in p if (b, a) in edges) for a in cl)
    outside = {(v, a) for v, a in edges if v in p and a in l}
    return p, l, carriers, centers, outside


def return_data(follow):
    _, _, (a, c) = follow(1, 0)
    _, _, (b, d) = follow(0, 1)
    return a, b, c, d


def local_transport(points, lines, edges, cycle):
    cp, cl = cycle
    graph = adjacency(points, lines, edges)
    rays = {(k, v): p for k, space in enumerate((points, lines)) for v, p in space.items()}
    walk = [(k, v) for pair in zip(cp, cl, strict=True) for k, v in enumerate(pair)]
    answer = Fraction(1)
    for i, v in enumerate(walk):
        before, after = walk[i - 1], walk[(i + 1) % len(walk)]
        port, = graph[v] - {before, after}
        keep = [j for j in range(3) if j != next(k for k, x in enumerate(rays[v]) if x)]
        s, t = [rays[port][j] for j in keep]
        incoming = dot((-t, s), tuple(rays[before][j] for j in keep))
        outgoing = dot((-t, s), tuple(rays[after][j] for j in keep))
        assert incoming and outgoing
        answer *= Fraction(-outgoing, incoming)
    return answer


def det_product(points, lines, carriers, centers):
    determinant = 1
    for i, b in enumerate(centers):
        determinant *= dot(points[b], lines[carriers[i]]) * dot(points[b], lines[carriers[(i + 1) % len(carriers)]])
    return determinant


def basis_control(points, lines, edges):
    assert membership(points, lines, edges)
    graph = adjacency(points, lines, edges)
    assert all(len(nbs) == 3 for nbs in graph.values())
    cycles = minimum_cycles(graph)
    simple = identities = 0
    for cp, cl in cycles:
        p, l, carriers, centers, _ = parts(edges, points, lines, (cp, cl))
        u = points[cp[0]]
        v = next(w for w in line_basis(l[carriers[0]]) if any(cross(u, w)))
        follow = cycle_lift(edges, cp, cl, p, l, (u, v))
        a, b, c, d = return_data(follow)
        assert c == 0 and a
        assert a * d - b * c == det_product(p, l, carriers, centers)
        assert d / a == local_transport(points, lines, edges, (cp, cl))
        simple += int(a != d)
        identities += int(a == d and not b)
    h = stress_dimension(points, lines, edges)
    assert bool(simple) == (h == 0)
    p, l, carriers, centers, outside = parts(edges, points, lines, cycles[0])
    core = adjacency(p.keys() - set(centers), l.keys() - set(carriers),
                     {(v, a) for v, a in outside if v not in centers and a not in carriers})
    return cycles, {"girth": 2 * len(cycles[0][0]), "cycle_basis_size": len(cycles),
                    "simple_basis_cycles": simple, "scalar_basis_cycles": identities,
                    "stress_dimension": h, "shortest_cycle_core_components": len(list(pieces(core)))}


def parameter_chart(points, lines, edges):
    graph = adjacency(points, lines, edges)
    pending, order = set(graph), []
    while pending:
        vertex = min(pending, key=lambda v: (len(graph[v] & pending), v))
        parents = sorted(graph[vertex] & pending)
        assert len(parents) <= 2
        order.append((vertex, parents))
        pending.remove(vertex)
    old = {(k, v): ray for k, space in enumerate((points, lines)) for v, ray in space.items()}
    free = {v: (cross(old[v], old[parents[0]]) if parents else old[v])
            for v, parents in order if len(parents) < 2}

    def evaluate(parameters):
        known = {}
        for v, parents in reversed(order):
            if not parents:
                ray = parameters[v]
            elif len(parents) == 1:
                ray = cross(known[parents[0]], parameters[v])
            else:
                ray = cross(known[parents[0]], known[parents[1]])
            known[v] = primitive(ray)
        return ({v: known[0, v] for v in points}, {v: known[1, v] for v in lines})

    pp, ll = evaluate(free)
    assert all(pp[v] == primitive(ray) for v, ray in points.items())
    assert all(ll[v] == primitive(ray) for v, ray in lines.items())
    return free, evaluate


def change_sign(points, lines, edges, cycle):
    p, l, carriers, centers, exterior = parts(edges, points, lines, cycle)
    extra = (centers[0], carriers[0])
    assert extra not in exterior
    pp, ll = rational_piece(p, l, exterior | {extra}, Random(120511))
    assert membership(pp, ll, exterior | {extra})
    assert det_product(pp, ll, carriers, centers) == 0
    free, evaluate = parameter_chart(pp, ll, exterior)
    for vertex in sorted(free):
        for coordinate in range(3):
            for denominator in (32, 256, 2048):
                signs = []
                for sign in (-1, 1):
                    ray = list(free[vertex])
                    ray[coordinate] += Fraction(sign, denominator)
                    a, b = evaluate(free | {vertex: tuple(ray)})
                    if not membership(a, b, exterior):
                        break
                    value = det_product(a, b, carriers, centers)
                    signs.append((value > 0) - (value < 0))
                if len(signs) == 2 and signs[0] * signs[1] == -1:
                    return {"baseline": 0, "displacement": f"1/{denominator}", "determinant_signs": signs,
                            "extra_incidence": extra, "parameter_vertex": vertex, "coordinate": coordinate}
    raise AssertionError("the added incidence did not switch sign in the exact replay")


def polynomial_remainder(follow, edges, prime):
    a, b, c, d = return_data(follow)
    delta = (d - a) ** 2 + 4 * b * c

    def reduce(x):
        q = Fraction(x)
        return q.numerator * pow(q.denominator, -1, prime) % prime

    # t^2 = -linear*t - constant in the quadratic quotient.
    inverse = pow(reduce(-b), -1, prime)
    constant, linear = reduce(c) * inverse % prime, reduce(d - a) * inverse % prime

    def multiply(pair, other):
        x, y = pair
        z, w = other
        top = y * w
        return (x * z - constant * top) % prime, (x * w + y * z - linear * top) % prime

    fibres = [tuple(guards(*follow(1, t)[:2], edges)) for t in (-1, 0, 1)]
    value = (1, 0)
    for left, middle, right in zip(*fibres, strict=True):
        total = (0, 0)
        for u, v, w in zip(left, middle, right, strict=True):
            square = (reduce(u) + reduce(w)) * ((prime + 1) // 2) - reduce(v)
            slope = (reduce(w) - reduce(u)) * ((prime + 1) // 2)
            coord = ((reduce(v) - constant * square) % prime, (slope - linear * square) % prime)
            total = tuple((x + y) % prime for x, y in zip(total, multiply(coord, coord), strict=True))
        value = multiply(value, total)
    return delta, value


def find_elliptic_certificate(points, lines, edges, cycle):
    p, l, carriers, _, exterior = parts(edges, points, lines, cycle)
    rng = Random(120523)
    prime = 1000003
    for attempt in range(1, 101):
        pp, ll = rational_piece(p, l, exterior, rng)
        follow = cycle_lift(edges, *cycle, pp, ll, line_basis(ll[carriers[0]]))
        try:
            delta, residue = polynomial_remainder(follow, edges, prime)
        except ValueError:
            continue
        if delta < 0 and any(residue):
            return {"attempt": attempt, "sample_real_roots": 0, "prime": prime,
                    "guard_remainder": list(residue), "discriminant_sign": -1}
    raise AssertionError("the bounded negative-discriminant control did not find a nonzero guard remainder")


def gray_regular_completion(points, lines, edges):
    cp = ((0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0))
    cl = tuple(next(a for a in lines if (v, a) in edges and (cp[(i + 1) % len(cp)], a) in edges)
               for i, v in enumerate(cp))
    p, l, carriers, _, exterior = parts(edges, points, lines, (cp, cl))
    pp, ll = rational_piece(p, l, exterior, Random(120522))
    result = analyze_cycle(edges, cp, cl, pp, ll, line_basis(ll[carriers[0]]))
    assert result["root_kind"] == "quadratic-irrational" and result["valid"] == 2
    return {"root_kind": result["root_kind"], "faithful_simple_roots": result["valid"]}


def check_three_component_root_pairs():
    # Three fields provide at most six labels, with repeated roots allowed.
    choices = tuple(combinations_with_replacement(range(6), 2))
    triangles = 0
    for fields in product(choices, repeat=3):
        parameters = []
        for a, b in combinations(fields, 2):
            shared = set(a) & set(b)
            if len(shared) != 1:
                break
            r, = shared
            other_a = a[1] if a[0] == r else a[0]
            other_b = b[1] if b[0] == r else b[0]
            if other_a == other_b:
                break
            parameters.append({other_a, other_b})
        if len(parameters) == 3:
            triangles += 1
            assert all(a & b for a, b in combinations(parameters, 2))
    return {"root_triples": len(choices) ** 3, "valid_triangles": triangles}


def main():
    cp, cl, ce = cremona_richmond()
    cycles, cremona = basis_control(cp, cl, ce)
    assert cremona["girth"] == 8 and cremona["stress_dimension"] == 0
    gp, gl, ge = gray_grid()
    _, gray = basis_control(gp, gl, ge)
    assert gray["girth"] == 8 and gray["stress_dimension"] == 1
    print(json.dumps({"cremona_richmond": cremona, "gray_grid": gray,
                      "added_incidence_switch": change_sign(cp, cl, ce, cycles[0]),
                      "elliptic_identity_test": find_elliptic_certificate(cp, cl, ce, cycles[0]),
                      "gray_after_changing_exterior": gray_regular_completion(gp, gl, ge),
                      "three_component_combinatorics": check_three_component_root_pairs()},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Construct and independently check rational line orders for connected subcubic graphs."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, count, product
import json


def make_graph(vertex_count, edges):
    graph = {v: set() for v in range(vertex_count)}
    for u, v in edges:
        assert u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)
    return graph


def meeting(line, other):
    slope, offset = line
    other_slope, other_offset = other
    x = Fraction(other_offset - offset, slope - other_slope)
    return x, slope * x + offset


def crossings(lines):
    return [meeting(left, right) for left, right in combinations(lines, 2)]


def new_line_is_generic(line, old_lines, points):
    slope, offset = line
    return (all(slope != previous[0] for previous in old_lines) and
            all(y != slope * x + offset for x, y in points))


def check(graph, nominations, lines):
    if graph.keys() != lines.keys():
        return False
    if len({line[0] for line in lines.values()}) != len(lines):
        return False
    points = crossings(list(lines.values()))
    if len(set(points)) != len(points):
        return False
    for v, singled_out in nominations.items():
        xs = {u: meeting(lines[u], lines[v])[0] for u in graph[v]}
        a, b = (xs[u] for u in graph[v] if u != singled_out)
        if not (xs[singled_out] < min(a, b) or xs[singled_out] > max(a, b)):
            return False
    return True


def interval_samples(low, high):
    for k in count(1):
        if low is None and high is None:
            yield Fraction(k)
        elif low is None:
            yield high - k
        elif high is None:
            yield low + k
        else:
            yield low + (high - low) / (k + 1)


def build_two_order(graph, orders):
    hanging = set(graph)
    removal = []
    while hanging:
        vertex = next(v for v in sorted(hanging) if len(graph[v] & hanging) <= 2)
        removal.append(vertex)
        hanging.remove(vertex)
    lines = {}
    orientations = {}
    for v in reversed(removal):
        previous = list(lines.values())
        old_crossings = crossings(previous)
        old_crossing_set = set(old_crossings)
        neighbors = [u for u in orders[v] if u in lines]

        def choices(u):
            oriented_parameters = {
                w: orientations[u] * meeting(lines[w], lines[u])[0]
                for w in orders[u] if w in lines
            }
            here = orders[u].index(v)
            lower = (oriented_parameters[w] for w in orders[u][:here] if w in oriented_parameters)
            upper = (oriented_parameters[w] for w in orders[u][here + 1:] if w in oriented_parameters)
            low = max(lower, default=None)
            high = min(upper, default=None)
            slope, offset = lines[u]
            for parameter in interval_samples(low, high):
                x = orientations[u] * parameter
                point = x, slope * x + offset
                if point not in old_crossing_set:
                    yield point

        if len(neighbors) == 2:
            p = next(choices(neighbors[0]))
            for q in choices(neighbors[1]):
                if p[0] == q[0]:
                    continue
                slope = (q[1] - p[1]) / (q[0] - p[0])
                candidate = slope, p[1] - slope * p[0]
                if new_line_is_generic(candidate, previous, old_crossings):
                    lines[v] = candidate
                    orientations[v] = 1 if p[0] < q[0] else -1
                    break
        elif neighbors:
            p = next(choices(neighbors[0]))
            for m in count():
                candidate = Fraction(m), p[1] - m * p[0]
                if new_line_is_generic(candidate, previous, old_crossings):
                    lines[v] = candidate
                    orientations[v] = 1
                    break
        else:
            slope = next(Fraction(m) for m in count() if all(m != line[0] for line in previous))
            offset = next(Fraction(b) for b in count() if all(b != y - slope * x for x, y in old_crossings))
            lines[v] = slope, offset
            orientations[v] = 1
    for v in graph:
        assert [u for _, u in sorted((orientations[v] * meeting(lines[u], lines[v])[0], u)
                                     for u in graph[v])] == list(orders[v])
    return lines


def build_far(graph, nominations, lines, v, fixed):
    required = {}
    for u in fixed:
        singled_out = nominations[u]
        mate = next(iter(graph[u] - {singled_out, v}))
        a = meeting(lines[u], lines[mate])[0]
        b = meeting(lines[u], lines[singled_out])[0]
        required[u] = 1 if a > b else -1
    slopes = sorted(line[0] for line in lines.values())
    # All leading-order comparisons are constant within each open slope interval.
    slope_candidates = [slopes[0] - 1, slopes[-1] + 1]
    slope_candidates.extend((a + b) / 2 for a, b in zip(slopes, slopes[1:]))
    old_crossings = crossings(list(lines.values()))
    for slope, direction in product(slope_candidates, (-1, 1)):
        leading = {u: direction / (lines[u][0] - slope) for u in graph[v]}
        if any(leading[u] * sign <= 0 for u, sign in required.items()):
            continue
        ordered = sorted(leading, key=leading.__getitem__)
        if v in nominations and ordered[1] == nominations[v]:
            continue
        bounds = [Fraction(0)]
        constant = {u: -lines[u][1] / (lines[u][0] - slope) for u in graph[v]}
        for u in graph[v]:
            bounds.extend((meeting(lines[u], lines[w])[0] - constant[u]) / leading[u]
                          for w in graph[u] - {v})
        bounds.extend((constant[a] - constant[b]) / (leading[b] - leading[a])
                      for a, b in combinations(ordered, 2))
        bounds.extend(direction * (y - slope * x) for x, y in old_crossings)
        lines[v] = slope, direction * (max(bounds) + 1)
        assert check(graph, nominations, lines)
        return lines
    raise AssertionError('no far-line direction in an applicable case')


def cycle_partition(graph, matching):
    unvisited = set(graph)
    cycles = []
    while unvisited:
        start = min(unvisited)
        cycle = []
        u = start
        predecessor = None
        while u in unvisited:
            unvisited.remove(u)
            cycle.append(u)
            next_u = min(graph[u] - {matching[u], predecessor})
            predecessor, u = u, next_u
        assert u == start and len(cycle) >= 3
        cycles.append(cycle)
    return cycles


def build_polygons(graph, matching):
    positions = {}
    base = {}
    polygon = {}
    last_parameter = 0
    for j, cycle in enumerate(cycle_partition(graph, matching)):
        for i, v in enumerate(cycle):
            polygon[v] = j
            neighbors = [(cycle[i - 1], cycle[i - 1]), (v, cycle[(i + 1) % len(cycle)])]
            new_sides = [(side, positions[corner]) for side, corner in neighbors if corner in positions]
            old_lines = list(base.values())
            old_crossings = crossings(old_lines)
            for t in count(last_parameter + 1):
                # Secants of (t,t^2) have slope t+s and offset -ts.
                extension = {side: (Fraction(t + s), Fraction(-t * s)) for side, s in new_sides}
                if all(new_line_is_generic(line, old_lines, old_crossings) for line in extension.values()):
                    positions[v] = t
                    last_parameter = t
                    base.update(extension)
                    break
    # Two newly completed sides meet at their new parabola vertex, which no old secant contains.
    assert len(set(crossings(list(base.values())))) == len(graph) * (len(graph) - 1) // 2
    enough = max((last_parameter * abs(m1 - m2) + abs(b1 - b2)
                  for (m1, b1), (m2, b2) in combinations(base.values(), 2)), default=0)
    for scale in count(int(enough) + 1):
        lines = {v: (slope, offset + scale * polygon[v]) for v, (slope, offset) in base.items()}
        if check(graph, matching, lines):
            return lines


def subcubic_component(graph, nominations):
    assert all(len(neighbors) <= 3 for neighbors in graph.values())
    assert all(len(graph[v]) == 3 and u in graph[v] for v, u in nominations.items())

    def two_order_excluding(v=None):
        residual = {u: neighbors - {v} for u, neighbors in graph.items() if u != v}
        orders = {}
        for u, neighbors in residual.items():
            singled_out = nominations.get(u)
            orders[u] = sorted(neighbors - {singled_out})
            if singled_out in neighbors:
                orders[u].append(singled_out)
        return build_two_order(residual, orders)

    if any(len(neighbors) < 3 for neighbors in graph.values()):
        return '2-degenerate', two_order_excluding()
    for v, neighbors in graph.items():
        fixed = [u for u in neighbors if nominations.get(u) not in (None, v)]
        if v not in nominations and len(fixed) <= 2:
            return 'far-unrestricted', build_far(graph, nominations, two_order_excluding(v), v, fixed)
        if v in nominations and len(fixed) <= 1:
            return 'far-at-most-one-fixed', build_far(graph, nominations, two_order_excluding(v), v, fixed)
        if v in nominations and len(fixed) == 2 and nominations[v] in fixed:
            return 'far-own-singleton-fixed', build_far(graph, nominations, two_order_excluding(v), v, fixed)
    assert set(nominations) == set(graph) and all(nominations[u] == v for v, u in nominations.items())
    return 'reciprocal-polygons', build_polygons(graph, nominations)


def center_at_separator(lines, center, left, right):
    slope, offset = lines[center]
    x_left = meeting(lines[left], lines[center])[0]
    x_right = meeting(lines[right], lines[center])[0]
    sign = 1 if x_left < x_right else -1
    unavailable = {sign * meeting(line, lines[center])[0] for v, line in lines.items() if v != center}
    cut = next(x for x in interval_samples(sign * x_left, sign * x_right) if x not in unavailable)
    return {v: (sign * (m - slope), b - offset + cut * sign * (m - slope))
            for v, (m, b) in lines.items()}


def glued_block_control():
    # Two copies of K4 with one subdivided edge, sharing the subdivision vertex.
    pieces = []
    full = {v: set() for v in range(9)}
    nominations = {}
    for inner in ((1, 2, 3, 4), (5, 6, 7, 8)):
        first, second = inner[:2]
        edges = [edge for edge in combinations(inner, 2) if edge != (first, second)]
        edges.extend([(0, first), (0, second)])
        graph = {v: set() for v in (0,) + inner}
        for a, b in edges:
            graph[a].add(b)
            graph[b].add(a)
            full[a].add(b)
            full[b].add(a)
        requested = {u: min(graph[u]) for u in inner}
        nominations.update(requested)
        _, lines = subcubic_component(graph, requested)
        pieces.append(center_at_separator(lines, 0, first, second))
    stationary, movable = pieces
    x_stationary = {-b / m for v, (m, b) in stationary.items() if v != 0}
    scale = next(s for s in count(1)
                 if all(-s * b / m not in x_stationary for v, (m, b) in movable.items() if v != 0))
    for height_scale in count(1):
        lines = stationary | {v: (height_scale * m / scale, height_scale * b)
                              for v, (m, b) in movable.items() if v != 0}
        if check(full, nominations, lines):
            xs = [meeting(lines[0], lines[v])[0] for v in (1, 5, 2, 6)]
            assert max(xs[:2]) < min(xs[2:])
            assert min(map(len, full.values())) == 3
            return {'3_core_vertices': len(full), 'cut_line_x': [str(x) for x in xs]}


def self_test():
    complete_four = make_graph(4, combinations(range(4), 2))
    k4_patterns = Counter()
    representative = {}
    for choices in product(*(tuple([None] + sorted(complete_four[v])) for v in complete_four)):
        nominations = {v: u for v, u in enumerate(choices) if u is not None}
        method, lines = subcubic_component(complete_four, nominations)
        assert check(complete_four, nominations, lines)
        k4_patterns[method] += 1
        representative.setdefault(method, (nominations, lines))

    prism = make_graph(6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)])
    reciprocal = {v: (v + 3) % 6 for v in range(6)}
    method, lines = subcubic_component(prism, reciprocal)
    assert method == 'reciprocal-polygons' and check(prism, reciprocal, lines)
    ladder = make_graph(8, [(i, i + 2) for i in range(6)] + [(i, i + 1) for i in range(0, 8, 2)])
    nominations = {i: min(ladder[i]) for i in ladder if len(ladder[i]) == 3}
    method, ladder_lines = subcubic_component(ladder, nominations)
    assert method == '2-degenerate' and check(ladder, nominations, ladder_lines)
    known, complete_lines = representative['far-own-singleton-fixed']
    middle_of_zero = sorted((meeting(complete_lines[0], complete_lines[u])[0], u)
                            for u in complete_four[0])[1][1]
    assert not check(complete_four, known | {0: middle_of_zero}, complete_lines)
    print(json.dumps({'k4_exact': dict(k4_patterns),
                      'prism_cross_polygon': {v: [str(x) for x in line] for v, line in lines.items()},
                      'ladder': 'verified', 'corrupted_nomination': 'rejected',
                      'glued_order_four': glued_block_control()}, indent=2, sort_keys=True))


if __name__ == '__main__':
    self_test()

"""Verify degree-four arithmetic circuits with complemented wires over Q."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, count, product
import json
from math import isqrt

from verify_degree_four import integral_ray
from verify_chain import add, avoid, choose_change, cross, dot, exact_incidence, faithful, scale


def multiplication(x, y):
    points = {"a": (1, 0, 0), "b": (0, 1, 0), "c": (0, 0, 1),
              "i": (0, 1, 1), "j": (1, 0, 1), "k": (1, -1, 0),
              "x": (0, 1, x), "y": (y, 0, 1), "z": (x * y, -1, 0)}
    rows = {"a": "bcix", "b": "cajy", "c": "bakz", "ref": "ijk", "value": "xyz"}
    return points, rows, {p: rows[p] for p in "abc"}, "x"


def constant_two():
    points = {
        "o": (0, 0, 1), "e": (1, 0, 0), "n": (0, 1, 0),
        "i": (1, 0, 1), "j": (0, 1, 1), "d": (1, -1, 0),
        "t": (1, 1, 1), "b": (2, 0, 1),
    }
    rows = {"base": "oeib", "left": "onj", "horizon": "end", "vertical": "int",
            "horizontal": "jet", "slope": "ijd", "output": "tdb"}
    return points, rows, {"a": "oeib"}, "b"


def copy(value):
    points = {"center": (0, 0, 1)}
    rows, ports = {}, {}
    for j, port in enumerate("abc"):
        points.update({port + str(i): (u, v, j * (u + v))
                       for i, (u, v) in enumerate(((1, 0), (0, 1), (1, 1), (1, value)))})
        rows[port] = ports[port] = tuple(port + str(i) for i in range(4))
    for i in range(4):
        rows[str(i)] = ("center", "a" + str(i), "b" + str(i), "c" + str(i))
    return points, rows, ports, "a0"


def place_cell(name, cell, points, lines, edges):
    coords, rows, ports, rail_pin = cell
    local_points = {(name, p): integral_ray(v) for p, v in coords.items()}
    local_lines = {(name, line): integral_ray(cross(*(coords[p] for p in row[:2])))
                   for line, row in rows.items()}
    local_edges = {((name, p), (name, line)) for line, row in rows.items() for p in row}
    exact_incidence(local_points, local_lines, local_edges)
    if points:
        _, _, _, local_points, local_lines = choose_change(points, lines, local_points, local_lines)
    points.update(local_points)
    lines.update(local_lines)
    edges.update(local_edges)
    return {p: tuple((name, k) for k in pins) for p, pins in ports.items()}, (name, rail_pin)


def port_frame(pins):
    zero, infinity, one, value = pins
    i, j = next((i, j) for i, j in combinations(range(3), 2)
                if zero[i] * infinity[j] != zero[j] * infinity[i])
    minor = zero[i] * infinity[j] - zero[j] * infinity[i]

    def coefficients(p):
        return (Fraction(p[i] * infinity[j] - p[j] * infinity[i], minor),
                Fraction(zero[i] * p[j] - zero[j] * p[i], minor))

    a, b = coefficients(one)
    c, d = coefficients(value)
    return scale(a, zero), scale(b, infinity), a * d / (b * c)


def place_wire(name, source, target, points, lines, edges):
    p0, p_inf, value = port_frame([points[k] for k in source])
    q0, q_inf, other = port_frame([points[k] for k in target])
    assert value == other
    tau = next(k for k in count(2) if k != value)
    p_slope = add(p0, scale(tau, p_inf))
    q_slope = add(q0, scale(tau, q_inf))
    params = (0, -1, Fraction(1, tau - 1), value / (tau - value))

    def p(t):
        return add(p0, scale(t, p_slope))

    def q(t):
        return add(q0, scale(t, q_slope))

    direct = [cross(points[i], points[j]) for i, j in zip(source, target, strict=True)]
    meet = cross(*direct[:2])
    needs_two_centers = any(dot(meet, line) != 0 for line in direct[2:])
    left, right, middle = (name, "left"), (name, "right"), (name, "middle")
    carrier = (name, "carrier")
    local_edges = set()
    for i, (u, v) in enumerate(zip(source, target, strict=True)):
        mark = (*middle, i)
        local_edges.add((mark, carrier))
        local_edges.update((k, (*left, i)) for k in (u, left, mark))
        local_edges.update((k, (*right, i)) for k in (v, right, mark))

    for radius in count(1):
        candidates = product(range(-radius, radius + 1), repeat=3)
        for a, b, lam in candidates:
            if (max(abs(a), abs(b), abs(lam)) != radius or a == b or lam == 0
                    or a in params or b in params):
                continue
            p_center = add(p(b), scale(lam, q(b)))
            q_center = add(p(a), scale(lam, q(a)))
            new_points = {left: p_center, right: q_center}
            new_lines = {carrier: cross(p(a), q(b))}
            for i, t in enumerate(params):
                new_points[(*middle, i)] = add(scale(b - t, p(a)), scale(-lam * (t - a), q(b)))
                new_lines[(*left, i)] = cross(p_center, points[source[i]])
                new_lines[(*right, i)] = cross(q_center, points[target[i]])
            if any(not any(v) for v in (*new_points.values(), *new_lines.values())):
                continue
            new_points = {k: integral_ray(v) for k, v in new_points.items()}
            new_lines = {k: integral_ray(v) for k, v in new_lines.items()}
            all_points, all_lines = points | new_points, lines | new_lines
            if (len(set(all_points.values())) != len(all_points)
                    or len(set(all_lines.values())) != len(all_lines)):
                continue
            added = {(k, l) for k, v in new_points.items()
                     for l, n in all_lines.items() if dot(v, n) == 0}
            added.update((k, l) for k, v in points.items()
                         for l, n in new_lines.items() if dot(v, n) == 0)
            if added == local_edges:
                points.update(new_points)
                lines.update(new_lines)
                edges.update(local_edges)
                return [a, b, lam], needs_two_centers


def place_rail(pins, points, lines, edges):
    previous = None
    for i, pin in enumerate(pins):
        old = (pin,) if previous is None else (pin, previous)
        normals = list(lines.values())
        for p in old:
            normals.extend(cross(points[p], q) for k, q in points.items() if k != p)
        rail = ("rail", i)
        points[rail] = integral_ray(avoid(normals))
        for j, p in enumerate(old):
            wire = ("rail", i, j)
            lines[wire] = integral_ray(cross(points[rail], points[p]))
            edges.update(((rail, wire), (p, wire)))
        previous = rail


def verify_circuit(y):
    x = 2
    total = x + y
    split = Fraction(x, total)
    assert 0 < split < 1
    y_name = "x" if y == x else "y"
    product_name = "sum" if x * y == total else "product"
    signals = {"x": x, y_name: y, "sum": total, product_name: x * y, "split": split}
    cells = {
        "constant": constant_two(),
        "sum-left": multiplication(total, split),
        "sum-right": multiplication(total, 1 - split),
        "product": multiplication(x, y),
    }
    occurrences = {
        "x": [("constant", "a", False)],
        "split": [("sum-left", "b", False), ("sum-right", "b", True)],
    }
    operations = {
        "sum-left": (("a", "sum"), ("c", "x")),
        "sum-right": (("a", "sum"), ("c", y_name)),
        "product": (("a", "x"), ("b", y_name), ("c", product_name)),
    }
    for cell, ports in operations.items():
        for port, signal in ports:
            occurrences.setdefault(signal, []).append((cell, port, False))

    connections = []
    for signal, uses in occurrences.items():
        previous = None
        for i, (cell, port, reverse) in enumerate(uses):
            relay = (signal, i)
            cells[relay] = copy(signals[signal])
            if previous is not None:
                connections.append(((previous, "b"), (relay, "a"), False))
            connections.append(((relay, "c"), (cell, port), reverse))
            previous = relay

    points, lines, edges = {}, {}, set()
    port_labels, ray_pins = {}, []
    for name, geometry in cells.items():
        ports, rail_pin = place_cell(name, geometry, points, lines, edges)
        port_labels.update({(name, key): refs for key, refs in ports.items()})
        ray_pins.append(rail_pin)
    parameters, nonperspective, complements = [], 0, 0
    for i, (source, target, reverse) in enumerate(connections):
        pins = port_labels[target]
        if reverse:
            unflipped = port_frame([points[pin] for pin in pins])[2]
            pins = (pins[2], pins[1], pins[0], pins[3])
            flipped = port_frame([points[pin] for pin in pins])[2]
            assert unflipped == 1 - split and flipped == split
            complements += 1
        params, needs_two = place_wire(i, port_labels[source], pins, points, lines, edges)
        parameters.append(params)
        nonperspective += needs_two
    assert nonperspective > 0
    assert complements == 1 and len(connections) >= len(cells)
    place_rail(ray_pins, points, lines, edges)
    exact_incidence(points, lines, edges)
    point_degrees, line_degrees = Counter(p for p, _ in edges), Counter(n for _, n in edges)
    assert max(point_degrees.values()) == 4
    assert max(line_degrees.values()) == 4
    neighbors = defaultdict(set)
    for p, n in edges:
        neighbors[("P", p)].add(("L", n))
        neighbors[("L", n)].add(("P", p))
    reached, pending = set(), [next(iter(neighbors))]
    while pending:
        next_vertex = pending.pop()
        if next_vertex not in reached:
            reached.add(next_vertex)
            pending.extend(neighbors[next_vertex] - reached)
    assert len(reached) == len(points) + len(lines)
    return {"summands": [x, y], "sum": total, "product": x * y, "split": str(split),
            "cells": len(cells), "vertices": len(reached), "edges": len(edges),
            "maximum_degree": 4, "two_center_connections": len(connections),
            "complemented_connections": complements,
            "connections_not_single_projections": nonperspective,
            "wire_parameters": parameters, "faithful_shear": list(faithful(points, lines, edges))}


def verify_rational_slack():
    coords = (Fraction(57, 4), Fraction(9, 4))
    intervals = (4, 2)
    weight = 3
    left = sum(weight**2 * (2 * x**2 + 2 * a * (a + 1))
               for x, a in zip(coords, intervals, strict=True))
    right = sum(weight**2 * 2 * (2 * a + 1) * x for x, a in zip(coords, intervals, strict=True))
    slack = left - right - 2
    denominator = slack.denominator
    radicand = slack.numerator * denominator
    pairs = {}
    for a in range(isqrt(radicand) + 1):
        for b in range(a, isqrt(radicand - a * a) + 1):
            pairs.setdefault(a * a + b * b, (a, b))
    a, b, c, d = next((*ab, *pairs[radicand - subtotal]) for subtotal, ab in pairs.items()
                       if radicand - subtotal in pairs)
    p = tuple(2 + Fraction(u, denominator) for u in (a, b, c, d))
    assert left + sum(4 * u for u in p) == right + 2 + sum(u**2 + 4 for u in p)
    return {"interval_starts": list(intervals), "rational_surplus": str(slack),
            "square_roots": [str(u - 2) for u in p]}


if __name__ == "__main__":
    print(json.dumps({"arithmetic_circuits": [verify_circuit(2), verify_circuit(3)],
                      "prefix_constraint": verify_rational_slack()},
                     indent=2))

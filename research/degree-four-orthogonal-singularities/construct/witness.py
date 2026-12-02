"""Build and check the finite X(1-X)=Y(1-Y) projective node witness."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import sys


RESEARCH = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(RESEARCH / "bounded-degree-orthogonality"))

from verify_bounded_arithmetic import (  # noqa: E402
    copy, multiplication, place_cell, place_wire, port_frame,
)
from verify_chain import (  # noqa: E402
    add, change_normal, change_point, cross, dot, exact_incidence, faithful, scale,
)


HALF = Fraction(1, 2)
CELLS = {
    "product_x": multiplication(HALF, HALF),
    "product_y": multiplication(HALF, HALF),
    "copy_x": copy(HALF),
    "copy_y": copy(HALF),
}
# The last field interchanges the destination's zero and one pins.
WIRES = (
    ("copy_x", "a", "product_x", "a", False),
    ("copy_x", "b", "product_x", "b", True),
    ("copy_y", "a", "product_y", "a", False),
    ("copy_y", "b", "product_y", "b", True),
    ("product_x", "c", "product_y", "c", False),
)


def chart_for_port(pins):
    """Use fixed finite projective parameters for the node neighborhood."""
    p0, pinfinity, value = port_frame(pins)
    tau = 2
    assert value != tau
    slope = add(p0, scale(tau, pinfinity))
    return lambda t: add(p0, scale(t, slope))


def coefficient_ratio(first, second, value):
    i, j = next((i, j) for i, j in combinations(range(3), 2)
                if first[i] * second[j] != first[j] * second[i])
    left = value[i] * second[j] - value[j] * second[i]
    right = first[i] * value[j] - first[j] * value[i]
    assert left != 0 and right != 0
    return Fraction(right, left)


def verify_wire_chart(points, lines, source, target, carriers, index, parameters):
    p = chart_for_port([points[k] for k in source])
    q = chart_for_port([points[k] for k in target])
    a, b, lam = parameters
    value = port_frame([points[k] for k in source])[2]
    assert value == port_frame([points[k] for k in target])[2]
    marked = {0, -1, 1, value / (2 - value)}
    assert a != b and lam != 0
    assert a not in marked and b not in marked
    assert cross(p(a), q(a)) != (0, 0, 0)
    assert cross(p(b), q(b)) != (0, 0, 0)
    old_left, old_right = (lines[name] for name in carriers)
    assert dot(p(a), old_right) != 0 and dot(q(b), old_left) != 0
    assert all(dot(points[index, side], normal) != 0
               for side in ("left", "right")
               for normal in (old_left, old_right, lines[index, "carrier"]))
    assert cross(lines[index, "carrier"], cross(p(a), q(b))) == (0, 0, 0)
    assert cross(points[index, "left"], add(p(b), scale(lam, q(b)))) == (0, 0, 0)
    assert cross(points[index, "right"], add(p(a), scale(lam, q(a)))) == (0, 0, 0)
    assert coefficient_ratio(p(b), q(b), points[index, "left"]) == lam


def verify_cell_charts(points, lines, ports):
    for name, (_, _, declared_ports, _) in CELLS.items():
        if name.startswith("product_"):
            a, b, c = (points[name, p] for p in "abc")
            assert dot(a, cross(b, c)) != 0
        else:
            assert all(dot(points[name, "center"], lines[name, p]) != 0 for p in "abc")
        for port in declared_ports:
            expected = Fraction(1, 4) if name.startswith("product_") and port == "c" else HALF
            assert port_frame([points[k] for k in ports[name, port]])[2] == expected


def modular_jacobian_rank(rays, edges, prime):
    fixed = [next(j for j, value in enumerate(ray) if value) for ray in rays]
    variables = [
        tuple(axis for axis in range(3) if axis != fix) for fix in fixed
    ]
    rows = []
    for u, v in edges:
        row = [0] * (2 * len(rays))
        for end, other in ((u, v), (v, u)):
            for j, axis in enumerate(variables[end]):
                row[2 * end + j] = rays[other][axis] % prime
        rows.append(row)

    rank = 0
    for col in range(2 * len(rays)):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        source = rows[rank]
        inverse = pow(source[col], -1, prime)
        for i in range(rank + 1, len(rows)):
            row = rows[i]
            if row[col]:
                multiplier = row[col] * inverse % prime
                row[col:] = [(a - multiplier * b) % prime
                             for a, b in zip(row[col:], source[col:], strict=True)]
        rank += 1
    return rank


def assemble():
    points, lines, edges, ports = {}, {}, set(), {}
    for name, cell in CELLS.items():
        local_ports, _ = place_cell(name, cell, points, lines, edges)
        ports.update({(name, port): pins for port, pins in local_ports.items()})

    # Keep an independently specified combinatorial incidence table.
    wanted = {
        ((cell, pin), (cell, line))
        for cell, (_, rows, _, _) in CELLS.items()
        for line, pins in rows.items()
        for pin in pins
    }
    wire_parameters = []
    wire_charts = []
    for index, (source, outport, target, inport, complement) in enumerate(WIRES):
        left = ports[source, outport]
        right = ports[target, inport]
        if complement:
            right = right[2], right[1], right[0], right[3]
        for mark, (old_left, old_right) in enumerate(zip(left, right, strict=True)):
            middle = index, "middle", mark
            wanted.add((middle, (index, "carrier")))
            wanted.update((pin, (index, "left", mark))
                          for pin in (middle, old_left, (index, "left")))
            wanted.update((pin, (index, "right", mark))
                          for pin in (middle, old_right, (index, "right")))
        params, _ = place_wire(index, left, right, points, lines, edges)
        carriers = ((source, outport), (target, inport))
        verify_wire_chart(points, lines, left, right, carriers, index, params)
        wire_charts.append((left, right, carriers, index, params))
        wire_parameters.append(params)
    assert edges == wanted
    exact_incidence(points, lines, wanted)
    verify_cell_charts(points, lines, ports)

    t, s = faithful(points, lines, wanted)
    u, v = (1, t, t * t), (-t - t**4, 1, t * t)
    moved_points = {name: change_point(p, u, v, s) for name, p in points.items()}
    moved_lines = {name: change_normal(n, u, v, s) for name, n in lines.items()}
    verify_cell_charts(moved_points, moved_lines, ports)
    for left, right, carriers, index, (a, b, _) in wire_charts:
        p = chart_for_port([moved_points[k] for k in left])
        q = chart_for_port([moved_points[k] for k in right])
        lam = coefficient_ratio(p(b), q(b), moved_points[index, "left"])
        verify_wire_chart(moved_points, moved_lines, left, right, carriers, index, (a, b, lam))
    ray_list = [*moved_points.values(), *moved_lines.values()]
    point_ids = {name: i for i, name in enumerate(points)}
    line_ids = {name: i for i, name in enumerate(lines, len(points))}
    edge_list = sorted((point_ids[p], line_ids[n]) for p, n in wanted)
    assert len(ray_list) == len(set(ray_list)) == 143
    assert len(edge_list) == 232
    all_zeros = [(i, j) for i, j in combinations(range(len(ray_list)), 2)
                 if dot(ray_list[i], ray_list[j]) == 0]
    assert edge_list == all_zeros

    degrees = Counter(vertex for edge in edge_list for vertex in edge)
    assert max(degrees.values()) == 4
    neighbors = {
        vertex: {b if a == vertex else a for a, b in edge_list if vertex in (a, b)}
        for vertex in degrees
    }
    reach = {0}
    for _ in ray_list:
        reach |= {next_vertex for vertex in reach for next_vertex in neighbors[vertex]}
    assert len(reach) == len(ray_list)
    assert all(len(neighbors[a] & neighbors[b]) <= 1 for a, b in combinations(degrees, 2))
    ranks = {p: modular_jacobian_rank(ray_list, edge_list, p) for p in (1000003, 1000033)}
    assert set(ranks.values()) == {231}

    return {
        "version": "orthogonal-node-v1",
        "point_count": len(points),
        "line_count": len(lines),
        "maximum_degree": max(degrees.values()),
        "ambient_projective_dimension": 2 * len(ray_list),
        "smooth_parameter_dimension": 2 * 8 + 2 * 11 + 5 * 3,
        "local_dimension": 54,
        "tangent_dimension": 55,
        "modular_jacobian_ranks": ranks,
        "wire_parameters": wire_parameters,
        "faithful_shear": [t, s],
        "x_at_node": "1/2",
        "y_at_node": "1/2",
        "points": [list(key) for key in points],
        "lines": [list(key) for key in lines],
        "rays": ray_list,
        "edges": edge_list,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    payload = json.dumps(assemble(), indent=2) + "\n"
    if args.check is None:
        print(payload, end="")
    elif args.check.read_text() == payload:
        print("Verified 143 distinct faithful rays, 232 edges, degree four, and both Jacobian ranks.")
    else:
        parser.exit(1, "certificate does not match the exact rational construction\n")


if __name__ == "__main__":
    main()

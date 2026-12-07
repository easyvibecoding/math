"""Exact projective chart checks and a blocking path with a real control."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
GEOMETRY = runpy.run_path(str(HERE.parent /
    "seam-reuse/joint-bridges/reference-transfer/replay.py"))
require = GEOMETRY["require"]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y*w-z*v, z*u-x*w, x*v-y*u)


def combine(a, b, t):
    return tuple(x + t*y for x, y in zip(a, b, strict=True))


def normal(point):
    scale = next(z for z in point if z)
    return tuple(x / scale for x in point)


def sign(x):
    return (x > 0) - (x < 0)


def side_of_pair(p, q, w):
    i, j = next((i, j) for i, j in combinations(range(3), 2)
                if p[i]*q[j] != p[j]*q[i])
    return sign((w[i]*q[j] - w[j]*q[i]) * (p[i]*w[j] - p[j]*w[i]))


def arc_label(p, q, opposite):
    signs = {side_of_pair(p, q, w) for w in opposite}
    require(len(signs) == 1 and 0 not in signs, "alternating local blocks")
    return -signs.pop()


def arcs_of(points, blocks):
    edges = []
    for row in blocks.values():
        if len(row) != 2 or not all(row):
            continue
        for block, other in (row, row[::-1]):
            if len(block) == 2:
                p, q = block
                edges.append((p, q, arc_label(points[p], points[q], [points[v] for v in other])))
    return edges


def orientations(points, edges):
    neighbors = defaultdict(list)
    for p, q, edge_sign in edges:
        neighbors[p].append((q, edge_sign))
        neighbors[q].append((p, edge_sign))
    components = []
    missing = set(points)
    while missing:
        start = min(missing)
        label = {start: 1}
        work = [start]
        while work:
            p = work.pop()
            for q, rel in neighbors[p]:
                desired = rel * label[p]
                if q in label:
                    require(label[q] == desired, "negative sign product around a block cycle")
                else:
                    label[q] = desired
                    work.append(q)
        components.append(label)
        missing.difference_update(label)
    return components


def stable_shift(base, direction, normals):
    cap = F(1)
    for p in normals:
        v, w = dot(base, p), dot(direction, p)
        if v and w:
            cap = min(cap, abs(v/(2*w)))
    return combine(base, direction, cap)


def chart_cells(points):
    """Sample each full-dimensional dual arrangement cell up to global sign."""
    normals = list(points.values())
    if len(normals) < 2:
        h = normals[0] if normals else (1, 0, 0)
        return {tuple(sign(dot(h, p)) for p in normals): h}
    vertices = {normal(cross(a, b)) for a, b in combinations(normals, 2)}
    expected_cells = 1 + sum(sum(dot(v, p) == 0 for p in normals)-1 for v in vertices)
    cells = {}
    for vertex in sorted(vertices):
        incident = [p for p in normals if dot(vertex, p) == 0]
        for p in incident:
            d = cross(vertex, p)
            for tangent in (d, tuple(-x for x in d)):
                for side in (-1, 1):
                    lift = stable_shift(tangent, tuple(side*x for x in p), incident)
                    h = stable_shift(vertex, lift, normals)
                    signs = tuple(sign(dot(h, q)) for q in normals)
                    require(all(signs), "a sample landed on a dual boundary")
                    key = tuple(s*signs[0] for s in signs)
                    cells.setdefault(key, h)
    require(len(cells) == expected_cells, "dual cells failed the arrangement count")
    return cells


def verify_projective(points, blocks, lines):
    require(len({normal(p) for p in points.values()}) == len(points), "duplicate point")
    require(len({normal(l) for l in lines.values()}) == len(lines), "duplicate line")
    for v, point in points.items():
        incident = {name for name, l in lines.items() if not dot(l, point)}
        expected = {name for name, row in blocks.items() for b in row if v in b}
        require(incident == expected and len(incident) <= 2, "wrong projective incidence")
    crossings = {normal(cross(a, b)) for a, b in combinations(lines.values(), 2)}
    require(len(crossings) == len(lines)*(len(lines)-1)//2, "projective triple concurrence")


def complete_supports(points, central):
    blocks = {v: list(row) for v, row in central.items()}
    lines = {v: cross(*(points[name] for name in row[0])) for v, row in blocks.items()}
    usage = {v: sum(v in block for row in blocks.values() for block in row) for v in points}
    coordinate_axes = ((1,0,0), (0,1,0), (0,0,1))
    for name, p in points.items():
        if usage[name] != 1:
            continue
        basis = [cross(p, e) for e in coordinate_axes]
        u, v = next((u, v) for u, v in combinations(basis, 2) if any(cross(u, v)))
        forbidden = [q for label, q in points.items() if label != name]
        forbidden += [cross(a, b) for a, b in combinations(lines.values(), 2)]
        for i in range(len(forbidden)+1):
            l = combine(u, v, F(i))
            if all(dot(l, q) for q in forbidden):
                break
        else:
            raise ValueError("could not add a private receiving line")
        support = chr(ord("A") + len(lines))
        blocks[support] = [(name,)]
        lines[support] = l
    verify_projective(points, blocks, lines)
    return blocks, lines


def fixture(real):
    path = (((0,0,1), (1,0,1), (1,2,1), (3,3,1), (4,2,1)) if real else
            ((1,0,0), (1,1,1), (0,1,0), (-1,0,1), (-1,-1,0)))
    points = {str(i): tuple(map(F, p)) for i, p in enumerate(path)}
    central = {}
    for i, support in enumerate("ABCD"):
        u, v = str(i), str(i+1)
        labels = support + "L", support + "R"
        factors = (4, 5) if i == 3 else (2, 3)
        for name, t in zip(labels, factors):
            if real:
                direction = combine(points[v], points[u], -1)
                points[name] = combine(points[u], direction, F(t))
            else:
                points[name] = combine(points[u], points[v], F(-t))
        central[support] = [(u, v), labels]
    blocks, lines = complete_supports(points, central)
    return points, blocks, lines


def literal_positive(points, blocks, lines):
    affine = {name: (x/z, y/z) for name, (x,y,z) in points.items()}
    rows = {name: [tuple(row) for row in parts] for name, parts in blocks.items()}
    for name in sorted(blocks):
        if len(blocks[name]) == 2:
            GEOMETRY["pin_pair"](rows, lines, affine, name)
            continue
        point = affine[rows[name][0][0]]
        a, b, _ = lines[name]
        label = "private" + name
        for t in GEOMETRY["dyadics"]():
            proposal = point[0] + t*b, point[1] - t*a
            if proposal not in affine.values() and all(
                dot(other, (*proposal, 1)) for v, other in lines.items() if v != name
            ):
                affine[label] = proposal
                rows[name][0] += (label,)
                break
        else:
            raise ValueError("could not extend a one-mark receiver")
    private_receiver_count = sum(len(parts) == 1 for parts in blocks.values())
    expected = (len(affine), sum(map(len, rows.values())), 4, private_receiver_count)
    witness = GEOMETRY["record_geometry"](rows, affine, lines, expected)
    return {"points": witness["point_count"], "segments": witness["segment_count"],
            "literal_checks": witness["point_count"] * witness["segment_count"]}


def verify_fixture(real):
    points, blocks, lines = fixture(real)
    edges = arcs_of(points, blocks)
    components = orientations(points, edges)
    cells = chart_cells(points)
    order = {v: i for i, v in enumerate(points)}
    accepted = [h for s, h in cells.items()
                if all(s[order[p]]*s[order[q]] == label for p, q, label in edges)]
    report = {"projective_points": {i: list(map(str, p)) for i,p in points.items()},
              "support_equations": {i: list(map(str, l)) for i,l in lines.items()},
              "block_arcs": edges, "compatible_orientations": components,
              "dual_cells": len(cells), "accepting_dual_cells": len(accepted)}
    if real:
        require(accepted, "the affine control should have a chart")
        report["literal_affine_realization"] = literal_positive(points, blocks, lines)
    else:
        require(not accepted, "the fixed projective drawing should have no chart")
        e = [points[i] for i in "024"]
        require(all(not sum(entries) for entries in zip(*e)), "positive dependence fails")
        require(len(edges) == len(points) - len(components),
                "the point-arc graph must be a forest")
        require(any(all(group.get(i) == 1 for i in "024") for group in components),
                "the positive dependence is not in one coherently oriented path")
        actual_joins = []
        for a, b in combinations("ABCD", 2):
            intersection = cross(lines[a], lines[b])
            hits = []
            for support in (a, b):
                first, second = blocks[support]
                hits.append(sum(side_of_pair(points[p], points[q], intersection)
                                * arc_label(points[p], points[q], [points[v] for v in opposite])
                                >= 0 for (p,q), opposite in ((first, second), (second, first))))
            if all(hits):
                require(hits == [1, 1], "projective arcs overlap at the same support")
                actual_joins.append(a+b)
        require(actual_joins == ["AB", "BC", "CD"], "unexpected unmarked arc intersection")
        report["arc_joins_between_supports"] = actual_joins
        report["same_orientation_zero_sum"] = ["0", "2", "4"]
    return report


def main():
    one_line = {str(i): (F(i), F(0), F(1)) for i in range(4)}
    try:
        arcs_of(one_line, {"A": [("0", "2"), ("1", "3")]})
    except ValueError as err:
        require(str(err) == "alternating local blocks", "wrong alternating failure")
    else:
        raise ValueError("an alternating split was accepted")
    collinear_cells = len(chart_cells(one_line))
    require(collinear_cells == 4, "a rank-two arrangement missed cells")
    result = {"projective_blocking_path": verify_fixture(False),
              "same_carrier_affine_control": verify_fixture(True),
              "alternating_split_rejected": True, "collinear_dual_cells": collinear_cells}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

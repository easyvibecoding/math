"""A two-support seam with literal segment witnesses and a correlated failure."""

import json
from fractions import Fraction as F
from itertools import count

from joint_ports import Window, at_ports, compose
from overlap import CHARTS, FIRST_THREE, PAIRS, assemble, framed_patch, joined_geometry, marginal_order
from build_certificates import homogeneous
from carriers import blocks_for_digit, neighbors
from controls import affine_line, intersection
from glue import det, generic, subtract
from verify import line_coordinate, require, verify_intersections


LABELS = "XYZWPQRSABCDEFGH"
MARKERS = "ABCDEFGH"
MARKS = tuple(sorted(tuple(sorted(e)) for e in (
    "XP XQ PQ PY QZ WR WS RS RY SZ XA XB WC WD YE YF ZG ZH".split()
    + [a+b for a, b in zip(MARKERS, MARKERS[1:]+MARKERS[:1])])))
ADJ = neighbors(MARKS, LABELS)
REMOTE_WINDOWS = Window(F(1, 20), F(9, 10)), Window(F(1, 20), F(4, 5))


def attach_markers(layout, params):
    fixed = dict(layout)
    for i, point in params.items():
        for slope in count(1):
            direction = (1, slope)
            if all(det(direction, subtract(p, point)) for j, p in params.items() if j != i):
                if generic([*fixed.values(), (point, direction)]):
                    fixed[i] = (point, direction)
                    break
    return fixed


def fixture():
    params = {"A": (F(1, 4), F(3, 4)), "B": (F(2, 3), F(1, 3)),
              "C": (F(1, 4), F(24, 25)), "D": (F(15, 16), F(3, 10)),
              "E": (F(0), F(1, 20)), "F": (F(0), F(9, 10)),
              "G": (F(1, 20), F(0)), "H": (F(4, 5), F(0))}
    fixed = {i: affine_line(line) for i, line in {**FIRST_THREE, "W": (24, 25, -30)}.items()}
    return attach_markers(fixed, params)


def split_code(fixed, y_order, z_order):
    # Order is -1 for the first patch's mark before the second patch's.
    ylo, yhi = ("P", "R") if y_order < 0 else ("R", "P")
    zlo, zhi = ("Q", "S") if z_order < 0 else ("S", "Q")
    declared = {"X": ("AP", "QB"), "W": ("RC", "DS"),
                "Y": ("E"+ylo, yhi+"F"), "Z": ("G"+zlo, zhi+"H"),
                "P": ("X", "QY"), "Q": ("X", "PZ"),
                "R": ("Y", "SW"), "S": ("Z", "RW")}
    crossings = verify_intersections(fixed)
    for i in MARKERS:
        order = sorted(ADJ[i], key=lambda j: line_coordinate(fixed, i, crossings[i][j]))
        declared[i] = (order[0], "".join(order[1:]))
    return tuple(next(d for d in range(3) if set(blocks_for_digit(ADJ[i], d)) ==
                      {frozenset(g) for g in declared[i]}) for i in LABELS)


def freeze_patches(fixed):
    lo, hi = F(1, 4), F(2, 3)
    anchors = [(Window(lo, hi), Window(lo, hi)), (Window(upper=F(1, 5)), Window(lower=F(3, 4)))]
    singles = (("common",)*2, ("remote",)*2)
    return tuple(framed_patch(fixed, pair, chart, *ad, sq, -1)
                 for pair, chart, ad, sq in zip(PAIRS, CHARTS, anchors, singles))


def literal_json(full):
    lines, points, segments = full
    return {"lines": lines,
            "points": {i: list(map(str, points[i])) for i in sorted(points)},
            "segments": {i: [list(map(str, end)) for end in segments[i]] for i in sorted(segments)}}


def verified_order(full, patches, targets):
    coords = full[1]
    for patch in patches:
        p, q = patch.pair
        chart = patch.chart
        p_key, q_key = ("".join(sorted(chart[0]+i)) for i in patch.pair)
        local = {i: patch.forward(affine_line(row)) for i, row in full[0].items()}
        a, d = (intersection(local, chart[0], j)[0] for j in (p, q))
        require(patch.A.contains(a) and patch.D.contains(d) and a < d, "lost the refined anchor order")
        require(p_key in coords and q_key in coords, "missing anchor points")
    actual = tuple((coords["".join(sorted(p+"Y"))][1], coords["".join(sorted(q+"Z"))][0])
                   for p, q in PAIRS)
    for i, (u, v) in enumerate(zip(*actual)):
        require(REMOTE_WINDOWS[i].contains(u) and REMOTE_WINDOWS[i].contains(v)
                and (u < v) == (targets[0][i] < targets[1][i]),
                "lost the refined order on a shared support")
    return actual


def record():
    core = fixture()
    fixed = {i: homogeneous(line) for i, line in core.items()}
    patches = freeze_patches(core)
    left, right = (p.world_strips(REMOTE_WINDOWS) for p in patches)
    require(marginal_order(left, right, 0, -1) and marginal_order(left, right, 1, -1),
            "both independent comparisons should be feasible")
    require(compose(left, right, -1, -1) is None, "two ordered ports should conflict")
    examples = {}
    for name, orders in (("Y_only", (-1, None)), ("Z_only", (None, -1))):
        targets = compose(left, right, *orders)
        require(targets is not None, "a marginal witness is missing")
        for patch, xy in zip(patches, targets):
            b, c = ((v-o)/s for v, (o, s) in zip(xy, patch.axes))
            require(at_ports(patch.A, patch.D, b, c, *patch.singleton, -1) is not None,
                    "strip witness has no exact anchor preimage")
        oy, oz = (-1 if u < v else 1 for u, v in zip(*targets))
        code = split_code(fixed, oy, oz)
        full = joined_geometry(core, patches, (REMOTE_WINDOWS,)*2, targets, code, MARKS, LABELS)
        actual = verified_order(full, patches, targets)
        examples[name] = {"target_ports": [[str(x) for x in row] for row in targets],
                          "actual_ports": [[str(x) for x in row] for row in actual],
                          "code": "".join(map(str, code)), **literal_json(full)}
    relaxed = assemble(fixed, split_code(fixed, 1, 1), MARKS, LABELS)
    require("witness" in relaxed, "the grouped instance needs a positive control")
    return {"labels": LABELS, "marked_edges": ["".join(e) for e in MARKS],
            "fixed": fixed, "orders_tested": ["RY < PY", "SZ < QZ"],
            "strips": [len(left), len(right)], "joint_refined_feasible": False,
            "single_comparison_witnesses": examples,
            "grouped_witness": {"code": "".join(map(str, split_code(fixed, 1, 1))),
                                **literal_json(relaxed["witness"])}}


if __name__ == "__main__":
    print(json.dumps(record(), indent=2))

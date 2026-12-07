"""Exact rank-four hypergraph lifts for a forced within-block order."""

import json
import sys
from fractions import Fraction as F
from itertools import count
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "eight-line-cuts"))

from verify import line_coordinate, point_at, require, verify_intersections


CONTACTS = {"01": "p1", "02": "p2", "03": "p3", "04": "p4",
            "12": "w12", "13": "w13", "23": "w23"}
SPLITS = {"0": (("p1", "p2"), ("p3", "p4")), "1": (("p1",), ("w12", "w13")),
          "2": (("w23",), ("p2", "w12")), "3": (("w23",), ("p3", "w13"))}
TRIANGLE = {"1": (1, 1, -1), "2": (0, 1, 0), "3": (1, 0, 0)}
BASE = {"0": (3, 2, -6), **TRIANGLE, "4": (1, -1, 8)}


def literal(lines, released=None):
    """Place points and verify each incidence against the actual closed segments."""
    require(set(lines) == set("01234"), "incorrect support set")
    cross = verify_intersections(lines)
    pts = {name: cross[i][j] for (i, j), name in CONTACTS.items()}
    edges, segments = {}, {}
    for line in lines:
        row = lines[line]
        coord = lambda p: line_coordinate(lines, line, p)
        marks = {coord(p) for p in cross[line].values()}
        if line == "4":
            t = coord(pts["p4"])
            q = next(t+F(1, 2**k) for k in count(1) if t+F(1, 2**k) not in marks)
            pts["free4"] = point_at(row, q)
            groups = (("p4", "free4"),)
        elif line == released:
            groups = (sum(SPLITS[line], ()),)
        else:
            groups = SPLITS[line]
            intervals = sorted((min(coords), max(coords)) for coords in
                               ([coord(pts[p]) for p in g] for g in groups))
            lo, hi = intervals[0][1], intervals[1][0]
            require(lo < hi, f"the blocks are not separated on support {line}")
            candidates = (lo+(hi-lo)/2**k for k in count(1))
            private = (f"s{line}", f"t{line}")
            for p in private:
                pts[p] = point_at(row, next(t for t in candidates if t not in marks))
            groups = tuple((*group, *private) for group in groups)
        for j, group in enumerate(groups):
            segment = f"L{line}:{j}"
            edges[segment] = group
            values = [coord(pts[p]) for p in group]
            segments[segment] = point_at(row, min(values)), point_at(row, max(values))
    require(len(set(pts.values())) == len(pts), "coincident marked points")
    require(len({tuple(sorted(pair)) for pair in segments.values()}) == len(segments),
            "coincident segments")
    degree = dict.fromkeys(pts, 0)
    for key, (a, b) in segments.items():
        require(a != b, "degenerate segment")
        dx, dy = b[0]-a[0], b[1]-a[1]
        actual = {i for i, (x, y) in pts.items()
                  if dx*(y-a[1]) == dy*(x-a[0])
                  and min(a[0], b[0]) <= x <= max(a[0], b[0])
                  and min(a[1], b[1]) <= y <= max(a[1], b[1])}
        require(actual == set(edges[key]) and len(actual) <= 4, "incorrect literal incidence")
        for i in actual:
            degree[i] += 1
    require(degree["free4"] == 1 and all(d == 2 for i, d in degree.items() if i != "free4"),
            "incorrect vertex degree")
    row = sorted(("p1", "p2", "p3", "p4"), key=lambda p: pts[p][0])
    if set(row[:2]) != {"p1", "p2"}:
        row.reverse()
    require(set(row[:2]) == {"p1", "p2"}, "cannot orient the target split")
    return {
        "supports": lines,
        "order": row,
        "points": {p: list(map(str, pts[p])) for p in sorted(pts)},
        "segments": {name: {"vertices": list(edges[name]),
                             "endpoints": [list(map(str, point)) for point in seg]}
                     for name, seg in segments.items()},
        "rank": max(map(len, edges.values())),
        "max_point_degree": max(degree.values()),
    }


def previous_seam():
    data = json.loads((HERE.parent / "nine-line-cuts" / "joint-ports" / "fixture.json").read_text())
    relevant = {"EY", "RY", "FY", "PY"}
    points = data["grouped_witness"]["points"]
    order = sorted(relevant, key=lambda p: F(points[p][1]))
    desired = ["EY", "RY", "PY", "FY"]
    require(order == ["RY", "EY", "FY", "PY"], "prior exact witness changed")
    old = {frozenset(pair) for pair in data["marked_edges"]}
    added = {frozenset(pair) for pair in ("ER", "FR", "EF")} - old
    local_degrees = {v: [sum(v in e for e in graph) for graph in (old, old | added)]
                     for v in "YERFP"}
    reserved = sorted("".join(sorted(edge)) for edge in old if "R" in edge and "Y" not in edge)
    y_neighbors = sorted(next(iter(edge - {"Y"})) for edge in old if "Y" in edge)
    require(local_degrees == {"Y": [4, 4], "E": [3, 4], "R": [3, 5],
                              "F": [3, 4], "P": [3, 3]} and reserved == ["RS", "RW"]
            and y_neighbors == ["E", "F", "P", "R"],
            "the direct overlay budget changed")
    return {"desired_order": desired, "grouped_control_order": order,
            "grouped_control_coordinates": {i: points[i][1] for i in order},
            "mapping": dict(zip(("p1", "p2", "p3", "p4"), ("EY", "RY", "FY", "PY"))),
            "direct_overlay_new_contacts": sorted("".join(sorted(e)) for e in added),
            "reserved_contacts_on_R": reserved, "marked_neighbors_at_Y": y_neighbors,
            "degree_before_and_after": local_degrees}


def replay():
    one = literal(BASE)
    later = literal({**BASE, "4": (2, -2, 1)})
    require(one["order"] == ["p1", "p2", "p3", "p4"] and
            later["order"] == ["p1", "p2", "p4", "p3"], "incorrect positive order witnesses")
    require(len(one["points"]) == 16 and len(one["segments"]) == 9,
            "incorrect literal size")
    cases = {"1": ((1, 4, -2), (1, -1, 3)),
             "2": ((1, -1, 2), (4, -1, -1)),
             "3": ((1, -1, -2), (2, -1, -1))}
    relaxed = {}
    for i, (transversal, leaf) in cases.items():
        trial = {"0": transversal, **TRIANGLE, "4": leaf}
        full = literal(trial, released=i)
        require(full["order"] == ["p2", "p1", "p3", "p4"], "released constraint did not allow a flip")
        try:
            literal(trial)
        except ValueError as failure:
            require(str(failure) == f"the blocks are not separated on support {i}",
                    "the release control violates more than the released split")
        else:
            raise ValueError("the full verifier accepted a reversed witness")
        relaxed[i] = full
    return {"previous_seam": previous_seam(),
            "original_hypergraph": one, "other_order_of_second_block": later,
            "a_flip_after_each_single_triangle_split_release": relaxed}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))

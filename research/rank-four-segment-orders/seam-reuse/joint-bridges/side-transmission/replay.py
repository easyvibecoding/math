"""Rebuild the rational relay drawings and check their literal incidences."""

import importlib.util
import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "triangle_geometry", HERE.parent / "triangle-core" / "replay.py"
)
tri = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tri)

FLIP = {
    "T": [("U", "TZ"), ("CT", "V")],
    "A": [("U",), ("AZ", "AC")],
    "Z": [("CZ",), ("AZ", "TZ")],
    "C": [("CZ",), ("AC", "CT")],
}
RELAY = {
    "T": [("U", "TZ"), ("V",)],
    "A": [("U", "W"), ("AZ",)],
    "Z": [("D",), ("AZ", "TZ")],
}
CLOSER = {"B": [("D",), ("V", "W")]}
OPEN = {
    "T": [("U", "TZ"), ("CT", "V")],
    "A": [("U", "W"), ("AZ", "AC")],
    "Z": [("CZ", "D"), ("AZ", "TZ")],
    "C": FLIP["C"],
}
STRAIGHT = {**OPEN, "B": [("D", "V", "W")]}
CLOSED = {**OPEN, **CLOSER}
EQUALITIES = {**RELAY, **CLOSER}
BASE = {"Z": (0, 1, 0), "C": (1, 0, 0), "A": (1, 1, -1)}
SMALL = {**BASE, "T": (3, 6, -2)}
LARGE = {**BASE, "T": (3, 2, -6)}


def require(condition, failure):
    if not condition:
        raise ValueError(failure)


def incidence(rows):
    result = {}
    for support, blocks in rows.items():
        gap = {support + digit for digit in "01"} if len(blocks) == 2 else set()
        for i, block in enumerate(blocks):
            result[support + str(i)] = frozenset(block) | gap
    return result


def verify_hypergraph(membership, expected):
    degrees = Counter(v for row in membership.values() for v in row)
    histogram = Counter(degrees.values())
    actual = len(degrees), len(membership), max(map(len, membership.values())), histogram[1]
    require(actual == expected and max(degrees.values()) == 2, f"wrong rank, size or degrees: {actual}")
    require(len(set(membership.values())) == len(membership), "duplicate hyperedges")
    return {"points": actual[0], "segments": actual[1], "rank": actual[2],
            "vertices_by_degree": dict(sorted(histogram.items()))}


def crossing(lines, a, b):
    aa, ab, ac = lines[a]
    ba, bb, bc = lines[b]
    denominator = aa * bb - ab * ba
    require(denominator != 0, f"parallel witness supports {a}, {b}")
    return F(ab * bc - ac * bb, denominator), F(ac * ba - aa * bc, denominator)


def axis(line):
    return int(line[1] == 0)


def dot(line, point):
    a, b, c = line
    x, y = point
    return a * x + b * y + c


def base_points(lines, ports):
    pairs = {"U": "AT", "AZ": "AZ", "AC": "AC", "CZ": "CZ", "CT": "CT", "TZ": "TZ"}
    return {name: crossing(lines, *pair) for name, pair in pairs.items()
            if set(pair) <= set(lines)} | ports


def add_gap_points(rows, lines, points):
    points = dict(points)
    for support, blocks in rows.items():
        if len(blocks) == 1:
            continue
        a, b, c = lines[support]
        coordinate = axis(lines[support])
        left, right = sorted(
            [sorted(points[v][coordinate] for v in block) for block in blocks],
            key=lambda block: block[0],
        )
        require(left[-1] < right[0], f"overlapping blocks on {support}")
        avoid = {crossing(lines, support, other)[coordinate]
                 for other in lines if other != support
                 and a*lines[other][1] != b*lines[other][0]}
        value = (right[0] - left[-1]) / 2
        for j in range(2):
            while left[-1] + value in avoid:
                value /= 2
            t = left[-1] + value
            points[support + str(j)] = (t, -(a*t+c)/b) if b else (F(-c, a), t)
            value /= 2
    return points


def verify_geometry(rows, points, lines, expected):
    membership = incidence(rows)
    counts = verify_hypergraph(membership, expected)
    required = set().union(*membership.values())
    require(set(points) == required and len(set(points.values())) == len(points),
            "witness marks missing or coincident")
    endpoints = tri.endpoints(lines, points, membership)
    require(len(set(map(frozenset, endpoints.values()))) == len(endpoints),
            "witness segments coincide")
    for name, (a, b) in endpoints.items():
        line = lines[name[0]]
        coordinate = axis(line)
        left, right = sorted((a[coordinate], b[coordinate]))
        require(left < right and dot(line, a) == dot(line, b) == 0, "invalid segment hull")
        observed = {v for v, p in points.items() if dot(line, p) == 0
                    and left <= p[coordinate] <= right}
        require(observed == membership[name], f"wrong point--segment incidences at {name}")
    return {**counts, **tri.packed(points, endpoints, membership, lines)}


def build(rows, lines, ports, expected):
    points = add_gap_points(rows, lines, base_points(lines, ports))
    return verify_geometry(rows, points, lines, expected), points


def extend_open_flip(lines, v, w, d):
    flip, old = build(FLIP, lines, {"V": v}, (15, 8, 4, 1))
    points = old | {"W": w, "D": d}
    joined = verify_geometry(OPEN, points, lines, (17, 8, 4, 3))
    require(all(joined["segments"][segment]["endpoints"] == data["endpoints"]
                for segment, data in flip["segments"].items()), "an old segment moved")
    require(points["U"][1] < 0 < points["V"][1] and points["W"][1] < 0,
            "open sign relay failed")
    return joined, points



def omitted_relation_witnesses(lines, base_ports):
    cases = (
        ("without_T_V", "T", "V", (F(1), -F(1, 4)), (False, False, False)),
        ("without_A_W", "A", "W", (F(1, 5), F(1, 4)), (False, True, True)),
        ("without_B_W", "B", "W", base_ports["W"], (False, True, False)),
    )
    result = {}
    for name, support, mark, location, signs in cases:
        rows = {**CLOSED, support: [tuple(p for p in block if p != mark) for block in CLOSED[support]]}
        ports = {**base_ports, mark: location}
        witness, points = build(rows, lines, ports, (19, 10, 4, 1))
        require(tuple(points[v][1] > 0 for v in "UVW") == signs
                and all(points[v][1] != 0 for v in "UVW"), "wrong signs in the deletion control")
        result[name] = witness
    return result


def relabel_catalogue_row(rows):
    names = {"C": "1", "B": "2", "Z": "3", "T": "4", "A": "5"}
    endpoints = {"U": "AT", "V": "BT", "W": "AB", "D": "BZ"}
    result = {}
    for support, blocks in rows.items():
        groups = []
        for block in blocks:
            neighbours = []
            for mark in block:
                a, b = endpoints.get(mark, mark)
                require(support in (a, b), f"invalid contact {mark} on {support}")
                neighbours.append(names[b if a == support else a])
            groups.append("".join(sorted(neighbours)))
        result[names[support]] = sorted(groups)
    return result


def nonplanarity(rows):
    left, right = {"T1", "A1", "Z0"}, {"B1", "C1", "Z1"}
    paths = [("T1", "B1"), ("T1", "C1"), ("T1", "T0", "Z1"),
             ("A1", "A0", "B1"), ("A1", "C1"), ("A1", "Z1"),
             ("Z0", "B0", "B1"), ("Z0", "C0", "C1"), ("Z0", "Z1")]
    members = incidence(rows)
    edges = {frozenset((a, b)) for a, b in combinations(members, 2) if members[a] & members[b]}
    require({(p[0], p[-1]) for p in paths} == {(u, v) for u in left for v in right}
            and all(frozenset((u, v)) in edges for p in paths for u, v in zip(p, p[1:])),
            "a subdivision path is missing")
    internal = [v for p in paths for v in p[1:-1]]
    require(len(set(internal)) == len(internal) and not set(internal) & (left | right),
            "subdivision paths are not internally disjoint")
    return {"branch_sets": [sorted(left), sorted(right)], "paths": paths}


def main():
    open_small, points = extend_open_flip(
        SMALL, (F(1, 3), F(1, 6)), (F(5, 4), -F(1, 4)), (F(1, 10), F(0))
    )
    open_large, _ = extend_open_flip(
        LARGE, (F(1), F(3, 2)), (F(7, 2), -F(5, 2)), (F(1, 10), F(0))
    )
    flip_membership, relay_membership = incidence(FLIP), incidence(RELAY)
    merged = {row: flip_membership.get(row, frozenset()) | relay_membership.get(row, frozenset())
              for row in flip_membership.keys() | relay_membership.keys()}
    require(merged == incidence(OPEN), "the two relay gadgets do not glue by rowwise union")
    old_z_end = max(F(p[0]) for p in open_small["segments"]["Z0"]["endpoints"])
    straight_anchor_bound = sum(points["V"])
    require(old_z_end == F(1, 3) < straight_anchor_bound == F(1, 2),
            "the fixed-endpoint obstruction changed")
    relay_points = {v: points[v] for v in set().union(*relay_membership.values())}
    relay = verify_geometry(RELAY, relay_points, {v: SMALL[v] for v in RELAY}, (12, 6, 4, 3))

    straight_lines = {**SMALL, "B": (5, 8, -3)}
    straight_ports = {"D": crossing(straight_lines, "Z", "B"),
                      "V": crossing(straight_lines, "T", "B"),
                      "W": crossing(straight_lines, "A", "B")}
    straight, _ = build(STRAIGHT, straight_lines, straight_ports, (17, 9, 4, 0))
    require(sum(straight_ports["V"]) < straight_ports["D"][0] < F(2, 3)
            and straight_ports["W"][1] < 0 < straight_ports["V"][1], "bad straight join")

    eq_lines = {"Z": (0, 1, 0), "T": (1, -1, -1), "A": (1, 2, -2), "B": (1, -3, 0)}
    eq_ports = {"D": crossing(eq_lines, "Z", "B"), "V": crossing(eq_lines, "T", "B"),
                "W": crossing(eq_lines, "A", "B")}
    both_equalities, eq_geometry = build(EQUALITIES, eq_lines, eq_ports, (14, 8, 4, 0))
    require(all(eq_geometry[p][1] > 0 for p in ("U", "V", "W")), "equality-only relay signs changed")

    closed = incidence(CLOSED)
    require(closed == incidence(OPEN) | incidence(CLOSER), "closing changed an old hyperedge")
    closed_counts = verify_hypergraph(closed, (19, 10, 4, 0))
    catalogue = relabel_catalogue_row(CLOSED)
    require(catalogue == {"1": ["3", "45"], "2": ["3", "45"], "3": ["12", "45"],
                          "4": ["12", "35"], "5": ["13", "24"]}, "catalogue match changed")

    print(json.dumps({
        "open_small": open_small, "open_large": open_large, "same_side_relay": relay,
        "unsplit_join_small": straight, "both_equalities": both_equalities,
        "omitted_relation_witnesses": omitted_relation_witnesses(straight_lines, straight_ports),
        "fixed_interval_control": {"original_Z0_right_endpoint": str(old_z_end),
                                   "collinear_anchor_requires_d_greater_than": str(straight_anchor_bound)},
        "closed_hypergraph": {**closed_counts,
                              "incidence": {edge: sorted(row) for edge, row in closed.items()},
                              "split_graph_subdivision": nonplanarity(CLOSED),
                              "known_five_line_catalogue_row": catalogue},
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

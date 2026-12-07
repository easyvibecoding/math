"""Check three-contact gluing, contact budgets, and an exact ratio test."""

import json
import random
import sys
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

from glue import at, contact, det, generic, inside, match_open_windows, parameter
from glue import scale, subtract
from opposite_heavy import NEIGHBOURS, all_prescriptions

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "two-separator"))
from probe import insert_line

TRIANGLE = {"X": ((0, 0), (1, 0)),
            "Y": ((0, 0), (0, 1)),
            "Z": ((0, 1), (1, -1))}
FREE = (None, None)


def contact_points(layout, edges):
    return {e: at(layout[e[0]], contact(layout[e[0]], layout[e[1]])[0]) for e in edges}


def literal_segments(layout, blocks):
    """Verify the canonical rank-four encoding using literal segments."""
    edges = {tuple(sorted((i, j))) for i, groups in blocks.items()
             for group in groups for j in group}
    assert generic(layout.values())
    points = contact_points(layout, edges)
    incidences = []
    for i, (first, second) in blocks.items():
        line = layout[i]
        groups = [[tuple(sorted((i, j))) for j in group] for group in (first, second)]
        assert groups[0] or groups[1]
        if all(groups):
            assert len(groups[0]) <= 2 and len(groups[1]) <= 2
            a, b = [sorted(parameter(line, points[e]) for e in group) for group in groups]
            if a[0] > b[0]:
                a, b = b, a
            assert a[-1] < b[0]
            candidates = {contact(line, other)[0] for j, other in layout.items() if j != i}
            gap = b[0] - a[-1]
            use = []
            for k in range(1, len(candidates) + 3):
                value = a[-1] + F(1, 2**k) * gap
                if value not in candidates:
                    private = ("aux", i, len(use))
                    points[private] = at(line, value)
                    use.append(private)
                if len(use) == 2:
                    break
            assert len(use) == 2
            incidences.extend((i, group + use) for group in groups)
        else:
            group = groups[0] + groups[1]
            assert 2 <= len(group) <= 4
            incidences.append((i, group))

    assert len(set(points.values())) == len(points)
    used_segments = set()
    degrees = {mark: 0 for mark in points}
    for i, marks in incidences:
        line = layout[i]
        assert 2 <= len(marks) <= 4
        ts = [parameter(line, points[e]) for e in marks]
        lo, hi = min(ts), max(ts)
        ends = tuple(sorted((at(line, lo), at(line, hi))))
        assert ends[0] != ends[1] and ends not in used_segments
        used_segments.add(ends)
        observed = {e for e, pt in points.items()
                    if det(subtract(pt, line[0]), line[1]) == 0
                    and lo <= parameter(line, pt) <= hi}
        assert observed == set(marks)
        for mark in marks:
            degrees[mark] += 1
    assert max(degrees.values()) <= 2
    return {"marked_points": len(points), "segments": len(used_segments),
            "maximum_point_degree": max(degrees.values())}


def cut_examples():
    left = {key: TRIANGLE[key] for key in TRIANGLE}
    right = {key.lower(): line for key, line in TRIANGLE.items()}
    contacts = {
        "one": [("X", "x")],
        "two_matching": [("X", "x"), ("Y", "y")],
        "two_with_shared_endpoint": [("X", "x"), ("X", "y")],
        "three_matching": [("X", "x"), ("Y", "y"), ("Z", "z")],
        "three_with_one_repeated": [("X", "x"), ("X", "y"), ("Y", "z")],
        "three_with_both_repeated": [("X", "x"), ("X", "y"), ("Y", "x")],
    }
    outcomes = {}
    for name, pairs in contacts.items():
        tests = [(a, b, (2*k-1, 2*k), (-2*k-2, -2*k-1))
                 for k, (a, b) in enumerate(pairs)]
        answer = match_open_windows(left, right, tests)
        assert generic(answer.values())
        positions = [contact(answer[a], answer[b]) for a, b in pairs]
        for (s, t), (_, _, ls, rs) in zip(positions, tests):
            assert inside(s, ls) and inside(t, rs)
        outcomes[name] = [list(map(str, pair)) for pair in positions]
    try:
        match_open_windows(left, right,
                           [("X", k, FREE, FREE) for k in ("x", "y", "z")])
    except ValueError:
        outcomes["star_excluded"] = True
    else:
        raise AssertionError("a three-contact star is outside the theorem")
    return outcomes


def chain_edges(count):
    return ({tuple(sorted(((k, i), (k, j)))) for k in range(count)
             for i, j in combinations(range(3), 2)} |
            {((k, j), (k+1, j)) for k in range(count-1) for j in range(3)})


def chain_example(count, seed):
    edges = chain_edges(count)
    vertices = [(k, j) for k in range(count) for j in range(3)]
    adjacent = {v: [b if a == v else a for a, b in sorted(edges) if v in (a, b)]
                for v in vertices}
    rng = random.Random(seed)
    blocks = {}
    for v, order in adjacent.items():
        rng.shuffle(order)
        n = len(order)
        blocks[v] = (order[:n//2], order[n//2:])
    signs = {(v, w): j for v, groups in blocks.items()
             for j, group in enumerate(groups) for w in group}

    frames = []
    for k in range(count):
        frame = {(k, j): TRIANGLE[name] for j, name in enumerate(TRIANGLE)}
        for v in list(frame):
            line = frame[v]
            parameters = [(contact(line, frame[w])[0], signs[v, w])
                          for w in adjacent[v] if w in frame]
            a, b = sorted(parameters)
            if a[1] == b[1]:
                chosen = b[0] + 1 if a[1] == 0 else a[0] - 1
                direction = line[1]
            else:
                chosen = (a[0] + b[0]) / 2
                direction = scale(1 if a[1] == 0 else -1, line[1])
            frame[v] = at(line, chosen), direction
        frames.append(frame)

    def window(i, j):
        return (0, None) if signs[i, j] else (None, 0)

    merged = frames[0]
    for k in range(1, count):
        matching = [((k-1, j), (k, j)) for j in range(3)]
        port = [(a, b, window(a, b), window(b, a)) for a, b in matching]
        merged = match_open_windows(merged, frames[k], port)

    for a, b in edges:
        s, t = contact(merged[a], merged[b])
        assert inside(s, window(a, b)) and inside(t, window(b, a))
    audit = literal_segments(merged, blocks)
    return {"layers": count, "supports": len(vertices), "contacts": len(edges),
            "maximum_support_degree": max(map(len, adjacent.values())),
            "literal_hypergraph": audit}


def intercepts(a, b):
    return (0, F(b)), (F(a), -F(b))


def abscissas(a, b):
    return list(map(str, (a, b, a*(1-b)/(a-b))))


COMPARATOR = {"X": (["Y", "W"], ["Z", "T"]),
              "Y": (["X", "T"], ["Z", "W"]),
              "Z": (["X", "Y"], ["W", "T"]),
              "W": (["X", "Y", "Z"], []),
              "T": (["Y"], ["X", "Z"])}


def comparator_witness(u, v, w, t, drop=()):
    lines = {**TRIANGLE, "W": intercepts(*w), "T": intercepts(*t)}
    omitted = set(drop)
    blocks = {i: tuple([j for j in group if tuple(sorted((i, j))) not in omitted]
                       for group in groups) for i, groups in COMPARATOR.items()}
    placed = literal_segments(lines, blocks)
    for name, anchor, component in (("X", u, 0), ("Y", v, 1)):
        for j, group in enumerate(blocks[name]):
            for other in group:
                coord = at(lines[name], contact(lines[name], lines[other])[0])[component]
                assert (coord > anchor) if j else (coord < anchor)
    return {"u": str(u), "v": str(v), "W": abscissas(*w), "T": abscissas(*t),
            "literal_hypergraph": placed}


def comparator_via_lp(u, v):
    accepted = set()
    for side in (-1, 1):
        # The level tested on Z is its real marked corner bounding the
        # chosen exterior ray. The old linear solver only uses this as
        # the reference for the direction of the permitted inequality.
        boundary = [((u, 0), (1, 0)), ((0, v), (0, 1)),
                    ((0, 1), (1, -1)) if side < 0 else ((1, 0), (1, -1))]
        w = insert_line(boundary, {0: -1, 1: 1, 2: side}, [()])
        if w is None:
            continue
        a, b, c = w
        w_line = ((-c/a, F(0)) if a else (F(0), -c/b), (-b, a))
        t = insert_line(boundary, {0: 1, 1: -1, 2: side},
                        [((1, 0), (1, 2)), ((0, 1), (2, 1))],
                        ambient=[*boundary, w_line])
        if t is not None:
            accepted.add(side)
    return accepted


def comparator_controls():
    grid = [F(i, 8) for i in range(1, 8)]
    yes = 0
    for u, v in product(grid, repeat=2):
        states = comparator_via_lp(u, v)
        assert states == ({1} if v < u else set()), (u, v, states)
        yes += bool(states)
    u, v = F(1, 3), F(2, 3)
    left = (F(1, 5), F(4, 5))
    inside_triangle = (F(-1, 4), F(3, 4))
    fixtures = [
        ("TX", left, (F(-1, 2), F(-1)), (("T", "X"),), u, v),
        ("TY", left, (F(2, 5), F(3, 5)), (("T", "Y"),), u, v),
        ("TZ", left, (F(1, 2), F(1, 4)), (("T", "Z"),), u, v),
        ("XZ", inside_triangle, (F(1, 2), F(1, 4)), (("X", "Z"),), u, v),
        ("YZ", inside_triangle, (F(2), F(1, 5)), (("Y", "Z"),), u, v),
        ("XY_without_fixed_lower_anchor", (F(-2), F(2)), (F(-1, 2), F(-1)),
         (("X", "Y"),), F(-1), v),
    ]
    return {
        "strict_lp_cases": len(grid)**2,
        "feasible": yes,
        "full_contact_example": comparator_witness(v, u, (F(1, 2), F(2, 5)),
                                                   (F(3, 4), F(1, 4))),
        "feasible_after_omission": {
            name: comparator_witness(a, b, w, t, drop) for name, w, t, drop, a, b in fixtures
        },
    }


def four_window_control():
    inside_centres = [(0, 0), (2, 0), (0, 2), (F(1, 2), F(1, 2))]
    outside_centres = [(0, 0), (2, 0), (0, 2), (2, 2)]
    along = [(1, k) for k in (1, 2, 4, 8)]
    for centres in (inside_centres, outside_centres):
        assert generic(zip(centres, along))

    def areas(vertices):
        return [det(subtract(vertices[j], vertices[i]),
                    subtract(vertices[k], vertices[i]))
                for i, j, k in ((0, 1, 2), (1, 2, 3), (2, 0, 3), (0, 1, 3))]

    # |t|<1/160 moves each coordinate by less than 1/20. Every entry in
    # a relative displacement changes by less than 1/10 and starts at
    # absolute value at most two, so any 2x2 determinant changes by <41/50.
    worst_error = 4 * 2 * F(1, 10) + 2 * F(1, 10)**2
    lhs, rhs = areas(inside_centres), areas(outside_centres)
    assert all(a > worst_error for a in lhs)
    assert rhs[0] > worst_error and rhs[1] < -worst_error
    return {"coordinate_radius": "1/20", "strict_area_error_bound": str(worst_error),
            "left_frame_oriented_areas": list(map(str, lhs)),
            "right_frame_oriented_areas": list(map(str, rhs)),
            "invertible_affine_alignment_of_four_windows": False}


def opposite_heavy_carrier():
    vertices = set("XYZPQRS")
    edges = ["XY", "YZ", "XP", "XQ", "YP", "ZQ", "PQ",
             "ZR", "ZS", "YR", "XS", "RS"]
    edges = list(map(frozenset, edges))

    def reachable(remaining):
        seen = {min(remaining)}
        while True:
            extended = seen | {v for e in edges if e <= remaining and e & seen for v in e}
            if extended == seen:
                return seen
            seen = extended

    for removed in combinations(sorted(vertices), 2):
        remaining = vertices - set(removed)
        assert reachable(remaining) == remaining
    minimum = min(sum(len(e & set(subset)) == 1 for e in edges)
                  for n in (2, 3) for subset in combinations(sorted(vertices), n))
    assert minimum == 4
    return {"supports": len(vertices), "maximum_degree": max(
                sum(v in e for e in edges) for v in vertices),
            "three_connected": True, "minimum_nonsingleton_edge_cut": minimum,
            "outside_components_at_XYZ": ["PQ", "RS"],
            "geometric_classification": "every prescription has an exact rational certificate"}


def next_marked_path_candidates():
    vertices = set("XYZPQRSU")
    fixed = ("XY", "YZ", "PQ", "XP", "XQ", "YP", "ZQ", "RS", "RU", "SU")
    outcomes = {}
    for ports in ("XY", "XZ", "YZ"):
        leftover = list("XYZZ")
        for v in ports:
            leftover.remove(v)
        edges = tuple(map(frozenset, (*fixed, "U"+ports[0], "U"+ports[1],
                                     "R"+leftover[0], "S"+leftover[1])))

        def connected(remaining):
            seen = {min(remaining)}
            while True:
                expanded = seen | {v for e in edges if e <= remaining and e & seen for v in e}
                if expanded == seen:
                    return seen == remaining
                seen = expanded

        cuts = ["".join(removed) for removed in combinations(sorted(vertices), 2)
                if not connected(vertices - set(removed))]
        min_edges = min(sum(len(e & set(part)) == 1 for e in edges)
                        for k in (2, 3, 4) for part in combinations(sorted(vertices), k))
        assert cuts == (["UZ"] if ports == "XY" else [])
        assert min_edges == 4
        outcomes[ports] = {"two_vertex_cuts": cuts, "minimum_nonsingleton_edge_cut": min_edges}
    return outcomes


def literal_smallest_opp_heavy(data):
    witness = {i: tuple(tuple(F(x) for x in coord) for coord in line)
               for i, line in data["layout_for_0000000"].items()}
    first_split = {i: (adjacent[:2], adjacent[2:]) if len(adjacent) == 4 else
                       (adjacent[:1], adjacent[1:])
                   for i, adjacent in NEIGHBOURS.items()}
    return literal_segments(witness, first_split)


def capacity_counts():
    results = {}
    for name, caps in (("triangle", (2, 2, 2)), ("path", (3, 2, 3)),
                       ("one_edge", (3, 3, 4)), ("no_edges", (4, 4, 4))):
        per_size = {}
        for k in range(2, min(caps)+1):
            rows = [[row for row in product(range(1, cap+1), repeat=k) if sum(row) <= cap]
                    for cap in caps]
            allowed = [columns for matrix in product(*rows) for columns in [list(zip(*matrix))]
                       if min(map(sum, columns)) >= 4]
            per_size[str(k)] = len(allowed)
            if name == "path":
                assert allowed == [[(1, 1, 2), (2, 1, 1)], [(2, 1, 1), (1, 1, 2)]]
        results[name] = per_size
    return results


if __name__ == "__main__":
    wing_data = all_prescriptions()
    wing_data["literal_hypergraph_for_0000000"] = literal_smallest_opp_heavy(wing_data)
    print(json.dumps({"cut_examples": cut_examples(),
                      "triangle_chains": [chain_example(n, 20261206+n) for n in (2, 3, 5, 8)],
                      "comparator": comparator_controls(),
                      "four_fixed_open_windows": four_window_control(),
                      "opposite_heavy_carrier": opposite_heavy_carrier(),
                      "opposite_heavy_positive_certificates": wing_data,
                      "next_eight_line_cut_candidates": next_marked_path_candidates(),
                      "capacity_matrices_with_no_singleton_and_no_three_edge_cut": capacity_counts()},
                     indent=2))

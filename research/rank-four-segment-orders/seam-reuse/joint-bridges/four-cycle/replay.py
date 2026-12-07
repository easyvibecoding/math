"""Replay rank-four four-cycle witnesses with exact segment incidence."""

import importlib.util
import json
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("triangle_lift", HERE.parent / "triangle-core" / "replay.py")
tri = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tri)

NEW = "IJKL"
PORTS = dict(zip("EGFH", NEW))
CYCLE = {"IJ", "JK", "KL", "IL"}
SCENARIOS = {
    "positive": (None, (True, True, True, True)),
    "lower_y": ("lower_Y_negative", (False, True, True, True)),
    "lower_z": ("lower_Z_negative", (True, False, True, True)),
    "lower_qx": ("left_QX_height_negative", (True, True, False, True)),
    "combined_relaxations": ("weak-center-base", (False, True, True, False)),
}


def model(old):
    labels, edges, splits = old
    added = {tuple(sorted((v, u))) for v, u in PORTS.items()} | {tuple(e) for e in CYCLE}
    require = tri.require
    require(edges.isdisjoint(added) and len(added) == 8, "an added contact is duplicated")
    augmented = edges | added
    rows = {**splits}
    for v, u in PORTS.items():
        rows[v] = tuple(part | {u} if len(part) == 1 else part for part in splits[v])
        require({part - {u} for part in rows[v]} == set(splits[v]), "an old split changed")
    adjacency = tri.neighbors(augmented, labels+NEW)
    require(len(augmented) == 36 and {len(adjacency[v]) for v in NEW} == {3},
            "the four-cycle contact counts changed")
    require(max(map(len, adjacency.values())) == 4 and all(len(adjacency[v]) == 4 for v in PORTS),
            "an old port exceeds the contact cap")
    return PORTS, augmented, rows, adjacency


def symmetry(carrier):
    _, _, blocks, adjacency = carrier
    result = []
    for permutation in tri.bare_isomorphisms(adjacency, adjacency):
        if all(v == w for v, w in permutation.items()):
            continue
        failures = [v for v in sorted(blocks) if
                    {frozenset(permutation[w] for w in group) for group in blocks[v]} !=
                    set(blocks.get(permutation[v], ()))]
        tri.require(failures, "a nontrivial symmetry preserves all old splits")
        result.append({"bare_permutation": permutation, "old_split_mismatches": failures})
    tri.require(len(result) == 1 and "P" in result[0]["old_split_mismatches"],
                "unexpected whole-graph symmetry")
    return result


def originals(old):
    first = tri.load(HERE.parent / "results.json")["both_bridges_with_positive_left"]
    stored = tri.load(HERE.parent / "marker-blockers" / "guard-certificates.json")
    result = {}
    for name, (key, _) in SCENARIOS.items():
        if key is None:
            result[name] = first
        else:
            rows = tri.load(HERE / "weak-center-base.json") if key == "weak-center-base" else stored[key]
            result[name] = tri.geometry(*old, rows, (60, 32))[1]
    return result


def read_guard(original, expected):
    points = tri.point_table(original["points"])
    state = tri.seam_state(points)
    p, r, q, s = map(Fraction, state["p_r_q_s"])
    qx = points["QX"][1]
    tri.require((r > 0, s > 0, qx > 0) == expected[:3] and r != 0 and s != 0 and qx != 0,
                "a guard witness changed sign")
    tri.require(p > 0 and q > 0 and state["left_sign_tests"] == [True, True, *expected[2:]]
                and [state["Y_full_order"], state["Z_full_order"]] == list(map(list, tri.ORDERS)),
                "shared orders or the other left conditions changed")
    a, b, _ = original["supports"]["S"]
    state["r_plus_S_slope_times_s"] = str(r+Fraction(-a, b)*s)
    if expected[2] and expected[3]:
        tri.require(state["joint_crossing_order"] and all(
                    Fraction(z) < 0 for z in state["right_coordinates"])
                    and Fraction(state["r_plus_S_slope_times_s"]) > 0,
                    "a guarded witness failed the weaker implication")
    if not expected[3]:
        tri.require(points["QX"][0] > q and qx > 0 and points["RW"][0] == Fraction(7, 10)
                    and not state["joint_crossing_order"],
                    "the witness for combining both relaxations changed")
    return state


def check_scenario(old, carrier, original, coefficients, show_unsplit):
    assignment, edges, _, adjacency = carrier
    layouts = {}
    for rows in coefficients:
        tri.require(len(rows) == 4 and all(len(row) == 3 and any(row[:2])
                    and all(type(x) is int for x in row) for row in rows),
                    "invalid supporting line equations")
        lines = {**original["supports"], **dict(zip(NEW, rows))}
        choices = tri.split_options(lines, tri.verify_intersections(lines), adjacency, labels=NEW)
        for digit in product(*choices):
            layouts.setdefault(digit, lines)
    tri.require(set(layouts) == set(product(range(3), repeat=4)), "a split is missing")
    fully_split = {code: tri.keep_original_points(old, original, carrier, lines, code, NEW)
                   for code, lines in layouts.items()}
    counts = Counter()
    examples = {}
    for choice in product(range(4), repeat=4):
        free = [v for v, digit in zip(NEW, choice) if digit == 3]
        code = tuple(digit % 3 for digit in choice)
        points, incidence, parts = fully_split[code]
        if free:
            points, incidence = tri.release(points, incidence, free)
        lines = layouts[code]
        endpoints = tri.endpoints(lines, points, incidence)
        k = len(free)
        expected = len(edges)+2*len(lines)-2*k, 2*len(lines)-k
        tri.check_literal(points, endpoints, incidence, expected)
        counts[k] += 1
        if choice == (0, 0, 0, 0) or (show_unsplit and choice == (3, 3, 3, 3)):
            row = {"assignments": assignment, "code": choice, "unsplit": free,
                   "marks_per_support": {v: len(row) for v, row in adjacency.items()},
                   "rank": 4, "max_point_degree": 2,
                   "partitions": {v: ["".join(sorted(b)) for b in parts[v]]
                                  for v in parts if v not in free}}
            row.update(tri.packed(points, endpoints, incidence, lines))
            examples["all_split" if not free else "all_new_unsplit"] = row
    tri.require(counts == {0: 81, 1: 108, 2: 54, 3: 12, 4: 1}, "wrong prescription count")
    return {"layouts": len(coefficients), "by_number_of_unsplit_rows": dict(sorted(counts.items())),
            "examples": examples}


def audit_pivots(positive):
    """Evaluate the proposed single-support rotations at a rational test value."""
    points = tri.point_table(positive["points"])
    lines = positive["supports"]
    target = Fraction(-1, 40)
    a, b = points["RW"]
    k = (b-target)/a
    h = Fraction(-lines["P"][0], lines["P"][1])
    u = (points["PY"][1]-target)/(k-h)
    c, d = points["SW"]
    inv_n = (c-target)/d
    inv_m = Fraction(-lines["Q"][1], lines["Q"][0])
    v = (points["QZ"][0]-target)/(inv_n-inv_m)
    tri.require((k, u, inv_n, v) == tuple(map(Fraction, ("-19/2", "-9/460", "-5/2", "-11/140")))
                and points["PX"][0] > 0 and points["QX"][1] > 0,
                "unexpected result in the pivot sign audit")
    return {"new_axis_intercept": str(target),
            "R_pivot_about_RW": {"new_slope": str(k), "x_PR": str(u), "wrong_block": "P"},
            "S_pivot_about_SW": {"new_inverse_slope": str(inv_n), "y_QS": str(v), "wrong_block": "Q"}}


def main():
    old = tri.base()
    carrier = model(old)
    charts = originals(old)
    certs = tri.load(HERE / "cycle-certificates.json")
    tri.require(set(certs) == set(SCENARIOS), "a guard scenario is missing")
    details = {}
    for name, (_, expected) in SCENARIOS.items():
        original = charts[name]
        state = read_guard(original, expected)
        tested = check_scenario(old, carrier, original, certs[name], show_unsplit=name == "positive")
        details[name] = {**tested, "guards": state}
    paths = tri.BRANCH_PATHS
    tri.require(all(tuple(sorted((u, v))) in carrier[1] for path in paths
                    for u, v in zip(path, path[1:])), "a subdivision edge disappeared")
    print(json.dumps({"scenarios": details, "symmetry_audit": symmetry(carrier),
                      "pivot_audit": audit_pivots(charts["positive"]),
                      "planarity": {"split_planar": False, "subdivision_paths": paths}},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

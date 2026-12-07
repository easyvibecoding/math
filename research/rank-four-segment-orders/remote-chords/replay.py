"""Reproduce the two-distant-corner test and compare the earlier interval solver."""

from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import random
import runpy
import sys

from chord_insertion import Anchors, SINGLETONS, Window, solve_chords, transversal
from chord_windows import solve

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "one-sided-insertion"))
previous = runpy.run_path(str(HERE.parent / "one-sided-insertion" / "replay.py"))
from carriers import blocks_for_digit, neighbors
from verify import split_options, verify_intersections

EDGES, LABELS = previous["EDGES"], previous["LABELS"]
literal = previous["literal"]
CORE = {"X": (0, 1, 0), "Y": (1, 0, 0), "Z": (1, 1, -1),
        "A": (8, 1, F(-3, 2)), "C": (-5, 1, -2), "D": (2, 1, -3),
        "B": (-3, 1, -5), "F": (-8, 1, -19), "E": (-4, 1, -10)}
BLOCKS = {"X": ("PW", "QZ"), "Y": ("AC", "DP"), "Z": ("BX", "FQ")}


def c_window(E):
    return Window(None if E.upper is None else 1-E.upper, None if E.lower is None else 1-E.lower)


def compare(anchors, B, E, p, q):
    fresh = solve_chords(anchors, B, E, p, q)
    prior = solve(*anchors.windows(), B, c_window(E), p, q, anchors.order)
    if (fresh is None) != (prior is None):
        raise ValueError(f"interval solver mismatch: {anchors}, {B}, {E}, {p}, {q}, {fresh}, {prior}")
    return fresh


def full_lines(ell, p, q):
    core = {**CORE, "W": (-6, 1, 6*ell)}
    crossings = verify_intersections(core)
    y_floor = max(crossings["Y"][v][1] for v in "AC")
    e_floor = max(crossings["Z"][v][1] for v in "BX")
    x_low, x_high = (crossings["X"][v][0] for v in "WZ")
    if not (x_low == ell < x_high == 1 and y_floor == 2 < crossings["Y"]["D"][1]
            and e_floor == 2 < crossings["Z"]["F"][1]):
        raise ValueError("the reduced geometry does not give the claimed unique block orientations")
    found = compare(Anchors(ell, F(1), -1), Window(lower=y_floor), Window(lower=e_floor), p, q)
    report = {"a_upper_d_lower": [str(x_high), str(x_low)], "b_and_e_lower": [str(y_floor), str(e_floor)]}
    if found is None:
        return core, None, report
    a, d, b, c = found
    e = 1-c
    lines = {**core, "P": (b/a, 1, -b), "Q": (e, d-c, -d*e)}
    verify_intersections(lines)
    return core, lines, {**report, "a_d_b_c": list(map(str, found)), "chord_on_X": str(b*c/(b-e))}


def block_options(a, b):
    adjacency = neighbors(EDGES, LABELS)
    choices_a = split_options(a, verify_intersections(a), adjacency, LABELS)
    choices_b = split_options(b, verify_intersections(b), adjacency, LABELS)
    rows = dict(BLOCKS)
    for v, first, second in zip(LABELS, choices_a, choices_b, strict=True):
        if v not in "XYZPQ":
            options = sorted(set(first) & set(second))
            if not options:
                raise ValueError(f"no kept block on {v}")
            rows[v] = blocks_for_digit(adjacency[v], options[0])
    return rows


def fixture():
    core, impossible, negative = full_lines(F(1, 2), "mutual", "mutual")
    control_core, control, alternative = full_lines(F(1, 2), "common", "remote")
    moved, restored, positive = full_lines(F(-2), "mutual", "mutual")
    if impossible is not None or control is None or restored is None or control_core != core:
        raise ValueError("the selected negative and positive cases disagree")
    if {v for v in core if core[v] != moved[v]} != {"W"}:
        raise ValueError("the positive layout must move exactly one retained support")
    fixed = block_options(control, restored)
    reduced_edges = {edge for edge in EDGES if not set(edge) & {"P", "Q"}}
    reduced_blocks = {v: tuple(set(group) - {"P", "Q"} for group in groups) for v, groups in fixed.items()}
    before = literal(core, reduced_edges, reduced_blocks)
    # Both mutual singletons are part of the same original hypothesis below.
    original = {**fixed, "P": ("Q", "XY"), "Q": ("P", "XZ")}
    nearby_control = {**fixed, "P": ("X", "QY"), "Q": ("Z", "PX")}
    frozen_control = literal(control, EDGES, nearby_control)
    moved_extension = literal(restored, EDGES, original)
    if any(frozen_control["points"][a+b] != before["points"][a+b] for a, b in reduced_edges):
        raise ValueError("the control moved a surviving true contact")
    return {"carrier": previous["check_carrier"](), "edges": sorted(map("".join, EDGES)),
            "retained_floor_to_move": ["1/2", "-2"],
            "original_blocks": {v: ["".join(sorted(group)) for group in row] for v, row in original.items()},
            "frozen_negative": {**negative, "criterion": "r < -1 or 2 < r", "retained": before},
            "frozen_control": {**alternative, "drawing": frozen_control},
            "moved_original": {**positive, "drawing": moved_extension},
            "frozen_supports": {v: list(map(str, h)) for v, h in core.items()},
            "moved_support_W": list(map(str, moved["W"]))}


def four_support_fixture():
    """No marked CF. The X ray choices put both W marks strictly on one side."""
    O, U, V = (F(0), F(35)), (F(33), F(-32)), (F(0), F(1))

    def point(x, y):
        return tuple(o+x*(u-o)+y*(v-o) for o, u, v in zip(O, U, V, strict=True))

    relay = previous["relay"]
    cw, fw = (F(1), F(7)), (F(1, 2), F(23))
    supports = {**CORE, "X": relay.line(O, U), "W": relay.line(cw, fw),
                "P": relay.line(point(F(-1), F(0)), point(F(0), F(1, 2))),
                "Q": relay.line(point(F(7, 5), F(0)), point(F(-1), F(2)))}
    intersections = verify_intersections(supports)
    if intersections["P"]["Q"] != point(F(1, 2), F(3, 4)):
        raise ValueError("the two common-singleton contacts moved")
    areas = [relay.det_side(O, U, q) for q in (cw, fw)]
    if not (areas[0]*areas[1] > 0 and ("C", "F") not in EDGES):
        raise ValueError("the common side or unmarked CF control changed")
    if not (intersections["C"]["F"][1] < intersections["C"]["Y"][1] < cw[1] and
            intersections["C"]["F"][1] < intersections["F"]["E"][1] < fw[1]):
        raise ValueError("the W windows should both exclude the geometric CF height")
    fixed = {**BLOCKS, "P": ("X", "QY"), "Q": ("X", "PZ"), "W": ("X", "CF"),
             "C": ("DW", "Y"), "F": ("WZ", "E")}
    adjacency = neighbors(EDGES, LABELS)
    options = split_options(supports, intersections, adjacency, LABELS)
    blocks = {i: fixed.get(i, blocks_for_digit(adjacency[i], choices[0]))
              for i, choices in zip(LABELS, options, strict=True)}
    full = literal(supports, EDGES, blocks)
    delete = set("PQWX")
    stay = {i: row for i, row in supports.items() if i not in delete}
    smaller_edges = {(i, j) for i, j in EDGES if not {i, j} & delete}
    smaller_blocks = {i: [set(group)-delete for group in row] for i, row in blocks.items() if i in stay}
    # A missing block is dropped by the carrier restriction.
    reduced_points = {i+j: intersections[i][j] for i, j in sorted(smaller_edges)}
    rows = {i: [tuple("".join(sorted((i, j))) for j in sorted(group))
                for group in groups if group] for i, groups in smaller_blocks.items()}
    for i, groups in rows.items():
        if len(groups) == 2:
            relay.pin_pair(rows, stay, reduced_points, i)
    members = relay.side.incidence(rows)
    reduced_segments = {k: (min(reduced_points[v] for v in row), max(reduced_points[v] for v in row))
                        for k, row in members.items()}
    reduced = previous["pack"](members, reduced_points, reduced_segments)
    return {"edges": sorted(map("".join, EDGES)), "full": full, "reduced": reduced,
            "WC_WF_oriented_areas": list(map(str, areas)),
            "XW": list(map(str, intersections["X"]["W"])),
            "XY_unmarked": list(map(str, O)), "XZ": list(map(str, U)),
            "retained_blocks": {v: ["".join(sorted(group)) for group in row] for v, row in fixed.items()}}


def bounded_crosscheck():
    rng = random.Random(2026120616)
    results = {"cases": 0, "satisfiable": 0, "unsatisfiable": 0}
    points = [F(i, 2) for i in range(-8, 9)]

    def window():
        lo, hi = sorted(rng.sample(points, 2))
        return (Window(), Window(lower=lo), Window(upper=hi), Window(lo, hi))[rng.randrange(4)]

    for _ in range(120):
        lo, hi = sorted(rng.sample(points, 2))
        anchors = (Anchors(), Anchors(lower=lo), Anchors(upper=hi),
                   Anchors(lo, hi, -1), Anchors(lo, hi, 1))[rng.randrange(5)]
        B, E = window(), window()
        for p, q in product(SINGLETONS, repeat=2):
            found = compare(anchors, B, E, p, q)
            results["cases"] += 1
            results["unsatisfiable" if found is None else "satisfiable"] += 1
    return {"seed": 2026120616, **results}


def threshold_crosscheck():
    results = {"cases": 0, "satisfiable": 0, "unsatisfiable": 0}
    for b0, e0, branch in product((F(1), F(2), F(3)), (F(1), F(2), F(3)), range(4)):
        left, right = F(1)-e0, b0
        lo, hi = ((left, right), (left-F(1, 8), right),
                  (left, right+F(1, 8)), (left+F(1, 8), right-F(1, 8)))[branch]
        got = compare(Anchors(lo, hi, -1), Window(lower=b0), Window(lower=e0), "mutual", "mutual")
        expected = branch in (1, 2)
        if (got is not None) != expected:
            raise ValueError("the exact boundary or the open threshold changed")
        results["cases"] += 1
        results["satisfiable" if expected else "unsatisfiable"] += 1
    return results


def retained_ray_control():
    first = ((1, 0), (1, 0))
    second = ((0, 1), (0, 1))
    blocked = ((-1, -2), (-1, -1))
    open_ray = (blocked[0], (1, 1))
    negative = transversal((first, second, blocked))
    positive = transversal((first, second, open_ray))
    if negative is not None or positive is None:
        raise ValueError("the retained-W ray obstruction changed")
    normal, offset = positive
    return {"negative_rays": (first, second, blocked), "positive_third_ray": open_ray,
            "positive_normal": list(map(str, normal)), "positive_offset": str(offset)}


def main():
    print(json.dumps({"fixed_layout_test": fixture(), "four_support_test": four_support_fixture(),
                      "independent_interval_comparison": bounded_crosscheck(),
                      "exact_threshold_comparison": threshold_crosscheck(),
                      "retained_ray_test": retained_ray_control()},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

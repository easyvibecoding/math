"""Calibrate literal incidence and replay a fixed-input buffered comparison."""

import argparse
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
import runpy
import subprocess
import sys
from time import monotonic

from literal_geometry import audit_drawing, coordinates, formula, pack

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "seam-reuse" / "joint-bridges" / "side-comparison"
helper = runpy.run_path(str(PREVIOUS / "replay.py"))
relay = helper["relay"]


def five_line_blocks(positive):
    rows = {"1": [("c13",), ("c14", "c15")], "2": [("c23",), ("c24", "c25")],
            "3": [("c13", "c23"), ("c34", "c35")],
            "4": [("c14", "c24"), ("c34", "c45")],
            "5": [("c15", "c35"), ("c25", "c45")]}
    if positive:
        rows["5"] = [("c15", "c25"), ("c35", "c45")]
    return rows


def calibration():
    rows = five_line_blocks(True)
    lines = {"1": (F(2), F(1), F(2)), "2": (F(5, 2), F(1), F(5)),
             "3": (F(1), F(1), F(-1)), "4": (F(1), F(0), F(0)), "5": (F(0), F(1), F(0))}
    points = {mark: relay.side.crossing(lines, *mark[1:])
              for row in rows.values() for block in row for mark in block}
    for support in rows:
        relay.pin_pair(rows, lines, points, support)
    full = relay.record_geometry(rows, points, lines, (19, 10, 4, 0))
    return pack(*coordinates(full))


def shifted_input():
    archive = json.loads((PREVIOUS / "results.json").read_text())["opposite"]
    old_edges, old_points, old_segments = coordinates(archive["original"])
    edges, points, segments = coordinates(archive["comparison"])
    old_points.update(w=(F(-1, 4), F(-1)), wg=(F(-1, 4), F(1)))
    old_segments["G0"] = old_points["w"], old_points["wg"]
    old = pack(old_edges, old_points, old_segments)
    areas = [relay.det_side(old_points[p], old_points[a], old_points[s])
             for _, p, a, s in helper["PORTS"]]
    if areas != [F(-1, 2), F(5, 2)]:
        raise ValueError(f"incorrect fixed-input signs: {areas}")

    # The right incoming carrier still runs through w. The new free segments
    # take their incident-point hulls and the six old endpoints stay pinned.
    points.update(old_points)
    for name, marks in edges.items():
        ends = sorted(points[v] for v in marks)
        segments[name] = old_segments.get(name, (ends[0], ends[-1]))
    full = pack(edges, points, segments)
    if any(full["points"][v] != row for v, row in old["points"].items()):
        raise ValueError("a fixed old point moved")
    for e, row in old["segments"].items():
        segment = full["segments"][e]
        if (segment["endpoints"] != row["endpoints"] or
                set(segment["vertices"]) & old["points"].keys() != set(row["vertices"])):
            raise ValueError("a fixed old segment moved or its old incidences changed")
    relay_scope = relay.mix((F(1), F(3, 2)), old_points["w"], F(12, 5))
    if relay_scope != (F(-2), F(-9, 2)):
        raise ValueError("the old continuation parameter did not reach the horizontal obstruction")
    return {"fixed_input": old, "original_areas": list(map(str, areas)), "extension": full,
            "previous_recipe_right_signal": list(map(str, relay_scope))}


def degeneracy_control():
    points = {"a": (0, 0), "b": (F(3, 2), 0), "c": (2, 0), "d": (3, 0),
              "e": (F(5, 4), -1), "f": (F(5, 4), 1), "g": (4, 0)}
    edges = {"first": ("a", "b", "c"), "second": ("b", "c", "d"),
             "vertical": ("e", "f"), "point_segment": ("g",)}
    segments = {"first": (points["a"], points["c"]), "second": ((1, 0), points["d"]),
                "vertical": (points["e"], points["f"]), "point_segment": (points["g"], points["g"])}
    return pack(edges, points, segments)


def replay():
    negative = relay.side.incidence(five_line_blocks(False))
    # An independent read-back must reject a labelled incidence changed by tampering.
    bad = deepcopy(degeneracy_control())
    bad["segments"]["vertical"]["endpoints"] = [["3/2", "-1"], ["3/2", "1"]]
    try:
        audit_drawing(*coordinates(bad))
    except ValueError:
        pass
    else:
        raise ValueError("an unintended labelled incidence was accepted")
    return {"calibration_positive": calibration(), "literal_conventions": degeneracy_control(),
            "calibration_negative_edges": {e: sorted(v) for e, v in negative.items()},
            "shifted_buffered": shifted_input()}


def add_five_line_consequences(solver, points):
    """Redundant consequences of the normalized K5-minus-edge incidences."""
    import z3

    def separated(a, b, c, d):
        return z3.Or(z3.And(a < c, a < d, b < c, b < d), z3.And(c < a, c < b, d < a, d < b))

    ab = []
    for i in (1, 2):
        a = points[f"c{i}5"][0]
        b = points[f"c{i}4"][1]
        x, y = points[f"c{i}3"]
        t = z3.Real(f"line_{i}_diagonal_parameter")
        solver.add(x == a*(1-t), y == b*t, x + y == 1, z3.Or(t < 0, t > 1))
        ab.append((a, b, x))
    (a1, b1, x1), (a2, b2, x2) = ab
    solver.add(separated(x1, x2, 0, 1), separated(b1, b2, 1, 0), separated(a1, 1, a2, 0))


CASE_NAMES = ("five-line-positive-free", "five-line-positive-model", "five-line-obstacle-free",
              "five-line-obstacle-with-consequences", "overlap-crossing-singleton-model",
              "shifted-buffered-free", "shifted-buffered-model")
REQUIRED = {"five-line-positive-model": "sat", "five-line-obstacle-with-consequences": "unsat",
            "overlap-crossing-singleton-model": "sat", "shifted-buffered-model": "sat"}


def solve_case(records, name, timeout_ms):
    import z3

    triangle = {"c34": (0, 1), "c35": (1, 0), "c45": (0, 0)}
    if name.startswith("five-line-positive"):
        edges, points, segments = coordinates(records["calibration_positive"])
    elif name.startswith("five-line-obstacle"):
        edges, points, segments = records["calibration_negative_edges"], {}, {}
    elif name == "overlap-crossing-singleton-model":
        edges, points, segments = coordinates(records["literal_conventions"])
    else:
        shifted = records["shifted_buffered"]
        edges, points, segments = coordinates(shifted["extension"])
        if name == "shifted-buffered-free":
            _, points, segments = coordinates(shifted["fixed_input"])
    hull = name.endswith("-free")
    if not name.endswith("-model") and name.startswith("five-line"):
        points, segments = triangle, {}
    solver, variables, _ = formula(edges, points, segments, timeout_ms=timeout_ms, hull=hull)
    if name.endswith("-with-consequences"):
        add_five_line_consequences(solver, variables)
    answer = str(solver.check())
    reason = solver.reason_unknown() if answer == "unknown" else None
    return {"case": name, "status": "timeout" if reason == "timeout" else answer,
            "solver_answer": answer, "reason": reason, "mode": "hull" if hull else "endpoints",
            "fixed_points": len(points), "fixed_segments": len(segments),
            "assertions": len(solver.assertions()), "z3": z3.get_version_string()}


def solve_all(timeout_ms, wall_ms):
    import z3

    results = []
    for name in CASE_NAMES:
        started = monotonic()
        try:
            process = subprocess.run([sys.executable, "-B", str(Path(__file__).resolve()),
                                      "--solve-case", name, "--timeout-ms", str(timeout_ms)],
                                     check=True, capture_output=True, text=True, timeout=wall_ms/1000)
            result = json.loads(process.stdout)
        except subprocess.TimeoutExpired:
            result = {"case": name, "status": "timeout", "reason": "wall limit", "solver_answer": None}
        result["elapsed_ms"] = round(1000*(monotonic()-started), 1)
        if name in REQUIRED and result["status"] != REQUIRED[name]:
            raise ValueError(f"failed calibration {name}: {result}")
        results.append(result)
    return {"z3": z3.get_version_string(), "logic": "QF_NRA", "engine_timeout_ms": timeout_ms,
            "wall_timeout_ms": wall_ms, "cases": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--solve", action="store_true")
    group.add_argument("--solve-case", choices=CASE_NAMES)
    parser.add_argument("--timeout-ms", type=int, default=5000)
    parser.add_argument("--wall-ms", type=int, default=6500)
    args = parser.parse_args()
    if not (0 < args.timeout_ms <= args.wall_ms):
        parser.error("expected 0 < --timeout-ms <= --wall-ms")
    if args.solve:
        record = solve_all(args.timeout_ms, args.wall_ms)
    elif args.solve_case:
        record = solve_case(replay(), args.solve_case, args.timeout_ms)
    else:
        record = replay()
    print(json.dumps(record, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

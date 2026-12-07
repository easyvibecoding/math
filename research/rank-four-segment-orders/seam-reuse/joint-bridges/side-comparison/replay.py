"""Check the comparison hypergraphs and their rational drawings."""

import importlib.util
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "reference_transfer", HERE.parent / "reference-transfer" / "replay.py"
)
relay = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(relay)
side = relay.side
require = relay.require

PORTS = (("X", "ox", "ax", "v"), ("Y", "oy", "ay", "w"))
BUFFER_PORTS = (("R", "o1", "b1", "s1"), ("T", "o2", "b2", "s2"))


def restrict(rows, lines, points):
    marks = set().union(*side.incidence(rows).values())
    return {v: lines[v] for v in rows}, {v: points[v] for v in marks}


def sign_areas(ports, points):
    return [relay.det_side(points[pivot], points[anchor], points[signal])
            for _, pivot, anchor, signal in ports]


def comparison_rows(old_rows, ports, opposite):
    rows = dict(old_rows)
    for i, ((ref, pivot, anchor, signal), carrier) in enumerate(zip(ports, "EH", strict=True), 1):
        relay.empty_port(old_rows, ref, pivot, anchor, signal)
        rows[ref] = [(pivot, f"O{i}"), (anchor, f"A{i}")]
        rows[carrier] = [(f"A{i}", f"B{i}"), (signal, "U")]
    rows["P"] = [("O1", "B2"), ("B1", "O2")] if opposite else [("O1", "O2"), ("B1", "B2")]
    return rows


def check_extension(old, new):
    for vertex, p in old["points"].items():
        require(new["points"][vertex] == p, f"old point {vertex} moved")
    for edge, data in old["segments"].items():
        target = new["segments"][edge]
        require(target["endpoints"] == data["endpoints"], f"old hull {edge} moved")
        require(set(target["vertices"]) & old["points"].keys() == set(data["vertices"]),
                f"old incidences changed at {edge}")


def load_fixture(opposite, tilt):
    archive = side.tri.load(HERE.parent / "reference-transfer" / "results.json")["fixed_geometry_nonmerge"]
    points = side.tri.point_table(archive["points"])
    if not opposite:
        points["w"], points["wg"] = (F(5, 4), F(1)), (F(5, 4), F(3))
    for label in ("oy", "ay", "Y0", "Y1"):
        x, y = points[label]
        points[label] = x + tilt*y, y
    rows = {"X": [("ox",), ("ax",)], "Y": [("oy",), ("ay",)],
            "F": [("v", "vf")], "G": [("w", "wg")]}
    lines = {key: relay.line(points[a], points[b]) for key, a, b in (
        ("X", "ox", "ax"), ("Y", "oy", "ay"), ("F", "v", "vf"), ("G", "w", "wg")
    )}
    root = relay.record_geometry(rows, points, lines, (12, 6, 3, 8))
    if opposite and tilt == 0:
        require(all(root[key] == archive[key] for key in ("points", "segments")),
                "the archived fixed input no longer matches")
    return rows, lines, points, root


def buffered(opposite, tilt=F(0)):
    rows, lines, points, root = load_fixture(opposite, tilt)
    for i, ((base, pivot, anchor, signal), spoke, output) in enumerate(
        zip(PORTS, "LM", "RT", strict=True), 1
    ):
        o, a, b, s = (prefix + str(i) for prefix in "oabs")
        points[o] = relay.mix(points[pivot], points[base + "1"], F(1, 2))
        points[a] = relay.mix(points[base + "0"], points[anchor], F(1, 2))
        points[b] = relay.mix(points[a], points[signal], F(1, 2))
        points[s] = relay.mix(points[a], points[signal], F(12, 5) if opposite else F(8))
        lines[spoke] = relay.line(points[a], points[b])
        lines[output] = relay.line(points[o], points[b])
        rows[base] = [(pivot, o), (anchor, a)]
        rows[spoke] = [(a, b), (signal, s)]
        rows[output] = [(o,), (b,)]
        points[output + "0"] = relay.mix(points[o], points[b], F(3, 16))
        points[output + "1"] = relay.mix(points[o], points[b], F(1, 4))
        points[f"O{i}"] = relay.mix(points[o], points[b], F(1, 8))
    direct_rows = {"R": [("o1",), ("b1",)], "T": [("o2",), ("b2",)],
                   "L": [("v", "s1")], "M": [("w", "s2")]}
    output_rows = comparison_rows(rows, BUFFER_PORTS, opposite)
    points["U"] = (F(1, 2), -F(9, 2)) if opposite else (F(4), -F(10))
    lines["P"] = relay.line(points["O1"], points["O2"])
    for i, (carrier, ref) in enumerate(zip("EH", "RT", strict=True), 1):
        lines[carrier] = relay.line(points[f"s{i}"], points["U"])
        points[f"A{i}"] = side.crossing(lines, carrier, ref)
        points[f"B{i}"] = side.crossing(lines, carrier, "P")
    for support in "LMEHP":
        relay.pin_pair(output_rows, lines, points, support)
    first_lines, first_points = restrict(rows, lines, points)
    first = relay.record_geometry(rows, first_points, first_lines, (28, 14, 4, 8))
    check_extension(root, first)
    full = relay.record_geometry(output_rows, points, lines, (41, 20, 4, 6))
    check_extension(root, full)
    held_segments = {name: data for name, data in first["segments"].items()
                     if name not in {"R1", "T1"}}
    check_extension({**first, "segments": held_segments}, full)
    areas = sign_areas(PORTS, points)
    transferred = sign_areas(BUFFER_PORTS, points)
    on_reference = [relay.det_side(points[f"O{i}"], points[f"B{i}"], points["U"])
                    for i in (1, 2)]
    require(all(a * b > 0 and b * c > 0 for a, b, c in
                zip(areas, transferred, on_reference, strict=True)), "a relay reversed a sign")
    require((areas[0] * areas[1] < 0) == opposite, "wrong input relation")
    direct_lines, direct_points = restrict(direct_rows, lines, points)
    direct_input = relay.record_geometry(direct_rows, direct_points, direct_lines, (12, 6, 3, 8))
    direct_output_rows = comparison_rows(direct_rows, BUFFER_PORTS, opposite)
    end_lines, end_points = restrict(direct_output_rows, lines, points)
    direct = relay.record_geometry(direct_output_rows, end_points, end_lines, (25, 12, 4, 6))
    return {"original": root, "two_relays": first, "comparison": full,
            "standalone_comparator": {"input": direct_input, "output": direct},
            "input_areas": list(map(str, areas)), "relay_areas": list(map(str, transferred)),
            "local_auxiliary_areas": list(map(str, on_reference)),
            "order_on_auxiliary": sorted(("O1", "O2", "B1", "B2"), key=points.__getitem__)}


def closed_control(record, opposite):
    source = record["standalone_comparator"]["output"]
    source_points = side.tri.point_table(source["points"])
    rows = {"R": [("O1", "O1b"), ("A1", "A1b")],
            "T": [("O2", "O2b"), ("A2", "A2b")],
            "E": [("A1", "B1"), ("s1", "U")], "H": [("A2", "B2"), ("s2", "U")],
            "J": [("A1b", "B1b"), ("s1", "V")], "K": [("A2b", "B2b"), ("s2", "V")]}
    rows["P"] = [("O1", "B2"), ("B1", "O2")] if opposite else [("O1", "O2"), ("B1", "B2")]
    rows["Q"] = [tuple(v + "b" for v in row) for row in rows["P"]]
    points = {v: source_points[v] for v in ("O1", "O2", "A1", "A2", "B1", "B2", "s1", "s2", "U")}
    lines = {v: tuple(map(F, source["supports"][v])) for v in "RTEHP"}
    x, y = points["U"]
    points["V"] = x + F(1, 128), y + F(1, 64)
    for i in (1, 2):
        points[f"O{i}b"] = relay.mix(points[f"O{i}"], points[f"A{i}"], F(1, 128))
    lines["Q"] = relay.line(points["O1b"], points["O2b"])
    for i, (carrier, ref) in enumerate(zip("JK", "RT", strict=True), 1):
        lines[carrier] = relay.line(points[f"s{i}"], points["V"])
        points[f"A{i}b"] = side.crossing(lines, carrier, ref)
        points[f"B{i}b"] = side.crossing(lines, carrier, "Q")
    for support in rows:
        relay.pin_pair(rows, lines, points, support)
    return relay.record_geometry(rows, points, lines, (32, 16, 4, 0))


CYCLE_REFS = "XYZ"
CYCLE_PIECES = (("P", "E", "F"), ("Q", "G", "H"), ("R", "J", "K"))


def triangle_cycle(modes, types=None):
    """The same three-edge seam, with exact witnesses for balanced controls."""
    rows = {ref: [(), ()] for ref in CYCLE_REFS}
    points, lines = {}, {}
    for i, ref in enumerate(CYCLE_REFS):
        if types is not None:
            negative = types[i] == -1
            intercept = (F(0) if negative else F(1)) + F(i, 512)
            slope = F(1, 8) if negative else -F(1, 8)
            lines[ref] = F(1), -slope, slope / 4 - intercept
            points[f"s{i}"] = ((F(3, 5) if negative else F(2, 5)) + F(i, 1024),
                                F(3, 10) + F(i, 2048))
    for i, (aux, left, right) in enumerate(CYCLE_PIECES):
        j = (i + 1) % len(CYCLE_REFS)
        u = f"U{i}"
        os, bs = [], []
        if types is not None:
            height = F(3, 8) + F(i + 1, 4096)
            lines[aux] = F(0), F(1), -height
            points[u] = F(1, 2) + F(i + 1, 997), -F(9, 2) + F((i + 1) ** 2, 991)
        for k, carrier in ((i, left), (j, right)):
            o, a, b = (f"{prefix}{i}{k}" for prefix in "OAB")
            os.append(o)
            bs.append(b)
            ref, signal = CYCLE_REFS[k], f"s{k}"
            rows[ref][0] += (o,)
            rows[ref][1] += (a,)
            rows[carrier] = [(a, b), (signal, u)]
            if types is not None:
                lines[carrier] = relay.line(points[signal], points[u])
                points[o] = side.crossing(lines, ref, aux)
                points[a] = side.crossing(lines, ref, carrier)
                points[b] = side.crossing(lines, aux, carrier)
        rows[aux] = [(os[0], bs[1]), (bs[0], os[1])] if modes[i] == -1 else [tuple(os), tuple(bs)]
    assignments = [list(signs) for signs in product((-1, 1), repeat=len(CYCLE_REFS))
                   if all(signs[i] * signs[(i + 1) % len(signs)] == mode
                          for i, mode in enumerate(modes))]
    if types is None:
        require(not assignments, "negative-cycle control is consistent")
        membership = side.incidence(rows)
        return {**side.verify_hypergraph(membership, (48, 24, 4, 0)),
                "incidences": {edge: sorted(marks) for edge, marks in membership.items()},
                "comparisons": modes, "possible_sign_assignments": assignments}
    require(list(types) in assignments, "control types disagree with the cycle")
    for support in rows:
        relay.pin_pair(rows, lines, points, support)
    areas = [relay.det_side(points[rows[ref][0][0]], points[rows[ref][1][0]], points[f"s{i}"])
             for i, ref in enumerate(CYCLE_REFS)]
    require(all(area * sign > 0 for area, sign in zip(areas, types, strict=True)), "invalid cycle signs")
    return {**relay.record_geometry(rows, points, lines, (48, 24, 4, 0)),
            "comparisons": modes, "possible_sign_assignments": assignments,
            "reference_areas": list(map(str, areas))}


def direct_blockage_control():
    # The proof quantifies over all o1, o2, a1, a2 in their respective slots.
    # This control gives a concrete root parameter in the symmetric subcase.
    o, a = F(1, 4), F(3, 2)
    r_a, r_signal = a - o, 1 - o
    root = r_a / (r_a - r_signal)
    require(root == F(5, 2) and r_a + root * (r_signal - r_a) == 0,
            "direct residual control changed")
    return {"reference_y": str(o), "anchor_y": str(a), "signal_y": "1",
            "root_parameter_along_anchor_to_signal": str(root)}


def main():
    opposite, same = buffered(True), buffered(False)
    result = {"opposite": opposite, "same": same,
              "tilted": {"opposite": buffered(True, F(1, 1024)), "same": buffered(False, F(1, 1024))},
              "closed_controls": {"same_same": closed_control(same, False),
                                  "opposite_opposite": closed_control(opposite, True)},
              "three_port_cycle": {"all_same": triangle_cycle((1, 1, 1), (-1, -1, -1)),
                                   "two_opposite": triangle_cycle((1, -1, -1), (-1, -1, 1)),
                                   "one_opposite": triangle_cycle((1, 1, -1))},
              "direct_blockage_control": direct_blockage_control()}
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

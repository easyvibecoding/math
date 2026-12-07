"""Replay reference transfer, including two literal sequential attachments."""

import importlib.util
import json
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("side_transmission", HERE.parent / "side-transmission" / "replay.py")
side = importlib.util.module_from_spec(spec)
spec.loader.exec_module(side)

require = side.require


def line(a, b):
    x, y = a
    X, Y = b
    require(a != b, "a support needs two distinct points")
    return y-Y, X-x, x*Y-y*X


def mix(a, b, weight):
    return tuple(x + weight*(y-x) for x, y in zip(a, b, strict=True))


def record_geometry(rows, points, lines, expected):
    result = side.verify_geometry(rows, points, lines, expected)
    result["point_count"], result["segment_count"] = len(points), len(result["segments"])
    result["supports"] = {k: list(map(str, row)) for k,row in lines.items()}
    return result


def det_side(a, b, p):
    x, y = a
    return (b[0]-x)*(p[1]-y) - (b[1]-y)*(p[0]-x)


def dyadics():
    return (F(1, 2**k) for k in range(1, 81))


def between_choice(a, b, admissible):
    for weight in dyadics():
        choice = mix(a, b, weight)
        if admissible(choice):
            return choice
    raise ValueError("the rational candidate list was exhausted")


def pin_pair(rows, lines, points, support):
    """Choose private overlap points between the two exclusive blocks."""
    blocks = rows[support]
    require(len(blocks) == 2, "overlap points require two segments")
    coordinate = side.axis(lines[support])
    left, right = sorted(
        [sorted((points[v] for v in block), key=lambda p: p[coordinate]) for block in blocks],
        key=lambda block: block[0][coordinate],
    )
    a, b = left[-1], right[0]
    require(a[coordinate] < b[coordinate], f"overlapping blocks on {support}")
    fresh = []
    for weight in dyadics():
        p = mix(a, b, weight)
        if p in points.values() or any(side.dot(row, p) == 0 for v, row in lines.items() if v != support):
            continue
        fresh.append(p)
        if len(fresh) == 2:
            break
    require(len(fresh) == 2, f"could not choose private overlap points on {support}")
    for j, p in enumerate(fresh):
        points[support+str(j)] = p


def empty_port(rows, baseline, pivot, anchor, signal):
    require(rows[baseline] == [(pivot,), (anchor,)], f"used reference port {baseline}")
    membership = side.incidence(rows)
    owners = sorted(s for s, marks in membership.items() if signal in marks)
    require(len(owners) == 1 and owners[0][0] != baseline, "signal is not an open boundary vertex")


def append_relay(rows, lines, points, baseline, pivot, anchor, signal, output, spoke, tag):
    """Attach one carrier and a fresh oriented reference."""
    empty_port(rows, baseline, pivot, anchor, signal)
    require(side.dot(lines[baseline], points[signal]) != 0, "signal lies on the input reference")
    require(output not in rows and spoke not in rows, "fresh supports already used")

    # Project toward the exclusive marks from the corresponding end of the common gap.
    a, b = points[pivot], points[anchor]
    dimension = side.axis(lines[baseline])
    gap = sorted([points[baseline+"0"], points[baseline+"1"]],
                 key=lambda p: (p[dimension]-a[dimension])/(b[dimension]-a[dimension]))
    O, A, B, S = (prefix+tag for prefix in ("o", "a", "b", "s"))
    existing = set(points.values())

    def free_on_reference(p):
        return p not in existing and all(side.dot(coef, p) != 0 for key, coef in lines.items()
                                         if key != baseline)

    o = between_choice(gap[0], a, free_on_reference)
    s0 = points[signal]

    def good_anchor(p):
        if not free_on_reference(p):
            return False
        candidate = line(p, s0)
        return all(side.dot(candidate, q) != 0 for v, q in points.items() if v != signal)

    a0 = between_choice(gap[1], b, good_anchor)
    carrier = line(a0, s0)

    def good_next_anchor(p):
        if p in existing or any(side.dot(coef, p) == 0 for coef in lines.values()):
            return False
        candidate = line(o, p)
        return all(side.dot(candidate, q) != 0 for q in points.values())

    b0 = between_choice(a0, s0, good_next_anchor)
    next_base = line(o, b0)
    s = between_choice(s0, mix(a0, s0, F(2)), lambda p: p not in existing
                       and all(side.dot(coef, p) != 0 for coef in lines.values()))

    rows = {**rows, baseline: [(pivot, O), (anchor, A)],
            spoke: [(A, B), (signal, S)], output: [(O,), (B,)]}
    lines = {**lines, spoke: carrier, output: next_base}
    points = {**points, O: o, A: a0, B: b0, S: s}
    pin_pair(rows, lines, points, spoke)
    pin_pair(rows, lines, points, output)
    first, second = det_side(a, b, s0), det_side(o, b0, s)
    require(first * second > 0, "the exterior carrier failed the oriented handoff")
    empty_port(rows, output, O, B, S)
    return rows, lines, points, (output, O, B, S), {
        "input": [baseline, pivot, anchor, signal],
        "output": [output, O, B, S],
        "carrier": spoke,
        "new_input_vertices": [O, A],
        "input_area": str(first),
        "output_area": str(second),
    }


def reuse(drawing, w, d):
    archived = side.tri.load(HERE.parent / "side-transmission" / "results.json")[drawing]
    old = side.tri.point_table(archived["points"])
    lines = {v: tuple(map(F, coef)) for v, coef in archived["supports"].items()}
    if old["D"] == d and old["W"] == w:
        points = old
    else:
        old["D"], old["W"] = d, w
        points = side.add_gap_points(side.OPEN, lines, {v: p for v,p in old.items() if v[-1] not in "01"})
    return {**side.OPEN, "B": [("D", "W")]}, {**lines, "B": line(d, w)}, points


def adapter(drawing, w, d):
    rows, lines, points = reuse(drawing, w, d)
    rows["B"] = [("D",), ("W",)]
    pin_pair(rows, lines, points, "B")
    record = record_geometry(rows, points, lines, (19, 10, 4, 1))
    empty_port(rows, "B", "D", "W", "V")
    return rows, lines, points, record


def separated_continuation(rows, lines, points, same):
    left, right = ("X","ZX","FX","v1"), ("Y","ZY","HY","w1")
    records = []
    for index, (next_left, spoke_left, next_right, spoke_right) in enumerate(
        (("L","M","N","O"), ("Q","R","S","T")), start=1
    ):
        rows, lines, points, left, li = append_relay(rows, lines, points, *left,
                                                     next_left, spoke_left, f"x{index}")
        rows, lines, points, right, ri = append_relay(rows, lines, points, *right,
                                                      next_right, spoke_right, f"y{index}")
        keep = F(li["output_area"]) * F(ri["output_area"])
        require((keep > 0) == same, "different oriented references changed the comparison")
        records.append({**record_geometry(rows, points, lines, (20+16*index,10+8*index,4,4)),
                        "left": li, "right": ri})
    return records


def diamond(same):
    lines = {
        "Z": (F(0), F(1), F(0)), "P": (F(0), F(1), F(-10)),
        "X": (F(1), F(0), F(0)), "Y": (F(1), F(0), F(-1)),
    }
    sx = F(12), F(-2)
    sy = (F(11), F(-5)) if same else (F(-7), F(22))
    points = {"v1": sx, "w1": sy, "FX": (F(0), F(12)), "GX": (F(0), F(14)),
              "HY": (F(1), F(13)), "IY": (F(1), F(15))}
    for name, middle, anchor in (("F","v1","FX"), ("G","v1","GX"),
                                 ("H","w1","HY"), ("I","w1","IY")):
        lines[name] = line(points[middle], points[anchor])
    for mark in ("ZX","ZY","PX","PY","ZF","ZH","PG","PI"):
        points[mark] = side.crossing(lines, *mark)
    for v, middle, anchor in (("v0","v1","FX"), ("v2","v1","GX"),
                              ("w0","w1","HY"), ("w2","w1","IY")):
        support = anchor[0]
        mid, old = points[middle], points[anchor]
        points[v] = between_choice(mid, mix(old, mid, F(2)), lambda p: p not in points.values()
                                   and all(side.dot(coef, p) != 0 for name,coef in lines.items()
                                           if name != support))
    rows = {
        "Z": [("ZX","ZY"),("ZF","ZH")], "P": [("PX","PY"),("PG","PI")],
        "X": [("ZX","PX"),("FX","GX")], "Y": [("ZY","PY"),("HY","IY")],
        "F": [("ZF","FX"),("v0","v1")], "G": [("GX","PG"),("v1","v2")],
        "H": [("ZH","HY"),("w0","w1")], "I": [("IY","PI"),("w1","w2")],
    }
    for support in rows:
        pin_pair(rows, lines, points, support)
    full = record_geometry(rows, points, lines, (34, 16, 4, 4))
    areas = {
        "input": [det_side(points["ZX"], points["ZF"], points[v]) for v in ("v0","w0")],
        "output":[det_side(points["PX"], points["PG"], points[v]) for v in ("v2","w2")],
    }
    require(all(a*b > 0 for a,b in zip(areas["input"], areas["output"], strict=True))
            and (areas["input"][0]*areas["input"][1] > 0) == same, "diamond has wrong sides")
    first = {v: row for v,row in rows.items() if v not in {"I","G","P"}}
    first["X"] = [("ZX",), ("FX",)]
    first["Y"] = [("ZY",), ("HY",)]
    active = set().union(*side.incidence(first).values())
    prefix = record_geometry(first, {v:p for v,p in points.items() if v in active},
                                  {v:lines[v] for v in first}, (20, 10, 4, 4))
    empty_port(first, "X", "ZX", "FX", "v1")
    empty_port(first, "Y", "ZY", "HY", "w1")
    separate = separated_continuation(first, {v:lines[v] for v in first},
                                      {v:p for v,p in points.items() if v in active}, same)
    return {"first_layer": prefix, "two_layers_common": full, "separate_continuations": separate,
            "areas": {key: list(map(str, values)) for key,values in areas.items()},
            "saturated_final_reference": "P"}


def cannot_reunite_at_fixed_geometry():
    rows = {"X": [("ox",),("ax",)], "Y": [("oy",),("ay",)],
            "F": [("v","vf")], "G": [("w","wg")]}
    lines = {"X": (F(1),F(0),F(0)), "Y": (F(1),F(0),F(-1)),
             "F": (F(1),F(0),-F(1,4)), "G": (F(1),F(0),-F(3,4))}
    points = {"ox": (F(0),F(0)), "ax": (F(0),F(2)), "oy": (F(1),F(0)), "ay": (F(1),F(2)),
              "v": (F(1,4),F(1)), "vf": (F(1,4),F(3)),
              "w": (F(3,4),F(1)), "wg": (F(3,4),F(3))}
    pin_pair(rows, lines, points, "X")
    pin_pair(rows, lines, points, "Y")
    empty_port(rows, "X", "ox", "ax", "v")
    empty_port(rows, "Y", "oy", "ay", "w")
    return record_geometry(rows, points, lines, (12,6,3,8))


def contracted_seam():
    rows = {v: [tuple(mark for mark in block if mark != "U") for block in groups]
            for v,groups in side.OPEN.items()}
    results = {}
    for name, height in (("opposite", -F(1,4)), ("same", F(5,4))):
        boundary = {"D": (F(1,10),F(0)), "V": (F(1,3),F(1,6)), "W": (1-height,height)}
        points = side.base_points(side.SMALL, boundary)
        del points["U"]
        points = side.add_gap_points(rows, side.SMALL, points)
        results[name] = record_geometry(rows, points, side.SMALL, (16,8,4,3))
    return results


def main():
    reuse_cases = {}
    for height, expected in ((-F(1, 2), F(1,60)), (-F(3, 4), -F(1,120))):
        rows, lines, points = reuse("open_small", (1-height,height), (F(3,5),F(0)))
        record = record_geometry(rows, points, lines, (17, 9, 4, 1))
        area = det_side(points["D"], points["W"], points["V"])
        reference = det_side(points["D"], points["W"], points["AZ"])
        require(area == expected and reference > 0 and points["V"][1]*points["W"][1] < 0,
                "the literal reuse counterexample changed")
        reuse_cases[str(height)] = {"V_area": str(area), "AZ_area": str(reference), **record}

    rails = {}
    for branch, seed, w, d, positive in (
        ("large", "open_large", (F(7,2),-F(5,2)),(F(1,10),F(0)),True),
        ("small", "open_small", (F(7,4),-F(3,4)),(F(3,5),F(0)),False),
    ):
        rows, lines, points, root = adapter(seed,w,d)
        port = ("B","D","W","V")
        stages = []
        previous = root
        for j, (output, spoke) in enumerate((("X","M"),("Y","N")), start=1):
            rows, lines, points, port, info = append_relay(rows, lines, points, *port,
                                                          output, spoke, str(j))
            require((F(info["input_area"]) > 0) == positive, "wrong relay sign")
            geometry = record_geometry(rows, points, lines, (19+8*j,10+4*j,4,1))
            require(all(geometry["segments"][name]["endpoints"] == data["endpoints"]
                        for name,data in previous["segments"].items()), "an old segment hull moved")
            previous = geometry
            stages.append({**geometry, **info})
        rails[branch] = {"adapter": root, "attachments": stages}

    print(json.dumps({"direct_reuse": reuse_cases, "delete_old_contact_U": contracted_seam(),
                      "repeatable_oriented_rail": rails,
                      "two_track_common_reference": {"same": diamond(True), "opposite": diamond(False)},
                      "fixed_geometry_nonmerge": cannot_reunite_at_fixed_geometry()},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

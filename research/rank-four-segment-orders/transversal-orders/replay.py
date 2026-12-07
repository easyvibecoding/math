"""Check triangle extensions and the six-support comparison in rational arithmetic."""

from fractions import Fraction as F
from itertools import accumulate, combinations, permutations, product
from pathlib import Path
import argparse
import json
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
geometry = runpy.run_path(str(HERE.parent /
    "seam-reuse/joint-bridges/reference-transfer/replay.py"))
line, pin_pair, record, require = (geometry[key] for key in
    ("line", "pin_pair", "record_geometry", "require"))
side = geometry["side"]
SIDES = "ABC"
BASE_ROWS = {
    support: [(f"v{i}", f"v{(i + 1) % 3}"), (f"x{i}",)]
    for i, support in enumerate(SIDES)
} | {"X": [("x0", "x1", "x2")]}
COPIED_ROWS = BASE_ROWS | {
    support: [BASE_ROWS[support][0], (f"x{i}", f"y{i}")]
    for i, support in enumerate(SIDES)
} | {"Y": [("y0", "y1", "y2")]}
RING = {
    "A": ("BD", "CX"),
    "B": ("AC", "DY"),
    "C": ("AB", "XY"),
    "D": ("AB", "XY"),
}
TRIPLES = {"X": "ACD", "Y": "BCD"}


def middle(points, labels):
    return sorted(labels, key=points.__getitem__)[1]


def old_triangle(heights):
    vertices = {f"v{i}": point for i, point in enumerate(
        ((F(0), F(0)), (F(1), F(0)), (F(0), F(1))))}
    lines = {support: line(vertices[f"v{i}"], vertices[f"v{(i + 1) % 3}"])
             for i, support in enumerate(SIDES)}
    a, b, c = map(F, heights)
    lines["X"] = (b-a, c-a, a)
    points = vertices | {f"x{i}": side.crossing(lines, support, "X")
                         for i, support in enumerate(SIDES)}
    for support in SIDES:
        pin_pair(BASE_ROWS, lines, points, support)
    return lines, points


def on_closed_segment(p, ends):
    a, b = (tuple(map(F, end)) for end in ends)
    return (side.dot(line(a, b), p) == 0
            and all(min(x, y) <= z <= max(x, y) for x, y, z in zip(a, b, p, strict=True)))


def offset_marks(lines, level):
    a, b, c = lines["X"]
    enlarged = lines | {"Y": (a, b, c-level)}
    marks = {f"y{i}": side.crossing(enlarged, support, "Y")
             for i, support in enumerate(SIDES)}
    return enlarged, marks


def eligible(level, lines, points, old):
    enlarged, marks = offset_marks(lines, level)
    if any(side.dot(enlarged["Y"], p) == 0 for p in points.values()):
        return None
    for i, support in enumerate(SIDES):
        owners = {
            segment for segment, entry in old["segments"].items()
            if on_closed_segment(marks[f"y{i}"], entry["endpoints"])
        }
        if owners != {support + "1"}:
            return None
    return enlarged, marks


def triangle_extension(heights, crowded=False):
    lines, points = old_triangle(heights)
    rows, new_rows = BASE_ROWS, COPIED_ROWS
    bare = record(rows, points, lines, (12, 7, 4, 0))
    start = F(min(heights), 2)
    if crowded:
        for decrease in range(30):
            level = start / (2**decrease)
            first = eligible(level, lines, points, bare)
            if first is not None:
                break
        else:
            raise ValueError("the uncrowded control did not extend")
        start = level
        x, y = first[1]["y0"]
        # A vertical segment crosses side A at the candidate mark but its
        # two old endpoints stay off all prescribed supports.
        for decrease in range(1, 30):
            step = F(1, 2**decrease)
            new = {"f": (x, y+step), "g": (x, y-step)}
            if all(p not in points.values() and all(side.dot(eq, p) for eq in lines.values())
                   for p in new.values()) and all(p[0] != x for p in points.values()):
                break
        else:
            raise ValueError("no exact surrounding segment for the control")
        points |= new
        lines = lines | {"F": line(new["f"], new["g"])}
        rows = rows | {"F": [("f", "g")]}
        new_rows = new_rows | {"F": [("f", "g")]}
    extra = int(crowded)
    old = record(rows, points, lines, (12 + 2*extra, 7 + extra, 4, 2*extra))
    if crowded:
        require(eligible(start, lines, points, old) is None,
                "the surrounding segment did not block the first offset")
    for halvings in range(40):
        level = start / (2**halvings)
        choice = eligible(level, lines, points, old)
        if choice is not None:
            break
    else:
        raise ValueError("no admissible small rational offset")
    enlarged, marks = choice
    merged = points | marks
    joined = record(new_rows, merged, enlarged, (15 + 2*extra, 8 + extra, 4, 2*extra))
    require(all(data["endpoints"] == joined["segments"][name]["endpoints"]
                for name, data in old["segments"].items()), "old endpoints moved")
    expected = next(i for i in range(3) if heights[(i+2) % 3] == 2)
    require(middle(merged, [f"x{i}" for i in range(3)]) == f"x{expected}"
            and middle(merged, [f"y{i}" for i in range(3)]) == f"y{expected}",
            "the middle label changed")
    rays = "".join("+" if heights[i] > heights[(i+1) % 3] else "-" for i in range(3))
    return {"triangle_values": heights, "rays": rays, "middle_index": expected,
            "halvings": halvings, "preserved_segments": old["segment_count"],
            "offset": str(level), "drawing": joined}


def rank_five_boundary():
    lines, points = old_triangle((1, 2, 3))
    a, b, c = lines["X"]
    levels = {"Y": F(1, 4), "Z": F(1, 2)}
    rows = BASE_ROWS | {key: [(key.lower()+"0", key.lower()+"1", key.lower()+"2")]
                       for key in levels}
    lines |= {key: (a, b, c-level) for key, level in levels.items()}
    for i, support in enumerate(SIDES):
        rows[support] = [BASE_ROWS[support][0], (f"x{i}", f"y{i}", f"z{i}")]
        for key in levels:
            points[key.lower()+str(i)] = side.crossing(lines, support, key)
        for pin, level in enumerate((F(2, 3), F(3, 4))):
            auxiliary = lines | {"G": (a, b, c-level)}
            points[support+str(pin)] = side.crossing(auxiliary, support, "G")
    return record(rows, points, lines, (18, 9, 5, 0))


def parallel(first, second):
    first, second = tuple(map(F, first)), tuple(map(F, second))
    points = {f"{row}{i}": (a, F(h))
              for h, row, triple in ((0, "x", first), (1, "y", second))
              for i, a in enumerate(triple)}
    lines = {support: line(points[f"x{i}"], points[f"y{i}"])
             for i, support in enumerate(SIDES)} | {"X": (0, 1, 0), "Y": (0, 1, -1)}
    require(len(set(first)) == len(set(second)) == 3, "each triple must have three marks")
    indices = sorted(range(3), key=first.__getitem__)
    adjacent = list(zip(indices[:-1], indices[1:], strict=True))
    low = [first[j]-first[i] for i, j in adjacent]
    high = [second[j]-second[i] for i, j in adjacent]
    diff = [b-a for a, b in zip(low, high, strict=True)]
    predicted = (all(step > 0 for step in low+high) and diff[0]*diff[1] > 0
                 and high[0]*low[1] != high[1]*low[0])
    heights = {}
    for i, j in combinations(range(3), 2):
        denom = (second[i]-first[i]) - (second[j]-first[j])
        heights[f"{i}{j}"] = (first[j]-first[i])/denom if denom else None

    values = list(heights.values())
    geometric = (None not in values and len(set(values)) == 3
                 and (all(v < 0 for v in values) or all(v > 1 for v in values)))
    require(geometric == predicted, "the gap and corner tests disagreed")
    answer = {"first": list(map(str, first)), "second": list(map(str, second)),
              "extends": predicted, "corner_heights": {pair: str(value) if value is not None else None
                                                       for pair, value in heights.items()}}
    if predicted:
        for i, support in enumerate(SIDES):
            corner = side.crossing(lines, SIDES[(i-1) % 3], support)
            points[f"v{i}"] = corner
        for support in SIDES:
            pin_pair(COPIED_ROWS, lines, points, support)
        answer["drawing"] = record(COPIED_ROWS, points, lines, (15, 8, 4, 0))
    return answer


def contact(a, b):
    return "".join(sorted(a+b))



def five_witness(b, c, d, u, v, slope, d_singleton="B", binary=False):
    lines = {"X": (1, 0, 0), "Y": (0, 1, 0), "C": (1/c, 1/u, -1),
             "D": (1/d, 1/v, -1), "B": (1, -slope, -b)}
    cols = {"X": F(0), "B": b, "C": c, "D": d}
    order = sorted(cols, key=cols.__getitem__)
    mate = order[order.index("X") ^ 1]
    choose = (mate, sorted("CDY", key={"C": u, "D": v, "Y": F(0)}.__getitem__)[1],
              sorted("BCD", key=cols.__getitem__)[1])
    rows = {"X": [("CX", "DX", "XY")], "B": [("BC", "BD", "BY")],
            "C": [("BC",), ("CX", "CY")], "D": [("BD",), ("DX", "DY")],
            "Y": [("XY", contact("Y", mate)),
                  tuple(contact("Y", x) for x in "BCD" if x != mate)]}
    if d_singleton == "X":
        rows["D"] = [("DX",), ("BD", "DY")]
    points = {key: side.crossing(lines, *key) for key in
              sorted({x for blocks in rows.values() for block in blocks for x in block})}
    middle_b = next(x for x in middle(points, rows["B"][0]) if x != "B")
    pins = "CDY"
    expected = (14, 8, 4, 0)
    if binary:
        rows["X"] = [("XY",), ("CX", "DX")]
        rows["B"] = [("BY",), ("BC", "BD")]
        pins += "XB"
        expected = (18, 10, 4, 0)
    for support in pins:
        pin_pair(rows, lines, points, support)
    record(rows, points, lines, expected)
    return "".join((*choose, middle_b))


def five_support_comparison():
    forbidden = {"CDB", "DCB"}
    expected = {t+m+n+j for t, m, n, j in product("BCD", "CDY", "BCD", "CDY")
                if t != n and t+m+n not in forbidden}
    witnesses = {}
    alternative = {}
    expected_alt = {m+j for m, j in product("CDY", repeat=2)} - {"DC"}
    orientations = list(product(permutations("CDY"), permutations("BCDX")))
    for gaps in product((1, 2, 3), repeat=5):
        x = list(accumulate((0, *gaps[:2])))
        y = list(accumulate((0, *gaps[2:])))
        for first, second in orientations:
            x_at = dict(zip(first, x, strict=True))
            y_at = dict(zip(second, y, strict=True))
            u, v = (F(x_at[i]-x_at["Y"]) for i in "CD")
            b, c, d = (F(y_at[i]-y_at["X"]) for i in "BCD")
            crossing = ((d-b)*c/u - (c-b)*d/v)/(c-d)
            cuts = sorted({-b/u, -b/v, -c/u, -d/v, crossing})
            candidates = [cuts[0]-1, *((lo+hi)/2 for lo, hi in zip(cuts[:-1], cuts[1:])),
                          cuts[-1]+1]
            for slope in candidates:
                if (c-b)*(-b-slope*u) <= 0:
                    continue
                t = second[second.index("X") ^ 1]
                m, n = first[1], [i for i in second if i != "X"][1]
                ordinate = {"C": (c-b)/(slope+c/u), "D": (d-b)/(slope+d/v), "Y": F(0)}
                j = sorted(ordinate, key=ordinate.__getitem__)[1]
                key = t+m+n+j
                args = (b, c, d, u, v, slope)
                if (d-b)*(-b-slope*v) > 0:
                    require(key in expected, "a forbidden analytic profile appeared")
                    if key not in witnesses:
                        require(five_witness(*args) == key, "wrong five-support profile")
                        witnesses[key] = list(map(str, args))
                if t == "C" and ordinate["D"]/v < 1:
                    pair = m+j
                    require(pair in expected_alt, "a forbidden pair on the spare rows appeared")
                    if pair not in alternative:
                        require(five_witness(*args, d_singleton="X") == key,
                                "wrong profile with the altered D block")
                        if "Y" not in pair:
                            require(five_witness(*args, d_singleton="X", binary=True) == key,
                                    "wrong binary profile")
                        alternative[pair] = list(map(str, args))
            if witnesses.keys() == expected and alternative.keys() == expected_alt:
                separate = {t+m+j for t, m, _, j in witnesses}
                require(len(separate) == 27, "not all orders on the spare rows occurred")
                fixed = tuple(map(F, (4, 3, 10, 1, 2, 1)))
                require(five_witness(*fixed, d_singleton="X") == "CCBY",
                        "wrong fixed-axis example")
                return {"witnesses": witnesses, "excluded_X_Y_profiles": sorted(forbidden),
                        "fixed_axis_boundary": {"coordinates_and_slope": list(map(str, fixed)),
                                                "middle_pair": "CY"},
                        "spare_rows_pairs": sorted(separate),
                        "two_spare_slots_with_altered_D": alternative,
                        "literal_pairs_checked": 14 * 8 * (len(witnesses) + len(alternative) + 1) + 3*18*10}
    raise ValueError("five-support witness search exhausted its fixed grid")



def two_copy_overlap():
    # Start with a disjoint union and identify B of copy one with X of copy two.
    letters = "XYBCD"
    carrier = ("XY", "XC", "XD", "YC", "YD", "YB", "CB", "DB")
    counts = {}
    attempts = 0
    for size in range(5):
        for left, right in product(combinations("XYCD", size), permutations("YBCD", size)):
            attempts += 1
            renamed = dict(zip(right, left, strict=True)) | {"X": "B"}
            renamed = {v: renamed.get(v, v.lower()) for v in letters}
            edges = {contact(*pair) for pair in carrier}
            edges |= {contact(*(renamed[v] for v in pair)) for pair in carrier}
            degree = {v: sum(v in pair for pair in edges) for v in set("".join(edges))}
            if max(degree.values()) > 4:
                continue
            first, last = "X", renamed["B"]
            key = f"{len(degree)}/{int(first != last)}/{degree[first]}/{degree[last]}"
            counts[key] = counts.get(key, 0)+1
    require(attempts == 209 and counts == {"5/0/3/3": 6, "5/1/4/4": 18, "6/0/4/4": 6},
            "wrong support-identification counts")
    return {"partial_matchings": attempts, "degree_bounded_cases": counts}


def hinge_witness():
    affine = runpy.run_path(str(HERE.parent /
        "shared-subdivision/free-port-gluing-replay.py"))
    move = affine["affine"](
        [(F(-1, 3), F(0)), (F(0), F(2, 5)), (F(1, 7), F(6, 7))],
        [(F(0), F(1, 3)), (F(2), F(0)), (F(1, 4), F(3, 4))])
    base = ((F(0), F(0)), (F(1), F(0)), (F(0), F(1)))
    zero, horizontal, vertical = base
    lines = {"X": line(zero, vertical), "C": line(zero, horizontal),
             "L": line(horizontal, vertical), "B": line(move(zero), move(vertical)),
             "D": line(move(zero), move(horizontal)), "R": line(move(horizontal), move(vertical))}
    rows = {"X": [("CX", "DX", "LX")], "B": [("BC", "BD", "BR")],
            "C": [("BC",), ("CX", "CL")], "D": [("DX",), ("BD", "DR")],
            "L": [("CL", "LX", "LR")], "R": [("BR", "DR", "LR")]}
    points = {key: side.crossing(lines, *key) for key in
              sorted({name for row in rows.values() for block in row for name in block})}
    require(middle(points, rows["X"][0]) == "DX" and middle(points, rows["B"][0]) == "BC",
            "the hinged drawing did not restore the excluded pair")
    for support in "CD":
        pin_pair(rows, lines, points, support)
    return record(rows, points, lines, (13, 8, 4, 0))


def ring_witness(profile, data):
    require(len(data) == 8 and all(type(x) is int for x in data), "invalid coordinate data")
    p, q, r, s, u, v, k, l = (F(x, 8) for x in data)
    lines = {"A": (0, 1, 0), "B": (1, 0, 0), "C": (1/p, 1/q, -1),
             "D": (1/r, 1/s, -1), "X": (1/u, k, -1), "Y": (l, 1/v, -1)}
    first, mid_first, second, mid_second = profile
    layout = RING | {
        support: (mate+other, "".join(a for a in TRIPLES[support] if a != mate))
        for support, mate, other in (("X", first, "Y"), ("Y", second, "X"))
    }
    rows = {support: [tuple(contact(support, n) for n in block) for block in blocks]
            for support, blocks in layout.items()}
    points = {key: side.crossing(lines, *key) for key in
              sorted({key for blocks in rows.values() for block in blocks for key in block})}
    for support in rows:
        pin_pair(rows, lines, points, support)
    closed = record(rows, points, lines, (24, 12, 4, 0))
    for support, expected in (("X", mid_first), ("Y", mid_second)):
        triple = [contact(support, n) for n in TRIPLES[support]]
        require(middle(points, triple) == contact(support, expected), "wrong middle in witness")

    return rows, points, lines


def open_rows(rows, deleted):
    opened = {
        support: [tuple(mark for mark in block if mark not in deleted) for block in blocks]
        for support, blocks in rows.items()
    }
    for support in TRIPLES:
        opened[support] = [tuple(mark for block in opened[support] for mark in block)]
    return opened


def read_open(rows, points, lines, count):
    marks = set().union(*side.incidence(rows).values())
    checked = record(rows, {name: points[name] for name in marks}, lines, (count, 10, 4, 0))
    return checked["point_count"] * checked["segment_count"]


def renamed_ring(rows, points, lines):
    # This automorphism of the four fixed splits exchanges the two outputs.
    relabel = dict(zip("ABCDXY", "BADCYX", strict=True))

    def mark_label(name):
        a, b = name
        return contact(relabel[a], relabel[b]) if b in relabel else relabel[a]+b

    return ({relabel[v]: [tuple(mark_label(mark) for mark in block) for block in row]
             for v, row in rows.items()},
            {mark_label(mark): point for mark, point in points.items()},
            {relabel[v]: eq for v, eq in lines.items()})


def freed_slots(layouts):
    evidence = {}
    literal_pairs = 0
    for a, b in product(TRIPLES["X"], TRIPLES["Y"]):
        witnesses = {}
        deleted = {contact("X", a), contact("Y", b)}
        for profile, original in layouts.items():
            for swapped, (rows, points, lines) in enumerate((original, renamed_ring(*original))):
                opened = open_rows(rows, deleted)
                state = "".join(next(v for v in mark if v != support)
                                for support in TRIPLES
                                for mark in (middle(points, opened[support][0]),))
                if state in witnesses:
                    continue
                literal_pairs += read_open(opened, points, lines, 18)
                witnesses[state] = {"source": profile, "swapped": bool(swapped)}
        expected = {x+y for x, y in product(TRIPLES["X"].replace(a, "") + "Y",
                                           TRIPLES["Y"].replace(b, "") + "X")}
        require(set(witnesses) == expected, "a freed-slot configuration lacks a witness")
        evidence[a+b] = witnesses
    return {"witnesses": evidence, "literal_pairs_checked": literal_pairs}


def ring_comparison(sweep):
    fixtures = json.loads((HERE / "witnesses.json").read_text())
    classes = {s+m+t+n for s, m, t, n in product("ACD", "ACD", "BCD", "BCD")
               if s != m and t != n}
    require(set(fixtures) <= classes, "an impossible profile was labelled as a fixture")
    sweep_output = subprocess.check_output([str(sweep.absolute())], text=True).splitlines()
    prof, counts = sweep_output[:-1], sweep_output[-1]
    found, prefixes, completed = map(int, counts.split())
    require(found == len(prof) and sorted(set(fixtures)) == prof, "sweep and witnesses disagree")
    impossible = sorted(classes - fixtures.keys())
    require(impossible == ["ACDB", "ADCB", "CABD", "CADB", "DABC"], "wrong complement")
    pairs = sorted({m+n for _, m, _, n in fixtures})
    require(pairs == [m+n for m, n in product("ACD", "BCD")], "open relation is not full")
    layouts = {profile: ring_witness(profile, data) for profile, data in fixtures.items()}
    checks = len(layouts) * 24 * 12
    for rows, points, lines in layouts.values():
        checks += read_open(open_rows(rows, {"XY"}), points, lines, 19)
    return {"possible_profiles": prof, "excluded_profiles": impossible,
            "open_middle_pairs": pairs, "literal_pairs_checked": checks,
            "sweep_prefixes": prefixes, "completed_sweeps": completed,
            "freed_slots": freed_slots(layouts)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sweep", type=Path, required=True)
    args = parser.parse_args()
    triangles = [triangle_extension(h) for h in permutations(range(1, 4))]
    require(len({case["rays"] for case in triangles}) == 6, "the six rays did not occur")
    controls = [parallel((0, 1, 3), values) for values in
                ((0, 2, 7), (0, 2, F(5, 2)), (0, 2, 6), (0, F(1, 2), 2), (7, 2, 0))]
    require([case["extends"] for case in controls] == [True, False, False, True, False],
            "wrong parallel controls")
    print(json.dumps({"triangle_orders": triangles, "crowded_extension": triangle_extension(
        (1, 2, 3), crowded=True), "parallel": controls,
        "rank_five_boundary": rank_five_boundary(),
        "five_support_comparison": five_support_comparison(),
        "two_copy_overlap": two_copy_overlap(), "hinged_counterexample": hinge_witness(),
        "six_support_comparison": ring_comparison(args.sweep)}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

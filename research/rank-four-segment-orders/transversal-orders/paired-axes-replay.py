"""Rebuild the four simultaneous middle labels on two common axes."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import json
import runpy

HERE = Path(__file__).resolve().parent
g = runpy.run_path(str(HERE / "replay.py"))
side, pin_pair, record, contact, require = (g[key] for key in
    ("side", "pin_pair", "record", "contact", "require"))

PORTS = "XLBR"
PAIRS = ("XL", "BR")
# Q denotes the within-pair crossing, not an extra support.
POSITIONS = {"C": (F(-1), F(-2)), "D": (F(2), F(3)), "Q": (F(1, 2), F(1, 3))}
ROWS = {"C": [("CX", "CL"), ("BC", "CR")],
        "D": [("DX", "DL"), ("BD", "DR")]}
for first, second in PAIRS:
    neighbor = contact(first, second)
    for row in (first, second):
        ROWS[row] = [(contact("C", row), contact("D", row), neighbor)]


def straddles(first, second, label):
    return (first == label) != (second == label)


def straddling_test(profile):
    x, l, b, r = profile
    return all(not (straddles(x, l, label) and straddles(b, r, label))
               for label in "CD")


def paired_template(a, b):
    t, s = POSITIONS[a][0], POSITIONS[b][1]
    return [(F(1), F(1)), ((1-t)/(1-s), t/s)]


def axis_scales(first, second):
    left = first[0]*first[1] < 0
    right = second[0]*second[1] < 0
    require(not (left and right), "both groups straddle the same axis origin")
    if left:
        return F(1), (1+max(map(abs, first)))/min(map(abs, second))
    if right:
        return -(1+max(map(abs, second)))/min(map(abs, first)), F(1)
    return F(-1), F(1)


def combined_template(profile):
    x, l, b, r = profile
    first, second = paired_template(x, l), paired_template(b, r)
    scales = [axis_scales([p[j] for p in first], [p[j] for p in second]) for j in (0, 1)]
    return [tuple(p[j]*scales[j][i] for j in (0, 1))
            for i, group in enumerate((first, second)) for p in group]


def read_contacts(intercepts):
    lines = {"C": (0, 1, 0), "D": (1, 0, 0)} | {
        row: (1/c, 1/d, -1) for row, (c, d) in zip(PORTS, intercepts, strict=True)}
    cuts = {contact(a, b): side.crossing(lines, a, b) for a, b in combinations(lines, 2)}
    require(len(set(cuts.values())) == len(cuts), "concurrent witness supports")
    marks = {name: cuts[name] for row in ROWS.values() for block in row for name in block}
    mids = []
    for row in PORTS:
        mid = g["middle"](marks, ROWS[row][0])
        neighbor = next(v for v in mid if v != row)
        mids.append(neighbor if neighbor in "CD" else "Q")
    return lines, marks, "".join(mids)


def replay_profile(profile, seed, split=None):
    bare = combined_template(profile)
    rows = dict(ROWS)
    if split:
        for row, single in split.items():
            only = contact(row, single)
            rows[row] = [(only,), tuple(mark for mark in ROWS[row][0] if mark != only)]
    rng = Random(seed)
    for power in range(5, 25):
        for _ in range(24):
            offsets = [F(rng.randint(-12, 12), 2**power) for _ in range(8)]
            trial = [tuple(p[j]+offsets[2*i+j] for j in (0, 1)) for i,p in enumerate(bare)]
            if any(0 in p for p in trial):
                continue
            try:
                lines, points, actual = read_contacts(trial)
                if actual != profile:
                    continue
                for row in rows:
                    if len(rows[row]) == 2:
                        pin_pair(rows, lines, points, row)
                added_rows = len(split) if split else 0
                expected = (14 + 2*added_rows, 8 + added_rows, 4, 0)
                record(rows, points, lines, expected)
            except ValueError:
                continue
            return {"intercepts": [list(map(str, p)) for p in trial],
                    "literal_pairs_checked": expected[0]*expected[1]}
    raise ValueError(f"no generic witness for {profile}")



def carrier_identifications():
    contacts = {name for row in ROWS.values() for block in row for name in block}
    bounded = {}
    seen = 0
    for size in range(6):
        for retained, incoming in product(combinations("XCDLR", size),
                                          permutations("BCDLR", size)):
            seen += 1
            shared = dict(zip(incoming, retained, strict=True)) | {"X": "B"}
            name = {v: shared.get(v, v.lower()) for v in "XBCDLR"}
            union = contacts | {contact(*(name[v] for v in edge)) for edge in contacts}
            degree = {v: sum(v in edge for edge in union) for v in set("".join(union))}
            if max(degree.values()) > 4:
                continue
            first, last = "X", name["B"]
            signature = f"{size+1}/{int(first != last)}/{degree[first]}/{degree[last]}"
            bounded[signature] = bounded.get(signature, 0) + 1
    require(seen == 1546 and bounded == {
        "5/0/4/4": 4, "5/1/4/4": 4, "6/0/3/3": 2, "6/0/4/4": 6,
        "6/1/3/3": 2, "6/1/4/4": 18}, "unexpected degree-bounded overlaps")
    return {"examined": seen, "degree_bounded_cases": bounded}


def main():
    profiles = ["".join(chars) for chars in product("CDQ", repeat=4) if straddling_test(chars)]
    require(len(profiles) == 53, "incorrect count of analytic profiles")
    exact = {p: replay_profile(p, 2806 + i) for i, p in enumerate(profiles)}
    expected_projection = {"CR", "CD", "DC", "DD", "DR", "LC", "LD", "LR"}
    representatives = {}
    for i, profile in enumerate(exact):
        if profile[1] == "C" or profile[3] == "C":
            continue
        pair = ("L" if profile[0] == "Q" else profile[0]) + (
                 "R" if profile[2] == "Q" else profile[2])
        if pair not in representatives:
            representatives[pair] = {"profile": profile, **replay_profile(
                profile, 2906 + i, split={"L": "C", "R": "C"})}
    require(set(representatives) == expected_projection, "wrong projected order pairs")
    print(json.dumps({"four_way_witnesses": exact, "projection_same_singleton": representatives,
                      "carrier_identifications": carrier_identifications()},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

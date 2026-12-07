"""Check a complete set of small three-path return certificates."""

from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
anchor_lifts = runpy.run_path(str(HERE / "anchored-smoothing-replay.py"))
require = anchor_lifts["require"]
VERTICES = "WXYZ"
PATH_TYPES = ((0, 1), (0, 2), (1, 2))
OUTER_ENDPOINTS = {
    "negative": ((0, 1, 0), (0, 0, -1)),
    "above_one": ((0, 1, 1), (0, 0, 1)),
}


def internal_edges(paths):
    return [tuple(sorted((a, b))) for path in paths for a, b in zip(path, path[1:])]


def profiles():
    for type_y, type_z in product(PATH_TYPES[1:], PATH_TYPES):
        types = dict(zip(VERTICES, ((0, 1), (0, 1), type_y, type_z)))
        tails = [[v for v in VERTICES if v != first and color in types[v]]
                 for color, first in enumerate("WXY")]
        for suffixes in product(*(permutations(tail) for tail in tails)):
            paths = tuple(first + "".join(tail) for first, tail in zip("WXY", suffixes))
            if len(set(internal_edges(paths))) == 5:
                yield paths


def lines_from_roots(slopes, anchor, intercept_z):
    return tuple((m, -m*x) for m, x in zip(slopes[:3], anchor)) + ((slopes[3], intercept_z),)


def contact_abscissas(paths, anchor, equations):
    lines = dict(zip(VERTICES, equations, strict=True))
    positions = {}
    for a, b in internal_edges(paths):
        ma, ba = lines[a]
        mb, bb = lines[b]
        require(ma != mb, "a marked pair is parallel")
        positions[a, b] = (bb - ba) / (ma - mb)
    blocks = {v: [] for v in VERTICES}
    for color, path in enumerate(paths):
        for index, v in enumerate(path):
            neighbors = []
            if index:
                neighbors.append(positions[tuple(sorted((v, path[index - 1])))])
            else:
                neighbors.append(anchor[color])
            if index + 1 < len(path):
                neighbors.append(positions[tuple(sorted((v, path[index + 1])))])
            else:
                neighbors.append(anchor[color])
            blocks[v].append(neighbors)
    return positions, blocks


def differences(blocks, signs):
    return [sgn * (second - first) for v, sgn in zip(VERTICES, signs, strict=True)
            for first in blocks[v][0] for second in blocks[v][1]]


def verify_outer(paths, sector, record):
    slopes = tuple(map(F, record["slopes"]))
    require(all(slopes[:3]), "a first line must cross A transversely")
    signs = record["block_directions"]
    require(len(signs) == 4 and all(sign in (-1, 1) for sign in signs),
            "invalid block direction")
    ordered = []
    for endpoint, b in zip(OUTER_ENDPOINTS[sector], record["free_intercept"], strict=True):
        a = tuple(map(F, endpoint))
        _, blocks = contact_abscissas(paths, a, lines_from_roots(slopes, a, F(b)))
        ordered.append(differences(blocks, signs))
    require(all(lo >= 0 and growth >= 0 and lo + growth > 0
                for lo, growth in zip(*ordered, strict=True)),
            "this certificate does not cover the entire outer interval")


def verify_middle(paths, side, record):
    a = (F(0), F(1), F(1, 2))
    equations = tuple(tuple(map(F, pair)) for pair in record)
    require(all(m and m*x + b == 0 for (m, b), x in zip(equations[:3], a, strict=True)),
            "the three exact roots are not as requested")
    positions, blocks = contact_abscissas(paths, a, equations)
    require(all(max(B) < min(C) or max(C) < min(B) for B, C in blocks.values()),
            "two blocks are not separated")
    if side == "middle_no_left":
        require(min(positions.values()) >= 0, "a mark is left of the normalization interval")
    else:
        require(max(positions.values()) <= 1, "a mark is right of the normalization interval")


def template(record, c):
    a = (F(0), F(1), c)
    if c < 0 or c > 1:
        sector = "negative" if c < 0 else "above_one"
        t = -c if c < 0 else c - 1
        d, growth = map(F, record[sector]["free_intercept"])
        return lines_from_roots(tuple(map(F, record[sector]["slopes"])), a, d + t*growth)
    require(0 < c < 1, "third virtual slot is not distinct")
    mu = c / (1 - c)
    side = "middle_no_left" if mu >= 1 else "middle_no_right"
    return tuple(((F(m) - (mu-1)*F(b))/mu, F(b)) for m, b in record[side])


def literal_control(record, c, seed):
    walks = tuple("A" + path + end for path, end in zip(record["paths"], "BCD"))
    rows = anchor_lifts["path_rows"](walks, ("BC", "CD"))
    for v in "ABCD":
        rows[v] = [tuple(w for block in rows[v] for w in block)]
    for slopes in ((1, -2, 5), (2, 7, -11)):
        old = {"A": (F(0), F(-1), F(0))}
        old |= {v: (F(m), F(-1), -m*x)
                for v, m, x in zip("BCD", slopes, (F(0), F(1), c))}
        try:
            anchor_lifts["intersections"](old)
        except ValueError:
            continue
        break
    else:
        raise ValueError("control did not get a generic retained drawing")
    _, contacts, retained, anchors = anchor_lifts["prepare"](rows, set(VERTICES), old)
    equations = dict(zip(VERTICES, template(record, c), strict=True))
    series = {v: [eq] for v, eq in equations.items()}
    return anchor_lifts["flatten_boundary"](rows, old, contacts, retained, anchors,
                                            series, 1, F(1, 1024), seed, [0, 1, c])


def main(table):
    checked_profiles = list(profiles())
    require(len(checked_profiles) == 16 and len(set(checked_profiles)) == 16,
            "the profile count disagrees with the theorem")
    require(sorted(tuple(c["paths"]) for c in table) == sorted(checked_profiles),
            "missing or duplicate profile")
    controls = []
    for index, case in enumerate(table):
        paths = case["paths"]
        require(set(case) == {"paths", *OUTER_ENDPOINTS, "middle_no_left", "middle_no_right"},
                "missing or unexpected certificate")
        for sector in OUTER_ENDPOINTS:
            verify_outer(paths, sector, case[sector])
        for flank in ("middle_no_left", "middle_no_right"):
            verify_middle(paths, flank, case[flank])
        for c in (F(-7), F(1, 19), F(17, 19), F(5)):
            witness = literal_control(case, c, 1134 + index)
            summary = {"paths": paths, "third_slot": str(c),
                       "max_boundary_shift": witness["max_boundary_shift"],
                       "literal_pairs_checked": witness["literal_pairs_checked"]}
            if index == 0:
                summary["representative"] = witness
            controls.append(summary)
    print(json.dumps({"profile_count": len(checked_profiles), "template_count": 4 * len(table),
                      "literal_layouts": controls}, indent=2, sort_keys=True))


def emit_lean(table):
    def rat(value):
        x = F(value)
        return f"({x.numerator} : ℚ)" if x.denominator == 1 else (
            f"(({x.numerator} : ℚ) / {x.denominator})")

    def lean_list(values):
        return "[" + ", ".join(values) + "]"

    def outer(case):
        slopes = lean_list(map(rat, case["slopes"]))
        directions = lean_list(map(rat, case["block_directions"]))
        intercept = "(" + ", ".join(map(rat, case["free_intercept"])) + ")"
        return f"⟨{slopes}, {intercept}, {directions}⟩"

    def equations(case):
        return lean_list("(" + ", ".join(map(rat, line)) + ")" for line in case)

    print((HERE / "FourSupportCertificates.lean").read_text())
    print("namespace RankFourSupportCertificates\n")
    print("set_option maxRecDepth 4096\nset_option maxHeartbeats 2000000\n")
    names = []
    for i, case in enumerate(table):
        name = f"case{i}"
        names.append(name)
        paths = lean_list(lean_list(str(VERTICES.index(v)) for v in path)
                          for path in case["paths"])
        print(f"def {name} : Entry := ⟨{paths},")
        print(f'  {outer(case["negative"])},')
        print(f'  {outer(case["above_one"])},')
        print(f'  {equations(case["middle_no_left"])},')
        print(f'  {equations(case["middle_no_right"])}⟩')
        print(f"theorem checkCase{i} : checkEntry {name} = true := by decide +kernel\n")
    print("def certificateProfiles : List Profile :=")
    print(f"  {lean_list(names)}.map Entry.paths\n")
    print("theorem checkCoverage :")
    print("    (profiles.length == 16 && certificateProfiles.length == 16 &&")
    print("     profiles.all certificateProfiles.contains &&")
    print("     certificateProfiles.all profiles.contains) = true := by decide +kernel\n")
    print("end RankFourSupportCertificates")

if __name__ == "__main__":
    table = json.loads((HERE / "four-support-templates.json").read_text())
    if sys.argv[1:] == ["--lean"]:
        emit_lean(table)
    else:
        require(not sys.argv[1:], "usage: four-support-templates.py [--lean]")
        main(table)

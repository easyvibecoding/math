"""Replay arbitrary matchings between separated groups of upward receiver rays."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
from string import ascii_letters
import json
import runpy

HERE = Path(__file__).resolve().parent
axes = runpy.run_path(str(HERE / "paired-axes-replay.py"))
ROWS, PORTS = axes["ROWS"], axes["PORTS"]
side, record, pin_pair, contact, require = (axes[k] for k in
    ("side", "record", "pin_pair", "contact", "require"))
middle = axes["g"]["middle"]


def up_chart(profile):
    below = tuple(map(F, (-8, -6, -4, -2)))
    above = tuple(F(k, 5) for k in range(1, 5))
    for ords in product(*(below if mark == "C" else above for mark in profile)):
        if len(set(ords)) != 4 or not (max(ords[:2]) < min(ords[2:])
                                      or max(ords[2:]) < min(ords[:2])):
            continue
        parameters = [1/d for d in ords]
        unit = [1/(1-t) for t in parameters]
        signs = [F(1) if unit[i] > 0 else F(-1) for i in (0, 2)]
        pairs = [tuple(p*signs[j] for p in unit[2*j:2*j+2]) for j in range(2)]
        scales = list(axes["axis_scales"](*pairs))
        if scales[0]*signs[0] == scales[1]*signs[1]:
            homogeneous = 0 if pairs[1][0]*pairs[1][1] < 0 else 1
            scales[homogeneous] *= 2
        cx = [value*signs[j]*scales[j]
              for j in range(2) for value in unit[2*j:2*j+2]]
        return {"C": (F(0), F(1), F(0)), "D": (F(1), F(0), F(0))} | {
            row: (1/c, 1/d, F(-1)) for row,c,d in zip(PORTS,cx,ords,strict=True)}
    raise ValueError(f"no upward chart for {profile}")


def arrange_network(profiles, links):
    charts = [up_chart(profile) for profile in profiles]
    rates = [-row[1]/row[0] for chart in charts for key,row in chart.items() if key in PORTS]
    starts = [-(row[1]+row[2])/row[0] for chart in charts
              for key,row in chart.items() if key in PORTS]
    shift_step = 1 + 2*max(map(abs, starts))
    shear_step = 1 + 2*max(map(abs, rates))
    names, rows, lines = [], {}, {}
    for i, chart in enumerate(charts):
        rename = dict(zip("CD"+PORTS, ascii_letters[6*i:6*i+6], strict=True))
        names.append(rename)
        shift = i*shift_step
        shear = -i*shear_step
        for key, (a,b,c) in chart.items():
            lines[rename[key]] = (a, b-a*shear, c+a*(shear-shift))
        for key,blocks in ROWS.items():
            rows[rename[key]] = [tuple(contact(*(rename[v] for v in pair)) for pair in block)
                                 for block in blocks]
    used = set()
    for i,p,j,q in links:
        require(i != j and p in PORTS and q in PORTS, "bad matching endpoints")
        v,w = names[i][p],names[j][q]
        require(v not in used and w not in used, "a receiver has two new contacts")
        used.update((v,w))
        extra = contact(v,w)
        for row, mapping in ((v,names[i]), (w,names[j])):
            old = rows[row][0]
            core = tuple(mark for mark in old if any(x in mark for x in (mapping["C"],mapping["D"])))
            signal = next(mark for mark in old if mark not in core)
            rows[row] = [core, (signal, extra)]
    return names, rows, lines


def decode(names, profiles, rows, lines):
    cuts = {contact(a,b):side.crossing(lines,a,b) for a,b in combinations(lines,2)}
    require(len(set(cuts.values())) == len(cuts), "nongeneric supports in the control")
    marks = {mark:cuts[mark] for row in rows.values() for block in row for mark in block}
    for mapping, profile in zip(names,profiles,strict=True):
        for row, wanted in zip(PORTS,profile,strict=True):
            v = mapping[row]
            old_triple = [contact(*(mapping[label] for label in original)) for original in ROWS[row][0]]
            require(middle(marks,old_triple) == contact(v,mapping[wanted]),
                    "wrong middle after joining")
    for support in rows:
        if len(rows[support]) == 2:
            pin_pair(rows,lines,marks,support)
    return marks


def replay(profiles, links, seed):
    names, rows, raw = arrange_network(profiles, links)
    rng = Random(seed)
    for exponent in range(8, 24):
        for _ in range(12):
            shifts = iter(F(rng.randint(-9,9), 2**exponent) for _ in range(3*len(raw)))
            lines = {v: tuple(coef+next(shifts) for coef in eq) for v,eq in raw.items()}
            try:
                points = decode(names,profiles,rows,lines)
                m,k = len(profiles),len(links)
                expected = (14*m+5*k, 8*m+2*k, 4, 0)
                record(rows,points,lines,expected)
            except ValueError:
                continue
            return {"literal_pairs_checked": expected[0]*expected[1], "perturbation_power": exponent}
    raise ValueError(f"exhausted rational perturbations for {profiles}")



def cyclic_quadrilaterals():
    fixtures = {
        (0, 1, 2, 3): [(38, 1), (37, -38), (-21, -8), (-1, 14), (-31, 25), (8, -35), (-24, 17), (1, 36)],
        (0, 1, 3, 2): [(3, -6), (-22, 38), (15, -21), (-38, -16), (-25, 6), (-6, -38), (20, -17), (1, 34)],
        (0, 2, 1, 3): [(-1, -28), (-4, 35), (-36, 3), (-35, -32), (-39, -8), (27, 34), (35, -25), (34, -30)],
        (0, 2, 3, 1): [(-33, -11), (-38, 11), (15, -20), (38, 3), (-24, 23), (2, -31), (7, -25), (3, 30)],
        (0, 3, 1, 2): [(36, -28), (28, 25), (20, 19), (26, -34), (11, 6), (8, -25), (-10, -36), (-5, 10)],
        (0, 3, 2, 1): [(-23, 34), (0, 23), (28, 11), (4, 32), (-34, 30), (10, -31), (26, -25), (23, -19)],
        (1, 0, 3, 2): [(26, 26), (22, 35), (-17, 5), (-8, 2), (30, 3), (5, 5), (-30, 13), (0, 27)],
        (1, 2, 3, 0): [(-17, 11), (7, -13), (-26, 12), (34, 37), (-19, 14), (-16, 26), (-2, 27), (-4, -14)],
    }
    coverage = set()
    counts = {}
    for mapping, entries in fixtures.items():
        names = "ABCDEFGH"
        links = {names[i]:names[4+j] for i,j in enumerate(mapping)}
        links |= {v:u for u,v in links.items()}
        rows = {}
        for base in (0,4):
            for i in range(4):
                row = names[base+i]
                prev, nxt, opposite = (names[base+(i+k)%4] for k in (3,1,2))
                rows[row] = [(contact(row,prev),contact(row,links[row])),
                             (contact(row,nxt),contact(row,opposite))]
        lines = {v:(F(m),F(-1),F(c)) for v,(m,c) in zip(names,entries,strict=True)}
        points = {mark:side.crossing(lines,*mark) for blocks in rows.values()
                  for block in blocks for mark in block}
        for base in (0, 4):
            for i in range(4):
                row = names[base+i]
                prev, nxt, opposite = (names[base+(i+k)%4] for k in (3,1,2))
                triple = [contact(row,v) for v in (prev,nxt,opposite)]
                require(middle(points,triple) == contact(row,opposite if i%2==0 else nxt),
                        "incorrect opposite crossing in cyclic witness")
        for v in rows:
            pin_pair(rows,lines,points,v)
        record(rows,points,lines,(32,16,4,0))

        orbit = set()
        for a,b in product((0,2),repeat=2):
            orbit.add(tuple((mapping[(i-a)%4]+b)%4 for i in range(4)))
        require(not coverage.intersection(orbit), "matching orbits overlap")
        coverage.update(orbit)
        counts["".join(map(str,mapping))] = len(orbit)
    require(coverage == set(permutations(range(4))), "cyclic matchings missing")
    return {"state_preserving_rotation_orbits": counts, "all_matchings_and_state_pairs": 96,
            "literal_pairs_checked": len(fixtures)*32*16}


def main():
    states = ["".join(key) for key in product("CD",repeat=4) if axes["straddling_test"](key)]
    require(len(states) == 12, "wrong binary profile count")
    aligned = []
    for i, (first,second) in enumerate(product(states,repeat=2)):
        matching = [(0,a,1,b) for a,b in zip(PORTS,"XBLR",strict=True)]
        aligned.append(replay((first,second),matching,7940+i))
    all_matchings = [
        replay(("CDCC","DDCD"),[(0,a,1,b) for a,b in zip(PORTS,match,strict=True)], 1823+i)
        for i,match in enumerate(permutations(PORTS))
    ]
    cycles = {}
    for size in (3,5):
        profiles = [states[(3*i+1)%len(states)] for i in range(size)]
        links = [(i,a,(i+1)%size,b) for i in range(size) for a,b in (("X","B"),("L","R"))]
        cycles[size] = {"profiles":profiles, "links":links, **replay(profiles,links,1730+size)}
    print(json.dumps({
        "paired_profiles": len(aligned),
        "paired_point_segment_checks": sum(x["literal_pairs_checked"] for x in aligned),
        "all24_matchings": len(all_matchings),
        "matching_point_segment_checks": sum(x["literal_pairs_checked"] for x in all_matchings),
        "cycles": cycles, "cyclic_quadrilaterals": cyclic_quadrilaterals()},
        indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

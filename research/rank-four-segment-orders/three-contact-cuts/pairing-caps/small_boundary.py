"""Exact small nearquartic outcomes and six-support corner certificates."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
GEOMETRY = runpy.run_path(str(ROOT / "fixed-free-layouts/replay.py"))
ORDERS = runpy.run_path(str(ROOT / "five_lines.py"))
PARITY = runpy.run_path(str(ROOT / "projective-chart/parity-replay.py"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
ray_types = runpy.run_path(str(Path(__file__).resolve().parents[1] / "ray-glue-replay.py"))["ray_types"]
SMALL = ROOT.parent / "value-ranked-extensions-2026-12-03/segments/six-line-witnesses.json"
FOUR_PAIRS = tuple(combinations(range(4), 2))


def edge(u, v):
    return tuple(sorted((u, v)))


def choices(v, adjacency):
    row = tuple(sorted(adjacency[v]))
    if len(row) == 3:
        return tuple(((a,), tuple(b for b in row if b != a)) for a in row)
    a, b, c, d = row
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))


def nearquartic_tables():
    bank = json.loads(SMALL.read_text())
    cases = (
        ("K5-minus-edge-plus-isolate", range(1,6), {(1,2)}, 18),
        ("octahedron-minus-edge", range(6), {(0,1),(0,2),(2,3),(4,5)}, 2),
    )
    result = {}
    for name, vertices, absent, expected_misses in cases:
        adjacency = {v: {w for w in vertices if w != v and edge(v,w) not in absent}
                     for v in vertices}
        positive = 0
        negatives = {}
        for word in product(range(3), repeat=len(vertices)):
            key = "".join(map(str, word))
            profile = {v: choices(v, adjacency)[i] for v,i in zip(vertices,word,strict=True)}
            if key in bank[name]:
                data = bank[name][key]
                lines = {v: (Q(data[v][0]),Q(-1),Q(data[v][1])) for v in vertices}
                assert GEOMETRY["generic"](lines) and GEOMETRY["orders_valid"](profile, lines)
                positive += 1
            else:
                normalize = {v:i for i,v in enumerate(vertices)}
                rows = [
                    [[normalize[w] for w in group] for group in profile[v]]
                    for v in vertices
                ]
                proof = PARITY["classify"](rows)
                assert proof["status"] == "nonrealizable" and "parity_certificate" in proof
                negatives[key] = {"profile": rows, "certificate": proof["parity_certificate"]}
        assert len(negatives) == expected_misses
        assert positive == len(bank[name]) and positive + len(negatives) == 3**len(vertices)
        result[name] = {"positive": positive, "negatives": negatives}
    return result


def six_lines(limit):
    rng = Random(5511)
    for _ in range(limit):
        slopes = rng.sample(range(-70,71), 6)
        offsets = rng.choices(range(-75,76), k=6)
        orders = ORDERS["line_orders"](slopes, offsets)
        if orders is not None:
            yield orders, list(zip(slopes, offsets, strict=True))


def corner_table(n, missing, drawings, require_two):
    adjacency = {v: {w for w in range(n) if w != v and edge(v,w) not in missing}
                 for v in range(n)}
    cases = list(product(*(tuple(sorted(adjacency[v])) if v < 4 else choices(v, adjacency)
                           for v in range(n))))
    found = {case: {} for case in cases}
    unresolved = len(cases)
    for examined, (orders, coefficients) in enumerate(drawings, 1):
        marks = [tuple(w for w in order if w in adjacency[v]) for v,order in enumerate(orders)]
        interior = tuple(ORDERS["split"](row[:2], row[2:]) for row in marks[4:])
        windows = [
            (set(row[:middle])-adjacency[v], set(row[middle+1:])-adjacency[v])
            for v,row in enumerate(orders[:4])
            for middle in (row.index(marks[v][1]),)
        ]
        for sides in product((0,1), repeat=4):
            singleton = tuple(marks[v][2*side] for v,side in enumerate(sides))
            witnesses = found[singleton + interior]
            if require_two and len(witnesses) >= 2:
                continue
            before = len(witnesses)
            for a,b in FOUR_PAIRS:
                if (a,b) in missing:
                    legal = b in windows[a][sides[a]] and a in windows[b][sides[b]]
                else:
                    legal = singleton[a] == b and singleton[b] == a
                if legal:
                    witnesses.setdefault((a,b), coefficients)
            if before < 2 <= len(witnesses):
                unresolved -= 1
        if require_two and not unresolved:
            break
    if require_two:
        assert unresolved == 0
    count = Counter(map(len, found.values()))
    return {
        "profiles": len(cases),
        "generic_line_arrays_examined": examined,
        "corner_counts": dict(sorted(count.items())),
        "first_low_corner_profile": next(
            ({"profile": case, "found_corners": sorted(found[case])}
             for case in cases if len(found[case]) < 2), None),
    }


def four_through_six():
    out = {}
    for n, name, missing in (
        (4, "K4", set()),
        (5, "wheel", {(0,1),(2,3)}),
        (6, "complement_P6", {(0,4),(0,1),(1,2),(2,3),(3,5)}),
        (6, "complement_P3_C3", {(0,4),(0,5),(1,2),(1,3),(2,3)}),
        (6, "complement_P2_C4", {(4,5),(0,1),(1,2),(2,3),(0,3)}),
    ):
        drawings = (
            (orders, list(zip(*coefficients, strict=True)))
            for orders,coefficients in ORDERS["labelled_catalogue"](ORDERS["rational_catalogue"](n)).items()
        ) if n <= 5 else six_lines(12000)
        out[name] = corner_table(n, missing, drawings, n == 6)
    assert out["K4"]["corner_counts"] == {0:30,1:48,2:3}
    assert out["wheel"]["corner_counts"] == {1:32,2:111,3:96,4:4}
    return out


def matching_small_shores():
    output = {}
    for n,missing in ((4,set()),(5,{(0,1),(2,3)})):
        catalogue = ORDERS["labelled_catalogue"](ORDERS["rational_catalogue"](n))
        counts = {}
        for orders,(slopes,_) in catalogue.items():
            kept = [tuple(w for w in row if edge(v,w) not in missing)
                    for v,row in enumerate(orders)]
            interior = tuple(ORDERS["split"](row[:2],row[2:]) for row in kept[4:])
            for signs in product((-1,1),repeat=4):
                slots = tuple(row[0 if s<0 else -1] for row,s in zip(kept,signs))
                profile = slots + interior
                enclosed,types = ray_types(tuple((s,s*slopes[i]) for i,s in enumerate(signs)))
                state = counts.setdefault(profile,(set(),set()))
                state[0].update(types)
                state[1].add(enclosed)
        if n == 4:
            without_corners = {p:s for p,s in counts.items()
                               if all(p[p[i]] != i for i in range(4))}
            assert len(without_corners) == 30
            assert all(enclosure == {True} for _,enclosure in without_corners.values())
            assert all(False in enclosure for p,(_,enclosure) in counts.items()
                       if p not in without_corners)
            expected = {
                (1,2,3,0): {
                    ("convex",0,1,3,2), ("convex",0,2,1,3),
                    *(("interior",i) for i in range(4)),
                },
                (1,2,0,0): {
                    ("convex",0,1,2,3), ("convex",0,1,3,2),
                    ("interior",2), ("interior",3),
                },
            }
            assert all(without_corners[p][0] == types for p,types in expected.items())
            output["K4"] = {str(p): sorted(types) for p,types in expected.items()}
        else:
            assert min(len(types) for types,_ in counts.values()) == 5
            output["wheel"] = {"type_counts": dict(Counter(len(types) for types,_ in counts.values()))}
    return output


def octahedral_triangle_switch():
    adjacency = {v: set(range(6)) - {v, v^1} for v in range(6)}
    valid = PARITY["six_rational_profiles"]()
    rows = [choices(v, adjacency) for v in range(6)]
    triangles = [t for t in combinations(range(6),3)
                 if all(b in adjacency[a] for a,b in combinations(t,2))]
    number_negative = 0
    tests = 0
    for profile in product(*rows):
        if profile in valid:
            continue
        number_negative += 1
        for triangle in triangles:
            if any(set(triangle)-{v} in map(set,profile[v]) for v in triangle):
                continue
            for v in triangle:
                options = [blocks for blocks in rows[v]
                           if blocks != profile[v] and set(triangle)-{v} not in map(set,blocks)]
                alternative, = options
                changed = tuple(alternative if w==v else row for w,row in enumerate(profile))
                assert changed in valid
                tests += 1
    assert len(triangles) == 8 and number_negative == 134
    return {"triangles":len(triangles), "negative_profiles_checked":number_negative,
            "required_positive_switches":tests}


if __name__ == "__main__":
    print(json.dumps({
        "nearquartic": nearquartic_tables(), "small_shores": four_through_six(),
        "small_matching": matching_small_shores(),
        "octahedral_triangle_switch": octahedral_triangle_switch(),
    }, sort_keys=True, indent=2))

"""Exact original-incidence witnesses for cubic-triangle deletion."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "remote-chords"))
prior = runpy.run_path(str(HERE.parent / "remote-chords" / "replay.py"))
from carriers import blocks_for_digit, neighbors
from chord_insertion import Anchors, position_in_windows, transversal
from verify import split_options, verify_intersections

LABELS, EDGES = prior["LABELS"], prior["EDGES"]
previous = prior["previous"]
line = previous["relay"].line
literal = previous["literal"]
DELETED = set("PQX")


def edge(name):
    return tuple(sorted(name))


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def diff(u, v):
    return tuple(a-b for a, b in zip(u, v, strict=True))


def orientation(u, v, p):
    return det(diff(v, u), diff(p, u))


def along(u, v, a):
    return tuple(x+a*(y-x) for x, y in zip(u, v, strict=True))


def encoded_case(old, edges, fixed, u, v, r, s, eta):
    """Build both new mutual singletons, and lift the actual split blocks."""
    x = line(u, v)
    verify_intersections({**old, "X": x})
    b, e = orientation(u, v, r), orientation(u, v, s)
    g_u, g_v = orientation(r, s, u), orientation(r, s, v)
    if b <= 0 or e <= 0 or b == e or min(eta*g_u, eta*g_v) >= 0:
        raise ValueError("the same-side oriented chord test must pass")
    chord = F(-g_u, g_v-g_u)
    for k in range(64):
        height = -F(10)-F(k, 64)
        a, d = position_in_windows(Anchors(F(0), F(1), -eta), chord, height/b, height/e)
        scale = 1+F(k, 1024)
        a, d = chord+scale*(a-chord), chord+scale*(d-chord)
        low, high = sorted((a, d))
        if not (low < 1 and 0 < high):
            continue
        new = {**old, "X": x, "P": line(along(u, v, a), r), "Q": line(along(u, v, d), s)}
        try:
            contacts = verify_intersections(new)
        except ValueError:
            continue
        break
    else:
        raise ValueError("fixture has no generic selected witness")

    adjacency = neighbors(edges, LABELS)
    splittable = [j for j in LABELS if len(adjacency[j]) >= 3]
    choices = split_options(new, contacts, adjacency, splittable)
    blocks = {j: (adjacency[j],) for j in LABELS if j not in splittable}
    blocks.update({j: blocks_for_digit(adjacency[j], row[0])
                   for j, row in zip(splittable, choices, strict=True)})
    blocks.update(fixed)
    for j, groups in blocks.items():
        if Counter(w for group in groups for w in group) != Counter(adjacency[j]):
            raise ValueError(f"bad original block partition on {j}")
    reduced_edges = {e for e in edges if not set(e) & DELETED}
    reduced_blocks = {j: tuple(g for row in groups if (g := set(row)-DELETED))
                      for j, groups in blocks.items() if j in old}
    reduced = literal(old, reduced_edges, reduced_blocks)
    full = literal(new, edges, blocks)
    expected_contacts = {"YP": r, "ZQ": s, "XP": along(u, v, a), "XQ": along(u, v, d)}
    for name, xy in expected_contacts.items():
        key = "".join(sorted(name))
        if tuple(map(F, full["points"][key])) != xy:
            raise ValueError(f"reconstructed contact {name} is incorrect")
    if any(reduced["points"][i+j] != full["points"][i+j] for i, j in reduced_edges):
        raise ValueError("a surviving marked contact moved")
    return {
        "eta": eta,
        "old_supports": {j: list(map(str, h)) for j, h in old.items()},
        "supports": {j: list(map(str, h)) for j, h in new.items()},
        "edges": sorted(map("".join, edges)),
        "blocks": {j: ["".join(sorted(g)) for g in row] for j, row in blocks.items()},
        "H_R_H_S": list(map(str, (b, e))),
        "g_U_g_V": list(map(str, (g_u, g_v))),
        "chord_parameter": str(chord),
        "anchor_parameters": list(map(str, (a, d))),
        "reduced": reduced,
        "full": full,
    }


def singleton_blocks(right):
    return {"P": ("Q", "XY"), "Q": ("P", "XZ"), "X": right}


def one_shared():
    old = {
        "Y": (0, 1, 0), "Z": (1, 0, 0), "W": (-1, 1, 1),
        "A": (-F(3, 4), 1, F(3, 2)), "C": (-F(4, 3), 1, F(2, 3)),
        "F": (-5, 1, -1), "D": (1, 2, -F(7, 2)), "B": (3, 1, -2), "E": (4, 1, -9),
    }
    edges = EDGES | {edge("AW")}
    marks = verify_intersections(old)
    if not (marks["Y"]["C"][0] < marks["Y"]["A"][0] < marks["Y"]["D"][0]
            and marks["Z"]["F"][1] < marks["Z"]["B"][1]
            and marks["W"]["A"][0] < marks["W"]["C"][0] < marks["W"]["F"][0]):
        raise ValueError("the old marks no longer force the three named rays")
    rays = ((marks["Y"]["A"], (1, 0)), (marks["Z"]["F"], (0, 1)), (marks["W"]["C"], (-1, -1)))
    if transversal(rays) is not None:
        raise ValueError("the previous three-ray control unexpectedly has a transversal")
    base = {"Y": ("AC", "DP"), "Z": ("FQ", "BX"), "W": ("AX", "CF")}
    corners = (0, 3), (-4, -5), (4, 0), (0, -2)
    cases = [encoded_case(old, edges, base | singleton_blocks(blocks), *corners, eta)
             for eta, blocks in ((1, ("PZ", "QW")), (-1, ("QZ", "PW")))]
    return {"degrees": {k: len(v) for k, v in neighbors(edges, LABELS).items()},
            "no_transversal_rays": [[tuple(map(str, start)), direction] for start, direction in rays],
            "drawings": cases}


def four_distinct():
    old = {
        "A": (0, 1, 0), "W": (1, 0, 0), "Y": (-1, 1, -1), "Z": (-2, 1, -F(1, 2)),
        "C": (-F(3, 10), 1, -F(12, 5)), "D": (F(1, 2), 1, -F(11, 2)),
        "F": (-F(1, 2), 1, 1), "B": (-3, 1, -F(7, 2)), "E": (4, 1, -9),
    }
    edges = (EDGES - {edge("XZ")}) | {edge("XA")}
    base = {"Y": ("AP", "CD"), "Z": ("BQ", "F"), "W": ("CX", "F"), "A": ("DX", "BY")}
    corners = (10, 0), (0, 10), (1, 2), (-2, -F(7, 2))
    return [encoded_case(old, edges, base | singleton_blocks(blocks), *corners, eta)
            for eta, blocks in ((1, ("AP", "QW")), (-1, ("AQ", "PW")))]


def both_shared():
    old = {
        "Y": (0, 1, 0), "Z": (1, 0, 0), "A": (-1, 1, -3), "C": (-2, 1, -4),
        "F": (3, 1, 3), "B": (F(3, 10), 1, 2), "E": (-3, 1, -7),
        "D": (-F(7, 4), 1, -1), "W": (F(1, 4), 1, -F(7, 2)),
    }
    edges = (EDGES - {edge("XW"), edge("YD")}) | {edge("XY")}
    rows = {"Y": ("AX", "CP"), "Z": ("FX", "BQ")}
    return [encoded_case(old, edges, rows | singleton_blocks(blocks), *(
                (-4, 0), (0, -5), (p, 0), (0, 2)), eta)
            for eta, p, blocks in ((1, -F(3, 2), ("PY", "QZ")), (-1, 1, ("QY", "PZ")))]


def read_back(*drawings):
    """Check serialized literal pairs using the independent dot-product test."""
    checked = 0
    for drawing in drawings:
        points = {v: tuple(map(F, xy)) for v, xy in drawing["points"].items()}
        segments = drawing["segments"]
        owners = Counter(v for row in segments.values() for v in row["vertices"])
        if set(owners) != set(points) or max(owners.values()) > 2:
            raise ValueError("bad point degrees in literal read-back")
        if len(set(points.values())) != len(points):
            raise ValueError("two labelled points coincide")
        hulls = set()
        for name, row in segments.items():
            a, b = (tuple(map(F, p)) for p in row["endpoints"])
            hulls.add(frozenset((a, b)))
            included = set()
            for v, point in points.items():
                pa, pb = diff(point, a), diff(point, b)
                if det(pa, pb) == 0 and sum(x*y for x, y in zip(pa, pb, strict=True)) <= 0:
                    included.add(v)
                checked += 1
            if included != set(row["vertices"]) or len(included) > 4:
                raise ValueError(f"literal input does not match segment {name}")
        if len(hulls) != len(segments):
            raise ValueError("repeated segments in literal read-back")
    return checked


def verify_three_connected(record):
    adjacency = neighbors(tuple(map(tuple, record["edges"])), LABELS)
    for size in range(3):
        for cut in combinations(LABELS, size):
            seen = set(cut)
            pending = [min(set(LABELS)-seen)]
            while pending:
                j = pending.pop()
                if j not in seen:
                    seen.add(j)
                    pending.extend(set(adjacency[j])-seen)
            if seen != set(LABELS):
                raise ValueError(f"carrier separates under {cut!r}")


def main():
    one, four, both = one_shared(), four_distinct(), both_shared()
    verify_three_connected(one["drawings"][0])
    verify_three_connected(four[0])
    records = one["drawings"]+four+both
    checks = sum(read_back(row["full"], row["reduced"]) for row in records)
    print(json.dumps({"one_shared": one, "four_distinct": four, "both_shared": both,
                      "exact_literal_pairs_read_back": checks}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

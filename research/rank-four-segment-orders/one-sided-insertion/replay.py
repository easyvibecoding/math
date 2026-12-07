"""Replay one-sided reinsertion on a three-connected mixed-degree carrier."""

from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import sys

from audit_comparison import relay
from literal_geometry import pack

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "eight-line-cuts"))
from carriers import blocks_for_digit, neighbors
from verify import split_options, verify_intersections

LABELS = "ABCDEFWPQXYZ"
EDGES = frozenset(tuple(sorted(pair)) for pair in (
    "YA", "AB", "BZ", "WC", "CD", "DE", "EF", "FW", "YC", "AD", "BE", "ZF",
    "XP", "XQ", "PQ", "XW", "PY", "QZ", "XZ", "YD",
))
CORE = {"X": (0, 1, 0), "Y": (1, 0, 0), "Z": (1, 1, -1),
        "A": (-3, 1, F(-1, 4)), "C": (-7, 1, F(-1, 2)), "D": (7, 1, F(-3, 4)),
        "B": (4, 1, F(-7, 4)), "F": (-4, 1, F(3, 2)), "W": (3, 1, -6), "E": (-2, 1, -4)}
BASE_BLOCKS = {"X": ("PZ", "QW"), "Y": ("AC", "DP"), "Z": ("BF", "QX")}
SINGLETONS = ("common", "remote", "mutual")


def components(removed):
    adjacent = neighbors(EDGES, LABELS)
    remain = set(LABELS) - set(removed)
    sizes = []
    while remain:
        todo = [min(remain)]
        seen = set(todo)
        while todo:
            add = set(adjacent[todo.pop()]) & (remain - seen)
            seen.update(add)
            todo.extend(add)
        sizes.append(len(seen))
        remain -= seen
    return tuple(sorted(sizes))


def check_carrier():
    for size in range(3):
        for cut in combinations(LABELS, size):
            if len(components(cut)) != 1:
                raise ValueError(f"not three-connected, deleting {cut}")
    count = 0
    for size in range(2, len(LABELS)//2+1):
        for part in combinations(LABELS, size):
            count += 1
            if sum((a in part) != (b in part) for a, b in EDGES) <= 3:
                raise ValueError(f"an earlier contact cut applies to {part}")
    marked = []
    for triple in combinations(sorted(LABELS), 3):
        internal = sum(edge in EDGES for edge in combinations(triple, 2))
        sizes = components(triple)
        if internal >= 2 and len(sizes) > 1:
            marked.append({"vertices": "".join(triple), "marked_edges": internal, "components": sizes})
    if marked != [{"vertices": "PXZ", "marked_edges": 2, "components": (1, 8)}]:
        raise ValueError("the marked-separator control changed")
    adjacent = neighbors(EDGES, LABELS)
    return {"degrees": {v: len(row) for v, row in adjacent.items()},
            "small_edge_cuts_checked": count, "marked_triple_separators": marked}


def literal(lines, edges, blocks):
    intersections = verify_intersections(lines)
    points = {a+b: intersections[a][b] for a, b in sorted(edges)}
    rows = {v: [tuple("".join(sorted((v, w))) for w in sorted(group)) for group in groups]
            for v, groups in blocks.items()}
    for support, groups in rows.items():
        if len(groups) == 2:
            relay.pin_pair(rows, lines, points, support)
    membership = relay.side.incidence(rows)
    segments = {name: (min(points[v] for v in members), max(points[v] for v in members))
                for name, members in membership.items()}
    return pack(membership, points, segments)


def case(p_choice, q_choice, fixed_blocks):
    a = F(3, 2) if q_choice == "remote" else F(-3, 4)
    d, b = F(3), F(2)
    polarity = 1 if p_choice == "mutual" else -1
    for k in range(5, 20):
        eta = F(polarity, 2**k)
        lines = {**CORE, "P": (b/a, 1, -b), "Q": (-eta, 1, eta*d)}
        try:
            crossings = verify_intersections(lines)
        except ValueError:
            continue
        t = eta*(a-d)/(b+eta*a)
        c = (1+eta*d)/(1+eta)
        if not (a < 2 and 1 < d and a < d and F(1, 2) < b and F(1, 2) < c):
            continue
        if crossings["P"]["Q"] != (a*(1-t), b*t) or crossings["Q"]["Z"] != (c, 1-c):
            raise ValueError("the actual intersections disagree with the insertion formula")
        p_singleton = dict(zip(SINGLETONS, "XYQ", strict=True))[p_choice]
        q_singleton = dict(zip(SINGLETONS, "XZP", strict=True))[q_choice]
        blocks = {**fixed_blocks, "P": (p_singleton, set("XYQ") - {p_singleton}),
                  "Q": (q_singleton, set("XZP") - {q_singleton})}
        result = literal(lines, EDGES, blocks)
        return {"singletons_P_Q": [p_choice, q_choice], "a_d_b_eta": list(map(str, (a, d, b, eta))),
                "t_P_and_QZ_x": list(map(str, (t, c))), "drawing": result}
    raise ValueError(f"failed to insert singleton choice {p_choice}, {q_choice}")


def main():
    adjacent = neighbors(EDGES, LABELS)
    # The other supports keep the same blocks in all nine reconstructions.
    base = {**CORE, "P": (F(4, 3), 1, -2), "Q": (F(1, 32), 1, F(-3, 32))}
    allowed = split_options(base, verify_intersections(base), adjacent, LABELS)
    fixed_blocks = {v: BASE_BLOCKS.get(v, blocks_for_digit(adjacent[v], choice[0]))
                    for v, choice in zip(LABELS, allowed, strict=True) if v not in "PQ"}
    remaining = {v: tuple(set(group)-set("PQ") for group in groups) for v, groups in fixed_blocks.items()}
    core_edges = {edge for edge in EDGES if not set(edge) & set("PQ")}
    reduced = literal(CORE, core_edges, remaining)
    remaining_edges = set(core_edges)
    peel = []
    for v in "XZBAYWCDEF":
        hit = {edge for edge in remaining_edges if v in edge}
        if len(hit) > 2:
            raise ValueError("a prescribed core peel exceeds degree two")
        peel.append([v, len(hit)])
        remaining_edges -= hit
    if remaining_edges:
        raise ValueError("the core peeling order did not finish")
    cross = verify_intersections(CORE)
    y_floor = max(cross["Y"][i][1] for i in ("A", "C"))
    z_floor = max(cross["Z"][i][0] for i in ("B", "F"))
    y_corner, z_corner = cross["Y"]["X"][1], cross["Z"]["X"][0]
    if not (y_corner < y_floor < cross["Y"]["D"][1] and z_floor < z_corner):
        raise ValueError("the literal retained marks do not give the claimed windows")
    witnesses = [case(p, q, fixed_blocks) for p, q in product(SINGLETONS, repeat=2)]
    example = witnesses[1]  # P common, Q remote
    if example["t_P_and_QZ_x"] != ["3/125", "29/31"]:
        raise ValueError("the named far-corner control changed")
    for witness in witnesses:
        points = witness["drawing"]["points"]
        for a, b in core_edges:
            if points[a+b] != reduced["points"][a+b]:
                raise ValueError("a surviving marked contact moved")
    record = {"carrier": check_carrier(), "marked_edges": sorted(map("".join, EDGES)),
              "retained_supports": {v: list(map(str, row)) for v, row in CORE.items()},
              "retained_blocks": {v: ["".join(sorted(g)) for g in row] for v, row in fixed_blocks.items()},
              "far_Y_window": {"lower": str(y_floor), "upper": None, "old_corner": str(y_corner)},
              "near_Z_window": {"lower": str(z_floor), "upper": None, "old_corner": str(z_corner)},
              "retained_peel": peel, "reduced": reduced, "reinsertions": witnesses}
    print(json.dumps(record, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

"""Exact one-contact deletion checks for high-cut rank-four carriers."""

from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import runpy
from string import ascii_lowercase

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ORDERS = runpy.run_path(str(ROOT / "shared-subdivision/double-blocked-replay.py"))
PRIVATE = runpy.run_path(str(ROOT / "laman-directions/two-closed-separation/two_private_replay.py"))
GEOMETRY = runpy.run_path(str(ROOT / "fixed-free-layouts/replay.py"))
edge = ORDERS["edge"]


def even_profile(n, missing):
    groups = ((0, 1), (2, n - 1))
    blue = {edge(i, (i + 1) % n) for i in range(n)}
    red = {edge(i, (i + 2) % n) for i in range(1, n - 1)}
    old_w = {edge(n, v) for group in groups for v in group}
    assert missing in red | old_w
    groups = tuple(tuple(v for v in group if edge(v, n) != missing) for group in groups)
    return groups, red - {missing}, blue


def marked_placement(n, groups, red, blue, first, second):
    ORDERS["check_orders"](groups, red, blue, first, second)
    names = ascii_lowercase[:n]
    named_groups = tuple(tuple(names[v] for v in group) for group in groups)
    red, blue = ({edge(names[u], names[v]) for u, v in color} for color in (red, blue))
    w_marks = {edge("W", v) for group in named_groups for v in group}
    contacts = red | blue | w_marks
    rows = {"W": named_groups}
    for v in names:
        before = tuple(w for w in names if edge(v, w) in red)
        after = tuple(w for w in names if edge(v, w) in blue)
        rows[v] = (before + (("W",) if edge("W", v) in w_marks else ()), after)
    assert all(1 <= len(group) <= 2 for row in rows.values() for group in row)
    lines = ORDERS["receiving_layout"](
        rows, contacts, named_groups, red, blue,
        tuple(names[v] for v in first), tuple(names[v] for v in second),
    )
    literal = GEOMETRY["literal"](rows, lines)
    return {
        "orders": (first, second),
        "lines": {v: tuple(map(str, eq)) for v, eq in sorted(lines.items())},
        "literal_pairs": literal["literal_pairs"],
    }


def even_base():
    result = {}
    for n in (6, 8):
        deletions = {edge(i, (i + 2) % n) for i in range(1, n - 1)}
        deletions |= {(i, n) for i in (0, 1, 2, n - 1)}
        for missing in sorted(deletions):
            groups, red, blue = even_profile(n, missing)
            first, second = ORDERS["small_orders"](n, groups, red, blue)
            record = marked_placement(n, groups, red, blue, first, second)
            result[f"{n}/{missing[0]}-{missing[1]}"] = record
    assert len(result) == 18
    return result


def even_lift(n, missing, table, rules):
    ring = tuple(range(n))
    protected = {n - 1, 0, 1, 2}
    if n not in missing:
        u = next(v for v in missing if (v + 2) % n in missing)
        protected.update((u, (u + 1) % n, (u + 2) % n))
    trace = []
    while len(ring) > 8:
        cyclic = ring + ring[:5]
        a, b, c, d, e, f = next(
            cyclic[i:i+6] for i in range(len(ring))
            if cyclic[i+2] not in protected and cyclic[i+3] not in protected
        )
        trace.append(ORDERS["Move"]("run", True, (a, b, c, d, e, f), (c, d)))
        ring = tuple(v for v in ring if v not in (c, d))
    label = {v: i for i, v in enumerate(ring)}
    label[n] = len(ring)
    u, v = edge(*(label[x] for x in missing))
    seed = table[f"{len(ring)}/{u}-{v}"]["orders"]
    first, second = (tuple(ring[i] for i in order) for order in seed)
    first, second = ORDERS["lift_orders"](first, second, trace, rules)
    return {"moves": len(trace), **marked_placement(n, *even_profile(n, missing), first, second)}


SEVEN = (
    (((0, 5),), ((1,81),(18,-64),(54,25),(82,-49),(-83,-41),(89,52),(-88,80))),
    (((0, 4),(2, 4)), ((61,36),(-41,76),(-15,84),(35,-84),(-1,-41),(2,-69),(-56,86))),
    (((1, 5),(2, 5)), ((-58,37),(-52,-39),(94,62),(-53,20),(23,94),(67,76),(-89,47))),
    (((1, 4),), ((-76,23),(-88,10),(-82,-83),(37,83),(67,-60),(-95,80),(-78,-9))),
    (((3, 4),(3, 5)), ((-13,-32),(55,11),(-10,15),(26,-84),(17,31),(39,49),(43,2))),
    (((0, 1),), ((-90,72),(41,-31),(50,91),(64,-84),(26,6),(-68,-37),(15,95))),
    (((1, 6),(2, 6)), ((-23,27),(5,29),(54,-40),(-89,21),(-87,54),(51,11),(-77,12))),
    (((3, 6),), ((92,53),(-82,11),(7,-50),(-23,-88),(-74,-31),(15,-95),(-94,-32))),
    (((0, 6),), ((-36,9),(-76,-71),(65,-59),(23,12),(-1,-15),(68,19),(-18,51))),
    (((2, 3),), ((-9,-70),(46,-20),(-32,83),(50,-25),(-11,52),(-49,-28),(22,-63))),
)


def seven_deletions():
    profile = PRIVATE["small_private_negative"]()["profile"]
    edges = {(u, v) for u, row in enumerate(profile) for block in row for v in block if u < v}
    assert set(e for batch, _ in SEVEN for e in batch) == edges and len(edges) == 14
    result = {}
    for batch, coefficients in SEVEN:
        lines = {u: (Q(m), Q(-1), Q(b)) for u, (m, b) in enumerate(coefficients)}
        assert GEOMETRY["generic"](lines)
        for a, b in batch:
            reduced = {
                u: tuple(tuple(v for v in block if edge(u, v) != (a, b)) for block in row)
                for u, row in enumerate(profile)
            }
            packet = GEOMETRY["literal"](reduced, lines)
            assert packet["points"] == len(edges) - 1 + 2 * len(profile)
            result[f"{a}-{b}"] = {"lines": coefficients, "literal_pairs": packet["literal_pairs"]}
    return result


if __name__ == "__main__":
    base = even_base()
    rules = ORDERS["local_certificates"]()
    data = {
        "even_rewiring_base": base,
        "even_rewiring_lifts": {
            f"{n}/{a}-{b}": even_lift(n, (a, b), base, rules)
            for n, a, b in ((18, 1, 18), (20, 9, 11), (24, 0, 22))
        },
        "seven_support_deletions": seven_deletions(),
    }
    print(json.dumps(data, sort_keys=True, indent=2))

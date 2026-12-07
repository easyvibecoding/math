"""Check exterior-ray relations in the complete four- and five-line catalogues."""

from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
G = runpy.run_path(str(HERE.parent / "fixed-free-layouts" / "replay.py"))
FIVE = runpy.run_path(str(HERE.parent / "five_lines.py"))
SINGLE = {
    "X": (("Y", "C"), ("T",)),
    "C": (("X", "Y"), ("T",)),
    "Y": (("C", "X"), ("T",)),
    "T": (("X", "C", "Y"),),
}
JOINED = {
    "X": (("Y", "P"), ("T", "Q")),
    "Y": (("X", "Q"), ("T", "P")),
    "T": (("X", "Y", "P", "Q"),),
    "P": (("X", "Y"), ("T",)),
    "Q": (("X", "Y"), ("T",)),
}


def ray(row, start, end, mark):
    a, b, c = (row.index(v) for v in (start, end, mark))
    if (b-a)*(c-b) > 0:
        return "+"
    if (b-a)*(c-a) < 0:
        return "-"
    raise AssertionError("expected an exterior mark")


def ray_state(rows):
    return "".join(ray(rows[side], start, end, "T") for side, start, end in (
        ("X", "Y", "C"), ("C", "X", "Y"), ("Y", "C", "X")))


def joined_state(rows):
    def same_direction(row, base, first, second):
        a, b, c = (row.index(v) for v in (base, first, second))
        return "+" if (b-a)*(c-a) > 0 else "-"

    for side, origin in (("X", "Y"), ("Y", "X")):
        for mark in "PQ":
            assert ray(rows[side], origin, mark, "T")
    return (same_direction(rows["X"], "Y", "T", "P")
            + same_direction(rows["Y"], "X", "T", "Q")
            + ray(rows["P"], "X", "Y", "T")
            + ray(rows["Q"], "X", "Y", "T"))


def catalogue_states(profile, signature, possible):
    labels = tuple(profile)
    n = len(labels)
    fixed = FIVE["rational_catalogue"](n)
    assert set(fixed) == FIVE["wiring_orders"](n)[0]
    all_rows = FIVE["labelled_catalogue"](fixed)
    seen = {}
    count = 0
    for indices, data in all_rows.items():
        rows = {v: tuple(labels[i] for i in indices[k] if labels[i] in sum(profile[v], ()))
                for k, v in enumerate(labels)}
        if any(len(blocks) == 2 and not FIVE["ordered_split"](rows[v], blocks)
               for v, blocks in profile.items()):
            continue
        count += 1
        state = signature(rows)
        if state not in seen:
            slopes, intercepts = data
            lines = {v: (Q(a), Q(-1), Q(b)) for v, a, b in
                     zip(labels, slopes, intercepts, strict=True)}
            assert G["generic"](lines) and G["orders_valid"](profile, lines)
            seen[state] = {"lines": lines, "rows": rows, **G["literal"](profile, lines)}
    assert seen.keys() == possible
    return {"catalogue_size": len(all_rows), "compatible_orders": count,
            "profile": profile, "states": seen,
            "literal_pairs": sum(v["literal_pairs"] for v in seen.values())}


def overlap_controls():
    def edges(vertices):
        return {tuple(pair) for pair in combinations(sorted(vertices), 2)}

    codes = {}
    for n in range(1,5):
        left = set(range(4))
        right = set(range(n)) | set(range(4,8-n))
        first = edges(left) | edges(right)
        assert len(left & right) == n
        vertices = left | right
        deg = {v: sum(v in e for e in first) for v in vertices}
        codes[n] = max(deg.values())
    assert codes == {1:6, 2:5, 3:4, 4:3}
    first = edges(range(4)) | edges((0,1,2,4))
    attempted = 0
    for third in combinations(range(9), 4):
        triple = set(third)
        if not triple & set(range(5)) or triple <= set(range(5)):
            continue
        attempted += 1
        extended = first | edges(third)
        assert max(sum(i in e for e in extended) for i in range(9)) > 4
    return {"max_degrees_by_overlap": codes, "third_copy_attempts": attempted}


def replay():
    single = {"".join(s) for s in product("+-", repeat=3)} - {"+++", "---"}
    joined = {"".join(s) for s in product("+-", repeat=4)
              if (s[0] == "+" or s[2] == "+")
              and (s[1] == "+" or s[3] == "-") and s[2:] != ("-", "+")}
    assert len(joined) == 8
    return {"single": catalogue_states(SINGLE, ray_state, single),
            "joined": catalogue_states(JOINED, joined_state, joined),
            "overlap_controls": overlap_controls()}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2, sort_keys=True, default=str))

"""Decide a two-cubic-support extension with four distinct retained neighbours."""

from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "nine-line-cuts"))
from chord_windows import Window, between, strict_point

cubic = runpy.run_path(str(HERE.parent / "cubic-triangles" / "replay.py"))
verify_intersections = cubic["verify_intersections"]
literal, line, det, diff = (cubic[name] for name in ("literal", "line", "det", "diff"))
neighbors, read_back = cubic["neighbors"], cubic["read_back"]
ZERO, ONE = (F(0), F(0), F(0)), (F(1), F(0), F(0))
CELLS = ((None, ZERO, "common"), (ZERO, ONE, "mutual"), (ONE, None, "remote"))


def reciprocal_parts(window):
    """The image of a window under 1/t, with t=0 omitted."""
    lo, hi = window.lower, window.upper
    if lo is None or lo < 0:
        yield Window(None if hi is None or hi >= 0 else 1/F(hi),
                     F(0) if lo is None else 1/F(lo))
    if hi is None or hi > 0:
        yield Window(F(0) if hi is None else 1/F(hi),
                     None if lo is None or lo <= 0 else 1/F(lo))


def subtract(r, s):
    return tuple(a-b for a, b in zip(r, s, strict=True))


def scale(s, factor):
    return tuple(factor*a for a in s)


def value(row, p):
    c, u, v = row
    return c+u*p[0]+v*p[1]


def scaled_window(interval, axis, positive):
    bounds = (interval.lower, interval.upper)
    if not positive:
        bounds = bounds[::-1]
    return tuple(None if a is None else scale(axis, a) for a in bounds)


def polygon_rows(chart, first, second, singleton):
    """Each branch is a list of strict affine inequalities for the mutual point."""
    x, y = chart
    for a, b, xpos, ypos in product(reciprocal_parts(first), reciprocal_parts(second),
                                     (True, False), (True, False)):
        ul, uh = scaled_window(a, x, xpos)
        vl, vh = scaled_window(b, y, ypos)
        for lo, hi, middle in CELLS:
            if singleton == middle:
                continue
            lower = tuple(v for v in (vl, lo, None if uh is None else subtract(ONE, uh)) if v is not None)
            upper = tuple(v for v in (vh, hi, None if ul is None else subtract(ONE, ul)) if v is not None)
            rows = (scale(x, 1 if xpos else -1), scale(y, 1 if ypos else -1))
            yield rows + tuple(subtract(h, l) for l, h in product(lower, upper)), lower, upper


def plus_scaled(p, t, u):
    return tuple(x+t*y for x, y in zip(p, u, strict=True))


def safe_point(seed, rows, old):
    """Move strictly inside the same polygon if the seed hits an old line."""
    if not any(value((c, a, b), seed) == 0 for a, b, c in old.values()):
        return seed
    direction = next((1, k) for k in range(len(old)+1)
                     if all(a+b*k for a, b, _ in old.values()))
    bounds = [value(row, seed)/(-row[1]-direction[1]*row[2]) for row in rows
              if row[1]+direction[1]*row[2] < 0]
    radius = min(bounds, default=F(1))
    for k in range(1, len(old)+2):
        p = plus_scaled(seed, radius*k/(len(old)+2), direction)
        if all(value((c, a, b), p) for a, b, c in old.values()):
            return p
    raise ValueError("could not avoid the old lines inside an open polygon")


def restore(store, name, p, branch, spec):
    chart, origin, first, second, w_first, w_second, singleton = spec
    _, low, high = branch
    lo = max((value(row, p) for row in low), default=None)
    hi = min((value(row, p) for row in high), default=None)
    x, y = (value(row, p) for row in chart)
    tried = []
    for _ in range(1+len(store)+len(store)*(len(store)-1)//2):
        t = between(lo, hi, avoid=tried)
        if t is None:
            raise ValueError("the selected polygon has no recovery interval")
        tried.append(t)
        a, b = x/(1-t), y/t
        if not (w_first.contains(a) and w_second.contains(b)):
            raise ValueError("inverse coordinates escaped their declared windows")
        left, right = plus_scaled(origin, a, first), plus_scaled(origin, b, second)
        added = line(left, right)
        if value((added[2], added[0], added[1]), p) != 0:
            raise ValueError("wrong mutual point")
        try:
            verify_intersections(store | {name: added})
        except ValueError:
            continue
        return added, t
    raise ValueError("could not select a generic added direction")


def solve(old, p_spec, q_spec):
    p_rows, q_rows = (tuple(polygon_rows(spec[0], *spec[-3:])) for spec in (p_spec, q_spec))
    total = len(p_rows)*len(q_rows)
    checked = 0
    for first, second in product(p_rows, q_rows):
        rows = first[0]+second[0]
        checked += 1
        point = strict_point(rows)
        if point is None:
            continue
        point = safe_point(point, rows, old)
        if not all(value(row, point) > 0 for row in rows):
            raise ValueError("mutual mark outside its polygon")
        p, pt = restore(old, "P", point, first, p_spec)
        q, qt = restore(old | {"P": p}, "Q", point, second, q_spec)
        return {"branches_checked": checked, "branch_pairs": total, "point": point, "lines": {"P": p, "Q": q}, "t": (pt, qt)}
    return {"branches_checked": checked, "branch_pairs": total, "point": None}


def specification(origin, u, v, a, b, singleton):
    # Inverse affine coordinates, with u on the first and v on the second support.
    origin = tuple(map(F, origin))
    vol = F(det(u, v))
    ux, uy = u
    vx, vy = v
    chart = ((-det(origin, v)/vol, vy/vol, -vx/vol),
             (-det(u, origin)/vol, -uy/vol, ux/vol))
    return chart, origin, u, v, a, b, singleton


ROOTS, RIM, ATTACH = "ABCD", "abcdefgh", "aebfcgdh"
LABELS = ROOTS+RIM+"PQ"
DIRECTIONS = ((1, F(1, 4)), (-1, F(1, 5)), (F(1, 6), 1), (F(1, 7), -1))


def edge(i, j):
    return tuple(sorted((i, j)))


def structure():
    edges = {edge(i, RIM[(k+1) % 8]) for k, i in enumerate(RIM)}
    edges.update(edge(ROOTS[k//2], i) for k, i in enumerate(ATTACH))
    edges.update((edge("a", "d"), edge("P", "Q")))
    edges.update(edge(i, "P" if i in "AB" else "Q") for i in ROOTS)
    adjacency = neighbors(edges, LABELS)
    blocks = {tag: (adjacency[tag],) for tag in RIM}
    for i, label in enumerate(ROOTS):
        blocks[label] = ATTACH[2*i], ATTACH[2*i+1]+("P" if i < 2 else "Q")
    blocks["P"], blocks["Q"] = ("Q", "AB"), ("P", "CD")
    for size in range(3):
        for cut in combinations(LABELS, size):
            seen = set(cut)
            todo = [min(set(LABELS)-seen)]
            while todo:
                i = todo.pop()
                if i not in seen:
                    seen.add(i)
                    todo.extend(set(adjacency[i])-seen)
            if seen != set(LABELS):
                raise ValueError(f"the carrier separates under {cut}")
    for a, b, c in combinations(LABELS, 3):
        if {edge(a, b), edge(a, c), edge(b, c)} <= edges:
            raise ValueError("the witness carrier should be triangle-free")
    return edges, blocks, {i: len(row) for i, row in adjacency.items()}


def fixed_case(starts, edges, blocks, expect):
    old = {tag: line(start, plus_scaled(start, 1, u))
           for tag, start, u in zip(ROOTS, starts, DIRECTIONS, strict=True)}
    verify_intersections(old)
    for k, tag in enumerate(ATTACH):
        start, u = starts[k//2], DIRECTIONS[k//2]
        contact = plus_scaled(start, 2*(k % 2), u)
        for slope in range(2, 100):
            fresh = line(contact, plus_scaled(contact, 1, (1, F(slope, 13))))
            try:
                verify_intersections(old | {tag: fresh})
            except ValueError:
                continue
            old[tag] = fresh
            break
        else:
            raise ValueError("could not place an old rim line generically")
    crossings = verify_intersections(old)
    for k, tag in enumerate(ROOTS):
        if crossings[tag][ATTACH[2*k]] != starts[k]:
            raise ValueError("the blocked end no longer has its old marked point")
        if crossings[tag][ATTACH[2*k+1]] != plus_scaled(starts[k], 2, DIRECTIONS[k]):
            raise ValueError("the old point in the returning block moved")
    reduced_edges = {e for e in edges if not set(e) & set("PQ")}
    reduced_blocks = {i: tuple(set(g)-set("PQ") for g in blocks[i]) for i in old}
    reduced = literal(old, reduced_edges, reduced_blocks)
    p_origin, q_origin = crossings["A"]["B"], crossings["C"]["D"]

    def anchor_window(index, origin):
        a = next((p-o)/v for p, o, v in zip(starts[index], origin, DIRECTIONS[index], strict=True) if v)
        return Window(lower=a)

    p_spec = specification(p_origin, *DIRECTIONS[:2], anchor_window(0, p_origin),
                           anchor_window(1, p_origin), "mutual")
    q_spec = specification(q_origin, *DIRECTIONS[2:], anchor_window(2, q_origin),
                           anchor_window(3, q_origin), "mutual")
    report = solve(old, p_spec, q_spec)
    if (report["point"] is not None) != expect:
        raise ValueError("the exact polygon decision disagrees with the named fixture")
    record = {
        "supports": {i: list(map(str, data)) for i, data in old.items()},
        "starts": [list(map(str, p)) for p in starts],
        "branches_checked": report["branches_checked"],
        "branch_pairs": report["branch_pairs"],
        "reduced": reduced,
    }
    if expect:
        lines = old | report["lines"]
        full = literal(lines, edges, blocks)
        if any(full["points"][i+j] != reduced["points"][i+j] for i, j in reduced_edges):
            raise ValueError("a surviving old mark was moved")
        record |= {"full": full, "mutual_mark": list(map(str, report["point"])),
                   "parameters": list(map(str, report["t"])),
                   "new_supports": {i: list(map(str, row)) for i, row in report["lines"].items()}}
    return record



def normalized_controls():
    """Independently chosen strict, equality and wrong-singleton cases."""
    chart = ((0, 1, 0), (0, 0, 1))
    around_two = Window(F(19, 10), F(21, 10))

    def present(p, windows, singleton):
        return any(all(value(row, p) > 0 for row in rows)
                   for rows, _, _ in polygon_rows(chart, *windows, singleton))

    cases = 0
    for t, middle in ((-1, "common"), (F(1, 2), "mutual"), (2, "remote")):
        for singleton in (None, "common", "mutual", "remote"):
            p = (2*(1-t), 2*t)
            if present(p, (around_two, around_two), singleton) != (singleton != middle):
                raise ValueError("wrong singleton constraint in a normalized chart")
            cases += 1
    for p, expect in (((F(19, 20), F(19, 20)), False),
                      ((F(21, 20), F(21, 20)), False), ((1, 1), True),
                      ((F(1, 2), F(1, 2)), False), ((2, 0), False)):
        if present(p, (around_two, around_two), None) != expect:
            raise ValueError("a strict interval endpoint changed")
        cases += 1
    mixed_signs = Window(-F(1, 10), F(21, 10)), Window(-F(21, 10), F(1, 10))
    if not present((1, -1), mixed_signs, "common"):
        raise ValueError("missed mixed-sign sections of an interval across zero")
    return cases+1


def main():
    edges, blocks, degrees = structure()
    blocked = ((1, 0), (-1, 0), (0, 1), (0, -1))
    restored = tuple(plus_scaled(p, -1, u) for p, u in zip(
        ((-1, 0), (-3, 0), (0, 3), (0, 1)), DIRECTIONS, strict=True))
    positive = fixed_case(restored, edges, blocks, True)
    negative = fixed_case(blocked, edges, blocks, False)
    checked = read_back(positive["full"], positive["reduced"], negative["reduced"])
    result = {"degrees": degrees, "edges": sorted(map("".join, edges)),
              "original_blocks": {i: ["".join(sorted(g)) for g in row] for i, row in blocks.items()},
              "positive": positive, "fixed_negative": negative, "point_segment_pairs": checked,
              "normalized_controls": normalized_controls(),
              "ray_directions": [list(map(str, u)) for u in DIRECTIONS]}
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

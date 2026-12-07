"""Rebuild a common-separator return while keeping the six real ports fixed."""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise, permutations
from pathlib import Path
from random import Random
import json
import runpy

HERE = Path(__file__).resolve().parent
orders = runpy.run_path(str(HERE / "nonclosable-reduction-replay.py"))
closed = orders["closed"]
edge = orders["edge"]
templates = runpy.run_path(str(HERE / "four-support-templates.py"))
common = templates["anchor_lifts"]
side = common["side"]
require = common["require"]
BASE = ("WXZ", "XYZW", "Y")


def open_paths():
    paths = list(map(list, BASE))
    rng = Random(0)
    for v in "efghijklmnopqrstuvwxyzEFGHIJKLMNOPQRSTUV"[:36]:
        choices = [(k, p, q) for k in (0, 2) for p, e in enumerate(pairwise(paths[k]), 1)
                   for q, f in enumerate(pairwise(paths[1]), 1) if set(e).isdisjoint(f)]
        k, p, q = rng.choice(choices)
        paths[k].insert(p, v)
        paths[1].insert(q, v)
    return tuple("".join(path) for path in paths)


def cyclic_edges(cycle):
    return {edge(a, b) for a, b in pairwise((*cycle, cycle[0]))}


def validate_auxiliary_end_roles():
    # Restricted-growth words enumerate equality patterns of the six ends.
    words = [(0,)]
    for _ in range(5):
        words = [(*word, k) for word in words for k in range(max(word) + 2)]
    cases = 0
    for p0, p1, r0, r1, q0, q1 in words:
        if {p0, p1} & {r0, r1} or q0 == q1:
            continue
        red = {edge(p1, 6), edge(6, 7), edge(7, r0),
               edge(r1, 8), edge(8, 9), edge(9, p0)}
        allowed = []
        for bridge in permutations((6, 7, 8, 9)):
            edges = {edge(a, b) for a, b in pairwise((q1, *bridge, q0))}
            if not edges & red:
                allowed.append(bridge)
        require(allowed, "a pattern of coincident ends has no legal blue completion")
        cases += 1
    return cases


def shrink(paths):
    p, q, r = paths
    u, v, a, b = "0123"
    auxiliary = {u, v, a, b}
    red = (*p, u, v, *r, a, b)
    red_edges = cyclic_edges(red)
    left = next(x for x in (u, v) if edge(q[-1], x) not in red_edges)
    right = next(x for x in (a, b) if edge(q[0], x) not in red_edges)
    other_a = next(x for x in (a, b) if x != right)
    other_b = next(x for x in (u, v) if x != left)
    blue = (*q, left, other_a, other_b, right)
    protected = auxiliary | {v for path in paths for v in (path[0], path[-1])}
    moves = []
    while True:
        require(not cyclic_edges(red) & cyclic_edges(blue), "cycles share a marked pair")
        move = closed["next_move"](red, blue, protected)
        if move is None:
            break
        require(not auxiliary.intersection(move.labels), "a dummy support anchored a move")
        red, blue = (tuple(v for v in path if v not in move.removed) for path in (red, blue))
        moves.append(move)
    remaining = set(red) - auxiliary
    require(len(remaining) <= 13 * len(protected) - len(auxiliary),
            "the terminal size exceeds the protected bound")
    return tuple("".join(v for v in path if v in remaining) for path in paths), moves


def fill_order(order, fixed):
    values = dict(fixed)
    pending = []
    left = None
    for v in (*order, None):
        if v is not None and v not in fixed:
            pending.append(v)
            continue
        if v is not None:
            right = fixed[v]
            if left is None:
                left = right - len(pending) - 1
        else:
            right = left + len(pending) + 1
        for j, new in enumerate(pending, 1):
            values[new] = left + (right - left)*F(j, len(pending) + 1)
        left = right
        pending.clear()
    require(all(values[a] < values[b] for a, b in pairwise(order)), "an order was not embedded")
    return values


def separated(paths, lines, cut):
    walks = tuple("A" + p + end for p, end in zip(paths, "BCD"))
    return all((side.crossing(lines, a, b)[0] > cut) if i == 1 else
               (side.crossing(lines, a, b)[0] < cut)
               for i, path in enumerate(walks) for a, b in pairwise(path))


def exact_return(paths, reduced, certificate, trace):
    short = templates["literal_control"](certificate, F(-1), 3351)
    kept = {v: tuple(map(F, eq)) for v, eq in short["lines"].items()}
    cut = F(11, 21)
    require(separated(reduced, kept, cut), "shortened drawing is not separated")
    reduced_supports = "".join(reduced)
    fixed_slopes = {v: -kept[v][0] / kept[v][1] for v in reduced_supports}
    fixed_heights = {v: fixed_slopes[v]*cut - kept[v][2] / kept[v][1]
                     for v in reduced_supports}
    slope_order = tuple(sorted(fixed_slopes, key=fixed_slopes.__getitem__))
    height_order = tuple(sorted(fixed_heights, key=fixed_heights.__getitem__))
    slope_order, height_order = closed["lift_orders"](
        slope_order, height_order, trace, orders["tables"])
    slopes = fill_order(slope_order, fixed_slopes)
    heights = fill_order(height_order, fixed_heights)
    rows = common["path_rows"](tuple("A"+p+end for p,end in zip(paths,"BCD")), ("BC","CD"))
    for v in "ABCD":
        rows[v] = [tuple(w for block in rows[v] for w in block)]
    marked_edges = {edge(v, w) for v, blocks in rows.items() for b in blocks for w in b}
    frozen = {edge(v, w) for v, w in marked_edges if v in kept and w in kept}
    boundary = {e for e in frozen if sum(v in "ABCD" for v in e) == 1}
    require(len(boundary) == 6, "the shortening lost a real boundary contact")
    delta = min(values[b] - values[a]
                for order, values in ((slope_order, slopes), (height_order, heights))
                for a, b in pairwise(order)) / 1000
    rng = Random(4028)
    for _ in range(48):
        new = {}
        for v in sorted(set(slopes) - kept.keys()):
            m = slopes[v] + delta*rng.randint(-9,9)
            h = heights[v] + delta*rng.randint(-9,9)
            new[v] = (m,F(-1),h-m*cut)
        lines = kept | new
        try:
            common["intersections"](lines)
            marks = common["point_contacts"](lines, marked_edges)
            checked = common["complete_literal"](rows, lines, marks)
        except ValueError:
            continue
        require(separated(paths, lines, cut), "an expanded mark crossed the separator")
        fixed_marks = common["point_contacts"](kept, frozen)
        require(all(marks[e] == point for e, point in fixed_marks.items()),
                "a real retained contact moved")
        return {"separator": str(cut), "fixed_boundary": {
            "".join(e): list(map(str, marks["".join(e)])) for e in sorted(boundary)},
            "shared_real_contacts_fixed": len(fixed_marks),
            "literal_pairs_checked": checked["point_count"] * checked["segment_count"],
            "full_lines": {v: list(map(str, eq)) for v,eq in lines.items()}}
    raise ValueError("no exact generic extension in the allowed order intervals")


def frozen_forward_failure(n):
    p = "EFGHIJKLMNOPQRSTUV"[:n]
    r = "efghijklmnopqrstuv"[:n]
    q = "".join(a+b for a, b in zip(r[1::2] + r[::2], p[::2] + p[1::2], strict=True))
    paths = (p, q, r)
    walks = tuple("A" + part + end for part, end in zip(paths, "BCD"))
    rows = common["path_rows"](walks, ("BC", "CD"))
    for v in "ABCD":
        rows[v] = [tuple(z for block in rows[v] for z in block)]
    marked = {edge(v, w) for v, blocks in rows.items() for z in blocks for w in z}
    rng = Random(9541 + n)
    base = {"A": (F(0), F(-1), F(5))}
    bands = ((p[::2], 1, 20), (p[1::2], 11, 30),
             (r[1::2], 21, 0), (r[::2], 31, 10))
    for labels, m, b in bands:
        for j, v in enumerate(labels):
            base[v] = (F(m) + F(j, n+1), F(-1), F(b) - F(j, n+1))
    for attempt in range(48):
        lines = {"A": base["A"]}
        wiggle = F(1, 128*(n+1))
        for v in sorted(set(base) - {"A"}):
            m, y, b = base[v]
            lines[v] = (m + wiggle*rng.randint(-11,11), y, b + wiggle*rng.randint(-11,11))
        actual_first = [side.crossing(lines, "A", path[0])[0] for path in paths]
        slots = [x + F(j+attempt+1, 8192) for j, x in enumerate(actual_first)]
        for rec, a, pole in zip("BCD", slots, rng.sample(range(1, 28), 3)):
            near_vertical = F(pole, 8192)
            lines[rec] = (F(1), -near_vertical, -a + 5*near_vertical)
        try:
            common["intersections"](lines)
            marked_points = common["point_contacts"](lines, marked)
            checked = common["complete_literal"](rows, lines, marked_points)
        except ValueError:
            continue
        require(separated(paths, lines, F(0)), "the long forward obstruction is not separated")
        failures = {}
        for path in (p, r):
            for i, v in enumerate(path[1:-1], 1):
                j = q.index(v)
                if not 0 < j < len(q)-1:
                    continue
                red_pair = edge(path[i-1], path[i+1])
                blue_pair = edge(q[j-1], q[j+1])
                require(red_pair not in marked and blue_pair not in marked,
                        "the combinatorial shortcut is already occupied")
                bad_crossing = side.crossing(lines, *red_pair)[0]
                require(bad_crossing > 0, "a forward red shortcut did not cross the blue side")
                failures[v] = {"red_pair": "".join(red_pair),
                               "red_shortcut_abscissa": str(bad_crossing)}
        require(failures, "no eligible shortcut to check")
        return {"paths": paths, "virtual_slots": list(map(str, slots)),
                "failed_legal_shortcuts": failures,
                "literal_pairs_checked": checked["point_count"] * checked["segment_count"],
                "lines": {v: list(map(str, a)) for v,a in lines.items()}}
    raise ValueError("failed to find a generic forward obstruction control")


def main():
    catalogue = json.loads((HERE / "four-support-templates.json").read_text())
    certificate = next(entry for entry in catalogue if tuple(entry["paths"]) == BASE)
    paths = open_paths()
    reduced, trace = shrink(paths)
    require(reduced == BASE, "the long control did not recover the selected exact base")
    lifted = exact_return(paths, reduced, certificate, trace)
    middle = templates["literal_control"](certificate, F(2), 351)
    anchors = {v: F(middle["marks"]["A"+v][0]) for v in "WXY"}
    require(anchors["W"] < anchors["X"] < anchors["Y"],
            "the blue port should lie between the two red ports")
    result = {"paths": paths, "shortened_paths": reduced,
              "moves": dict(Counter(move.kind for move in trace)), "return": lifted,
              "checked_end_patterns": validate_auxiliary_end_roles(),
              "fixed_layout_forward_obstructions": [frozen_forward_failure(n) for n in (5, 9)],
              "no_separator_control": {"ordered_A_marks": list(map(str, anchors.values())),
                                       "literal_pairs_checked": middle["literal_pairs_checked"]}}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

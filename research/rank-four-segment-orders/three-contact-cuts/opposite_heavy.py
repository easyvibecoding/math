"""Exact positive certificates for the smallest opposite-heavy separator."""

import json
import random
from collections import defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path
from runpy import run_path

from glue import affine_transport, at, contact, generic, generic_join

CORNERS = ((0, 0), (1, 0), (0, 1))
SUPPORTS = "XYZPQRS"
EDGES = ["XY", "YZ", "XP", "XQ", "YP", "ZQ", "PQ",
         "ZR", "ZS", "YR", "XS", "RS"]
NEIGHBOURS = {i: tuple(sorted(next(j for j in e if i != j) for e in EDGES if i in e))
              for i in SUPPORTS}


def normalize_wing(source, right=False):
    names = "ZYXRS" if right else "XYZPQ"
    slopes, offsets = source
    local = {i: ((0, b), (1, m)) for i, m, b in zip(names, slopes, offsets)}
    old_corners = [at(local[a], contact(local[a], local[b])[0]) for a, b in ("XY", "XZ", "YZ")]
    move = affine_transport(old_corners, CORNERS)
    return {i: move(row) for i, row in local.items()}


def coordinates_and_choices(layout, right):
    neighbors = {"X": "S", "Y": "R", "Z": "RS"} if right else {"X": "PQ", "Y": "P", "Z": "Q"}
    positions = tuple(at(layout[i], contact(layout[i], layout[j])[0])[int(i == "Y")]
                      for i in "XYZ" for j in neighbors[i])
    allowed = []
    for i in ("RS" if right else "PQ"):
        middle = crossing_order(layout, i)[1]
        allowed.append(tuple(j for j, v in enumerate(NEIGHBOURS[i]) if v != middle))
    return positions, tuple(allowed)


def slot(order):
    """A degree-four split by the partner of the first alphabetic contact."""
    a, b, c, d = order
    if 0 in (a, b):
        return a+b-1
    return c+d-1


def boundary_digit(positions):
    if len(set(positions)) != 4:
        return None
    return slot(sorted(range(4), key=positions.__getitem__))


def crossing_order(layout, i):
    by_position = [(contact(layout[i], layout[j])[0], j) for j in NEIGHBOURS[i]]
    if len({t for t, _ in by_position}) != len(by_position):
        raise ValueError("coincident marked intersections")
    return tuple(j for _, j in sorted(by_position))


def all_orders(layout):
    return tuple(crossing_order(layout, i) for i in SUPPORTS)


def replay_geometry(per_pair):
    perturbed = 0
    example = None
    for (source_a, source_b), codes in per_pair.items():
        first, second = normalize_wing(source_a), normalize_wing(source_b, right=True)
        second = {i: second[i] for i in "RS"}
        old_orders = all_orders({**first, **second})

        def retains_orders(moved):
            try:
                return all_orders({**first, **moved}) == old_orders
            except (ZeroDivisionError, ValueError):
                return False

        merged = {**first, **second}
        if not generic(merged.values()):
            perturbed += 1
            merged = generic_join(first, second, retains_orders)
        assert generic(merged.values())
        full_order = all_orders(merged)
        for code in codes:
            for i, digit, order in zip(SUPPORTS, code, full_order):
                adjacent = NEIGHBOURS[i]
                if len(adjacent) == 4:
                    possible = slot(tuple(adjacent.index(mark) for mark in order))
                    assert digit == possible
                else:
                    assert adjacent[digit] != order[1]
        if (0,) * 7 in codes:
            example = {i: [list(map(str, vector)) for vector in merged[i]] for i in SUPPORTS}
    assert example is not None
    return perturbed, example


def all_prescriptions():
    catalogue = run_path(str(Path(__file__).resolve().parents[1] / "five_lines.py"))
    items = catalogue["labelled_catalogue"](catalogue["rational_catalogue"](5))
    left, right = {}, {}
    for source in items.values():
        for lookup, right_side in ((left, False), (right, True)):
            wing = normalize_wing(source, right_side)
            lookup.setdefault(coordinates_and_choices(wing, right_side), source)
    counts = (len(left), len(right))
    levels = sorted({z for ports, _ in [*left, *right] for z in ports} | {0, 1})
    ranks = {z: i for i, z in enumerate(levels)}
    zero, one = ranks[0], ranks[1]
    converted = [[(tuple(map(ranks.__getitem__, ports)), suffix, src)
                  for (ports, suffix), src in side.items()] for side in (left, right)]
    rng = random.Random(20261206)
    for side in converted:
        rng.shuffle(side)

    feasible = {}
    for (xp, xq, yp, zq), (lp, lq), source_a in converted[0]:
        for (xs, yr, zr, zs), (lr, ls), source_b in converted[1]:
            # These tuples follow alphabetic neighbor order on X, Y, Z.
            digits = (boundary_digit((xp, xq, xs, zero)), boundary_digit((yp, yr, zero, one)),
                      boundary_digit((zq, zr, zs, zero)))
            if None in digits:
                continue
            for suffix in product(lp, lq, lr, ls):
                feasible.setdefault(digits+suffix, (source_a, source_b))
            if len(feasible) == 3**7:
                break
        if len(feasible) == 3**7:
            break

    assert feasible.keys() == set(product(range(3), repeat=7)), "missing prescriptions"
    per_pair = defaultdict(list)
    for key, code in feasible.items():
        per_pair[code].append(key)
    perturbed, example = replay_geometry(per_pair)
    digest = sha256(json.dumps(sorted(feasible.items()), separators=(",", ":")).encode()).hexdigest()
    return {"prescriptions": len(feasible), "finite_wing_tables": counts,
            "distinct_full_layouts_replayed": len(per_pair), "needed_exact_perturbation": perturbed,
            "source_pair_index_sha256": digest, "layout_for_0000000": example}


if __name__ == "__main__":
    print(json.dumps(all_prescriptions(), indent=2))

"""Assemble rational five- and six-line samples along a fixed triangle."""

import json
import random
import sys
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

from carriers import (BOUNDARY, EDGES, FRAME, LEFT_PRIVATE, RIGHT_PRIVATE,
                      canonical_table, neighbors)

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "three-contact-cuts"))
from glue import affine_transport, at, contact, generic, generic_join

CORNERS = ((0, 0), (1, 0), (0, 1))


def normalized(source, names):
    layout = {label: ((0, b), (1, m)) for label, (m, b) in zip(names, source)}
    vertices = [at(layout[a], contact(layout[a], layout[b])[0])
                for a, b in ("XY", "XZ", "YZ")]
    move = affine_transport(vertices, CORNERS)
    return {i: move(line) for i, line in layout.items()}


def marked_order(layout, i, adjacent):
    positions = [(contact(layout[i], layout[j])[0], j) for j in adjacent]
    if len(set(t for t, _ in positions)) != len(positions):
        raise ValueError("coincident marks")
    return tuple(j for _, j in sorted(positions))


def digits_from_order(order):
    if len(order) == 3:
        return tuple(d for d in range(3) if d != order[1])
    low = order[:2] if 0 in order[:2] else order[2:]
    return (sum(low)-1,)


def old_samples():
    catalogue = run_path(str(HERE.parent / "five_lines.py"))
    five = catalogue["labelled_catalogue"](catalogue["rational_catalogue"](5))
    left = [tuple(zip(m, b)) for m, b in five.values()]
    return left, six_samples()


def six_samples():
    inputs = HERE.parents[1] / "value-ranked-extensions-2026-12-03" / "segments" / "six-line-witnesses.json"
    six = json.loads(inputs.read_text())
    return sorted({tuple(map(tuple, s)) for family in six.values() for s in family.values()})


def side_table(sources, private, adjacent, boundary_neighbors):
    result = {}
    for source in sources:
        layout = normalized(source, BOUNDARY + private)
        ports = tuple(tuple(at(layout[i], contact(layout[i], layout[j])[0])[int(i == "Y")]
                            for j in boundary_neighbors[i]) for i in BOUNDARY)
        local = tuple(digits_from_order(tuple(adjacent[i].index(mark) for mark in
                                             marked_order(layout, i, adjacent[i])))
                      for i in private)
        result.setdefault((ports, local), source)
    return result


def homogeneous(line):
    (x, y), (dx, dy) = line
    parts = (-dy, dx, x*dy-y*dx)
    den = lcm(*(F(p).denominator for p in parts))
    whole = [int(den*p) for p in parts]
    factor = gcd(*whole)
    sign = 1 if next(x for x in whole if x) > 0 else -1
    return tuple(sign*x//factor for x in whole)


def assemble(adjacent, pair, left_private=LEFT_PRIVATE, right_private=RIGHT_PRIVATE):
    a, b = pair
    labels = BOUNDARY + left_private + right_private
    first = normalized(a, BOUNDARY + left_private)
    second = {i: line for i, line in normalized(b, BOUNDARY + right_private).items()
              if i in right_private}

    def orders(layout):
        return tuple(marked_order(layout, i, adjacent[i]) for i in labels)

    frozen = orders({**first, **second})
    if generic([*first.values(), *second.values()]):
        result = {**first, **second}
        moved = False
    else:
        def feasible(trial):
            try:
                return orders({**first, **trial}) == frozen
            except (ValueError, ZeroDivisionError):
                return False
        result = generic_join(first, second, feasible)
        moved = True
    assert {i: homogeneous(result[i]) for i in FRAME} == FRAME
    return tuple(homogeneous(result[i]) for i in left_private + right_private), moved


def selected_arrangements(case, samples):
    adjacent = neighbors(EDGES[case])
    canonical = canonical_table(EDGES[case])
    remaining = set(canonical.values())
    chart = {"X": {"Y": 0}, "Y": {"X": 0, "Z": 1}, "Z": {"Y": 0}}
    sides = [{i: tuple(sorted(v for v in adjacent[i] if v in private)) for i in BOUNDARY}
             for private in (LEFT_PRIVATE, RIGHT_PRIVATE)]
    caches = [side_table(data, private, adjacent, ns)
              for data, private, ns in zip(samples, (LEFT_PRIVATE, RIGHT_PRIVATE), sides)]
    levels = sorted({x for cache in caches for (ports, _a) in cache for row in ports for x in row}
                    | {0, 1})
    ranks = {x: j for j, x in enumerate(levels)}
    rng = random.Random(2026120608)
    compiled = []
    for wing, (side, cache) in enumerate(zip(sides, caches)):
        table = []
        for (ports, choices), sample in cache.items():
            values = tuple(dict(zip(side[i], map(ranks.__getitem__, row)))
                           for i, row in zip(BOUNDARY, ports))
            if wing == 0:
                for i, v in enumerate(BOUNDARY):
                    values[i].update({j: ranks[p] for j, p in chart[v].items()})
            ready = tuple(tuple(value.get(j) for j in adjacent[i])
                          for i, value in zip(BOUNDARY, values))
            table.append((ready, choices, sample))
        rng.shuffle(table)
        compiled.append(table)

    witnesses = {}
    for x, lx, a in compiled[0]:
        for y, ly, b in compiled[1]:
            boundary = []
            for row_left, row_right in zip(x, y):
                values = tuple(u if u is not None else v for u, v in zip(row_left, row_right))
                if len(set(values)) != 4:
                    break
                boundary.extend(digits_from_order(sorted(range(4), key=values.__getitem__)))
            if len(boundary) != 3:
                continue
            added = {canonical[tuple(boundary) + tail] for tail in product(*(lx+ly))}
            if remaining & added:
                witnesses[(a, b)] = None
                remaining -= added
            if not remaining:
                break
        if not remaining:
            break
    if remaining:
        raise RuntimeError(f"{case}: {len(remaining)} uncovered positive orbit certificates")

    banks, perturbed = [], 0
    for pair in witnesses:
        certificate, moved = assemble(adjacent, pair)
        banks.append(certificate)
        perturbed += moved
    return {"sample_table_sizes": [len(cache) for cache in caches], "perturbed": perturbed,
            "layouts": sorted(set(banks))}


if __name__ == "__main__":
    samples = old_samples()
    result = {case: selected_arrangements(case, samples) for case in EDGES}
    print(json.dumps(result, separators=(",", ":")))

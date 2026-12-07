"""Grow carriers whose exact reinsertion works beyond the blocked corner."""

import json
from fractions import Fraction as F
from itertools import combinations
from string import ascii_letters

from controls import (CERTIFICATES, OLD_EDGES, OLD_LABELS, affine_line, classify,
                      fixed_core_problem, full_lines, reinsert)
from build_certificates import homogeneous
from carriers import blocks_for_digit, neighbors
from glue import add, at, contact, generic, scale
from verify import line_coordinate, require, split_options, verify_intersections


def replace_by_triangle(lines, edges, codes, old, fresh):
    prior = neighbors(edges, lines)
    old_neighbours = prior[old]
    require(len(old_neighbours) == 3, "triangle replacement requires degree three")
    attached = dict(zip(old_neighbours, fresh))
    new_edges = {tuple(sorted(e)) for e in edges if old not in e}
    new_edges.update(tuple(sorted((j, attached[j]))) for j in old_neighbours)
    new_edges.update(tuple(sorted(e)) for e in combinations(fresh, 2))
    labels = tuple(sorted((lines.keys() - {old}) | set(fresh)))
    adjacency = neighbors(new_edges, labels)
    original = {i: affine_line(row) for i, row in lines.items()}
    old_layout = verify_intersections(lines)
    stem = original.pop(old)
    poles = {contact(stem, line)[0] for line in original.values()}
    shift = next(k for k in range(3*len(poles)+1) if not {k-3, k-4, k-5} & poles)
    anchor, direction = at(stem, shift), stem[1]
    normal = (-direction[1], direction[0])
    epsilon = F(1, 16)
    while True:
        trial = {**original, **{
            i: (add(anchor, scale(epsilon*j*j, normal)),
                add(direction, scale(epsilon*j, normal)))
            for j, i in enumerate(fresh, 1)}}
        if generic(trial.values()):
            candidate = {i: homogeneous(trial[i]) for i in labels}
            crossings = verify_intersections(candidate)
            if all(
                sorted((n if n != old else attached[i] for n in old_neighbours_of_i),
                       key=lambda j: line_coordinate(candidate, i, crossings[i][j])) ==
                [n if n != old else attached[i] for n in sorted(old_neighbours_of_i,
                     key=lambda j: line_coordinate(lines, i, old_layout[i][j]))]
                for i, old_neighbours_of_i in prior.items() if i != old
            ):
                break
        epsilon /= 2
    options = split_options(candidate, crossings, adjacency, labels)
    new_codes = {}
    for i, legal in zip(labels, options):
        if i in fresh:
            new_codes[i] = legal[0]
            continue
        # Preserve the old block assignment under replacement of its one label.
        target = {frozenset(attached[i] if j == old else j for j in b)
                  for b in blocks_for_digit(prior[i], codes[i])}
        new_codes[i] = next(d for d in legal
                            if set(blocks_for_digit(adjacency[i], d)) == target)
    return candidate, frozenset(new_edges), new_codes


def connectivity(labels, edges):
    adjacency = neighbors(edges, labels)
    for removed in combinations(labels, 2):
        remaining = set(labels) - set(removed)
        reached = {min(remaining)}
        work = list(reached)
        while work:
            for j in set(adjacency[work.pop()]) & (remaining - reached):
                reached.add(j)
                work.append(j)
        require(reached == remaining, "the expanded carrier must stay three-connected")


def probe():
    lines = full_lines(json.loads(CERTIFICATES.read_text())["YZ"]["layouts"][271])
    edges, codes = OLD_EDGES["YZ"], dict.fromkeys(OLD_LABELS, 0)
    fresh = iter(i for i in ascii_letters if i not in OLD_LABELS)
    old = "R"
    results = []
    for step in range(7):
        labels = tuple(sorted(lines.keys()))
        code = tuple(codes[i] for i in labels)
        if step in (0, 1, 3, 6):
            connectivity(labels, edges)
            inputs = list(fixed_core_problem(lines, edges, code, "PQ", "XYZ", labels))
            require(inputs and all(classify(F(0), w[2]) == ("outside-closure", F(1))
                                   for _, _, w, _, _ in inputs),
                    "old corner must stay one normalized unit from its allowed window")
            _, restored = reinsert(lines, edges, code, "PQ", "XYZ", labels)
            require(restored is not None, "expanded carrier has lost its exact reinsertion")
            results.append({"supports": len(labels), "marks": len(edges),
                            "points": len(edges)+2*len(labels), "segments": 2*len(labels),
                            "corner_gap": "1"})
        if step < 6:
            new = tuple(next(fresh) for _ in range(3))
            lines, edges, codes = replace_by_triangle(lines, edges, codes, old, new)
            old = new[-1]
    return results


if __name__ == "__main__":
    print(json.dumps(probe(), indent=2))

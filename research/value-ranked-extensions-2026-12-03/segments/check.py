#!/usr/bin/env python3
"""Classify two-block contact orders on selected six-line carriers."""

import argparse
from itertools import combinations, permutations, product
import json
from pathlib import Path
import random
import runpy


def carrier(omitted):
    removed = {frozenset(e) for e in omitted}
    return tuple(tuple(u for u in range(6) if u != v and
                       frozenset((u, v)) not in removed) for v in range(6))


def partition_index(part, neighbours):
    if len(neighbours) == 3:
        return neighbours.index(part[1])
    a, b = part[:2], part[2:]
    mate = next(v for v in (a if neighbours[0] in a else b) if v != neighbours[0])
    return neighbours.index(mate) - 1


def planar_partitions(cases):
    """Enumerate sphere rotations of the connected nonisolated carrier."""
    graph = cases.graph
    vertices = tuple(v for v, ns in enumerate(graph) if ns)
    darts = {(v, u) for v in vertices for u in graph[v]}
    if not vertices:
        return cases.requests
    reached = {vertices[0]}
    while True:
        expanded = reached | {u for v in reached for u in graph[v]}
        if expanded == reached:
            break
        reached = expanded
    assert reached == set(vertices)
    wanted_faces = 2 - len(vertices) + len(darts) // 2
    rotations = [[(ns[0], *p) for p in permutations(ns[1:])] for ns in graph if ns]
    planar = set()
    for rows in product(*rotations):
        rotation = dict(zip(vertices, rows))
        unseen = darts.copy()
        faces = 0
        while unseen:
            start = dart = unseen.pop()
            while True:
                u, v = dart
                row = rotation[v]
                dart = (v, row[(row.index(u) + 1) % len(row)])
                if dart == start:
                    break
                unseen.remove(dart)
            faces += 1
        if faces != wanted_faces:
            continue
        options = []
        for v in cases.slots:
            row = rotation[v]
            if len(row) == 4:
                options.append(tuple(partition_index(order, graph[v])
                                     for order in (row, row[1:] + row[:1])))
            else:
                options.append(tuple(range(3)))
        planar.update(product(*options))
    return planar


class Cases:
    def __init__(self, graph):
        self.graph = graph
        self.slots = tuple(i for i, ns in enumerate(graph) if len(ns) >= 3)
        self.requests = set(product(range(3), repeat=len(self.slots)))
        self.automorphisms = []
        self.relabellings = []
        remaining = set(permutations(range(6)))
        for p in sorted(remaining):
            if all(set(p[u] for u in graph[v]) == set(graph[p[v]]) for v in range(6)):
                self.automorphisms.append(p)
        for p in sorted(remaining):
            if p not in remaining:
                continue
            self.relabellings.append(p)
            remaining.difference_update(tuple(a[i] for i in p) for a in self.automorphisms)
        self.abstract = set()
        self.witnesses = {}

    def motions(self, order):
        for p in self.relabellings:
            inverse = tuple(p.index(v) for v in range(6))
            projected = {
                v: tuple(p[w] for w in order[inverse[v]] if p[w] in self.graph[v])
                for v in self.slots
            }
            yield p, projected

    def requests_for(self, projected):
        choices = []
        for v in self.slots:
            index = partition_index(projected[v], self.graph[v])
            choices.append(tuple(k for k in range(3) if k != index)
                           if len(self.graph[v]) == 3 else (index,))
        yield from product(*choices)

    def moved_rows(self, order):
        used = set()
        for p, projection in self.motions(order):
            pattern = tuple(projection[v] for v in self.slots)
            if pattern in used:
                continue
            used.add(pattern)
            for a in self.automorphisms:
                moved = {a[v]: tuple(a[w] for w in projection[v]) for v in self.slots}
                mapping = tuple(a[v] for v in p)
                for request in self.requests_for(moved):
                    yield mapping, request

    def observe(self, order, witness=None):
        target = self.abstract if witness is None else self.witnesses
        stop = self.requests if witness is None else self.abstract
        for p, request in self.moved_rows(order):
            if request in target:
                continue
            if witness is None:
                self.abstract.add(request)
            else:
                labelled = [None] * 6
                for i, j in enumerate(p):
                    labelled[j] = (witness[0][i], witness[1][i])
                self.witnesses[request] = labelled
            if len(target) == len(stop):
                return

    def check_witnesses(self, line_orders):
        for request, lines in self.witnesses.items():
            order = line_orders(*zip(*lines))
            projected = {v: tuple(w for w in order[v] if w in self.graph[v])
                         for v in self.slots}
            assert request in set(self.requests_for(projected))

    def relabel_request(self, request, mapping):
        moved = {}
        for v, digit in zip(self.slots, request):
            row = self.graph[v]
            target = self.graph[mapping[v]]
            if len(row) == 3:
                index = target.index(mapping[row[digit]])
            else:
                a = (row[0], row[digit + 1])
                b = tuple(w for w in row if w not in a)
                index = partition_index(tuple(mapping[w] for w in a + b), target)
            moved[mapping[v]] = index
        return tuple(moved[v] for v in self.slots)

    def impossible_orbits(self):
        unseen = self.requests - self.abstract
        orbits = []
        while unseen:
            first = min(unseen)
            orbit = {self.relabel_request(first, p) for p in self.automorphisms}
            assert orbit <= unseen
            unseen -= orbit
            orbits.append({"representative": first, "size": len(orbit)})
        return orbits


def classify(upstream):
    path6 = list(zip(range(5), range(1, 6)))
    isolate0 = [(0, i) for i in range(1, 6)]
    triangle1 = [(0, 1), (1, 2), (0, 2)]
    triangle2 = [(3, 4), (4, 5), (3, 5)]
    omitted = {
        "octahedron": [(0, 1), (2, 3), (4, 5)],
        "two-stars": [(0, 1), (0, 2), (3, 4), (3, 5)],
        "star-and-edge": [(0, 1), (0, 2), (0, 3), (4, 5)],
        "K5-plus-isolate": isolate0,
        "octahedron-minus-edge": [(0, 1), (2, 3), (4, 5), (0, 2)],
        "K5-minus-edge-plus-isolate": isolate0 + [(1, 2)],
        "K5-minus-matching-plus-isolate": isolate0 + [(1, 2), (3, 4)],
        "complement-P6": path6,
        "complement-C6": path6 + [(0, 5)],
        "complement-C4-and-edge": [(0, 1), (1, 2), (2, 3), (0, 3), (4, 5)],
        "complement-P3-and-C3": triangle1[:-1] + triangle2,
        "complement-two-C3": triangle1 + triangle2,
    }
    cases = {name: Cases(carrier(edges)) for name, edges in omitted.items()}
    namespace = runpy.run_path(str(upstream))
    orders, sweeps = namespace["wiring_orders"](6)
    for order in sorted(orders):
        for c in cases.values():
            if c.abstract != c.requests:
                c.observe(order)
    generator = random.Random(34403)
    line_orders = namespace["line_orders"]
    checked = set()
    for trial in range(30000):
        if all(len(c.witnesses) == len(c.abstract) for c in cases.values()):
            break
        slopes = tuple(range(6)) if trial < 6000 else tuple(sorted(generator.sample(range(-20, 21), 6)))
        offsets = (0, *(generator.randint(-40, 40) for _ in range(4)), 0)
        order = line_orders(slopes, offsets)
        if order is None or order in checked:
            continue
        checked.add(order)
        assert order in orders
        for c in cases.values():
            if len(c.witnesses) < len(c.abstract):
                c.observe(order, (slopes, offsets))
    output = {"sweeps": sweeps, "simultaneous_orders": len(orders), "carriers": {}}
    witnesses = {}
    for name, c in cases.items():
        c.check_witnesses(line_orders)
        assert set(c.witnesses) == c.abstract, f"incomplete rational catalogue: {name}"
        planar = planar_partitions(c)
        planar_bad = sorted(planar - c.abstract)
        output["carriers"][name] = {
            "active_vertices": c.slots,
            "requests": len(c.requests),
            "abstract_feasible": len(c.abstract),
            "exact_witnesses": len(c.witnesses),
            "first_impossible_request": min(c.requests - c.abstract, default=None),
            "planar_incidence_requests": len(planar),
            "planar_incidence_impossible": len(planar_bad),
            "first_planar_incidence_impossible": planar_bad[0] if planar_bad else None,
        }
        if name == "K5-minus-edge-plus-isolate":
            output["carriers"][name]["impossible_orbits"] = c.impossible_orbits()
        witnesses[name] = {"".join(map(str, req)): lines for req, lines in sorted(c.witnesses.items())}
    return output, witnesses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="path to the existing five_lines.py")
    parser.add_argument("--witnesses", type=Path, help="write all exact witness coordinates")
    args = parser.parse_args()
    output, witnesses = classify(args.upstream)
    if args.witnesses:
        args.witnesses.write_text(json.dumps(witnesses, separators=(",", ":")) + "\n")
    print(json.dumps(output, indent=2))

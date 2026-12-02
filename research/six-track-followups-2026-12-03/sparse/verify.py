#!/usr/bin/env python3
"""Exhaustive graph and packing checks for the fixed-terminal failure hierarchy."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, product
import json
from pathlib import Path


@dataclass(frozen=True)
class Layout:
    cells: int
    lanes: int

    @property
    def order(self):
        return self.cells * (self.lanes + 2)

    @property
    def stride(self):
        return 2 * self.lanes + 1

    @property
    def edge_count(self):
        return self.cells * self.stride + self.cells - 1

    def edges(self, weights):
        edges = []
        for index, weight in enumerate(weights):
            base = index * (self.lanes + 2)
            for middle in range(base + 2, base + self.lanes + 2):
                edges.extend(((base, middle, 1), (base + 1, middle, 1)))
            edges.append((base, base + 1, weight))
        for index in range(self.cells - 1):
            base = index * (self.lanes + 2)
            edges.append((base + 3, base + self.lanes + 4, 1))
        return edges

    def revelation(self, index):
        """Keep a attached to u, b attached to v, and all other lanes attached to u."""
        base = index * self.stride
        return tuple(base + 2 * j + (j != 1) for j in range(self.lanes))


def solve(order, terminals, edges, closed):
    """Compute the physical-graph response and canonical edge IDs independently."""
    closed = set(closed)
    adjacent = [[] for _ in range(order)]
    remaining = []
    for edge_id, (u, v, weight) in enumerate(edges):
        if edge_id not in closed:
            adjacent[u].append((v, weight, edge_id))
            adjacent[v].append((u, weight, edge_id))
            remaining.append((weight, edge_id, u, v))

    source, target = terminals
    distance = None
    route = ()
    heap = [(0, (), source)]
    visited = set()
    while heap:
        cost, path, vertex = heappop(heap)
        if vertex in visited:
            continue
        visited.add(vertex)
        if vertex == target:
            distance, route = cost, path
            break
        for neighbor, weight, edge_id in adjacent[vertex]:
            if neighbor not in visited:
                heappush(heap, (cost + weight, path + (edge_id,), neighbor))

    representatives = list(range(order))

    def root(vertex):
        while representatives[vertex] != vertex:
            vertex = representatives[vertex]
        return vertex

    selected = []
    forest_weight = 0
    for weight, edge_id, u, v in sorted(remaining):
        left, right = root(u), root(v)
        if left != right:
            representatives[left] = right
            forest_weight += weight
            selected.append(edge_id)
    return (distance, forest_weight, order - len(selected)), (route, tuple(sorted(selected)))


def predict(layout, weights, closed):
    """Read only cut IDs and a stored weight for each exposed cell."""
    cuts = {}
    hidden_closed = set()
    bridges = 0
    for edge_id in closed:
        cell, relative = divmod(edge_id, layout.stride)
        if cell >= layout.cells:
            bridges += 1
        elif relative < 2 * layout.lanes:
            lane, side = divmod(relative, 2)
            data = cuts.setdefault(cell, {})
            data[lane] = data.get(lane, 0) | (1 << side)
        else:
            hidden_closed.add(cell)

    connected_route = bridges == 0
    route_weight = 3 * layout.cells - 1
    components = 1 + bridges
    forest_surcharge = 0
    for cell, branches in cuts.items():
        components += sum(mask == 3 for mask in branches.values())
        a, b = branches.get(0, 0), branches.get(1, 0)
        connected_route &= a != 3 and b != 3
        separated = len(branches) == layout.lanes
        surviving = cell not in hidden_closed
        if separated and surviving:
            forest_surcharge += weights[cell] - 1
        if separated and not surviving:
            components += 1
        if {a, b} == {1, 2}:
            if not separated:
                route_weight += 2
            elif surviving:
                route_weight += weights[cell]
            else:
                connected_route = False
    return route_weight if connected_route else None, layout.order - components + forest_surcharge, components


def graph_queries(layout, max_failures):
    return [cut for size in range(max_failures + 1)
            for cut in combinations(range(layout.edge_count), size)]


def graph_check(cells, lanes, alphabet):
    layout = Layout(cells, lanes)
    terminals = (2, layout.order - layout.lanes + 1)
    queries = graph_queries(layout, lanes)
    base_signatures = set()
    distance_signatures = set()
    forest_signatures = set()
    checked = 0
    for weights in product(range(3, 3 + alphabet), repeat=cells):
        graph = layout.edges(weights)
        baseline = []
        distances = []
        forests = []
        for closed in queries:
            answer, _ = solve(layout.order, terminals, graph, closed)
            assert answer == predict(layout, weights, closed), (weights, closed, answer)
            distances.append(answer[0])
            forests.append(answer[1:])
            if len(closed) < lanes:
                baseline.append(answer)
            checked += 1
        base_signatures.add(tuple(baseline))
        distance_signatures.add(tuple(distances))
        forest_signatures.add(tuple(forests))
        for index, value in enumerate(weights):
            answer, _ = solve(layout.order, terminals, graph, layout.revelation(index))
            assert answer == (3 * cells - 1 + value, layout.order - 2 + value, 1)
            checked += 1
    assert len(base_signatures) == 1
    assert len(distance_signatures) == len(forest_signatures) == alphabet**cells
    return {"cells": cells, "k": lanes, "W": alphabet, "k_classes": alphabet**cells,
            "cases_checked": checked, "max_degree": max(
                sum(vertex in edge[:2] for edge in graph) for vertex in range(layout.order))}


def approximate_check():
    layout = Layout(2, 2)
    queries = graph_queries(layout, 2 * layout.lanes - 1)
    values = tuple(range(3, 8))
    records = []
    for epsilon in map(Fraction, ("0", "1/2", "1", "3/2", "2", "7/3")):
        width = int(2 * epsilon) + 1
        anchors = values[::width]
        pack = list(product(anchors, repeat=layout.cells))
        for left, right in combinations(pack, 2):
            differing = next(index for index in range(layout.cells) if left[index] != right[index])
            disclosed = layout.revelation(differing)
            answer_a = predict(layout, left, disclosed)
            answer_b = predict(layout, right, disclosed)
            assert abs(answer_a[0] - answer_b[0]) > 2 * epsilon
            assert abs(answer_a[1] - answer_b[1]) > 2 * epsilon

        used_codes = set()
        for weights in product(values, repeat=layout.cells):
            code = tuple((weight - values[0]) // width for weight in weights)
            used_codes.add(code)
            representatives = [
                Fraction(anchors[label] + min(anchors[label] + width - 1, values[-1]), 2)
                for label in code
            ]
            for closed in queries:
                actual = predict(layout, weights, closed)
                decoded = predict(layout, representatives, closed)
                assert decoded[2] == actual[2]
                for true_value, estimated in zip(actual, decoded, strict=True):
                    if true_value is None:
                        assert estimated is None
                    else:
                        assert estimated is not None and abs(estimated - true_value) <= epsilon
        assert len(used_codes) == len(pack) == ((len(values) + width - 1) // width)**layout.cells
        records.append({"epsilon": str(epsilon), "codes": len(pack)})
    return records


def two_active_cells_check():
    layout = Layout(2, 2)
    both = layout.revelation(0) + layout.revelation(1)
    before = predict(layout, (3, 3), both)
    after = predict(layout, (4, 4), both)
    assert after[0] - before[0] == after[1] - before[1] == 2
    for cut in graph_queries(layout, 2 * layout.lanes):
        small_group = [predict(layout, w, cut) for w in ((3, 3), (3, 4), (4, 3))]
        assert len({a[2] for a in small_group}) == 1
        for axis in (0, 1):
            if small_group[0][axis] is None:
                assert all(a[axis] is None for a in small_group)
            else:
                vals = [a[axis] for a in small_group]
                assert None not in vals and max(vals) - min(vals) <= 1
    return {"epsilon": "1/2", "one_active_cell_codes": 1, "two_active_cells_codes": 2}


def canonical_edge_check():
    layout = Layout(2, 2)
    terminals = (2, 7)
    base = layout.edges((3, 3))
    checked = 0
    for closed in graph_queries(layout, layout.edge_count):
        _, identifiers = solve(layout.order, terminals, base, closed)
        for weights in product(range(3, 6), repeat=2):
            response, actual = solve(layout.order, terminals, layout.edges(weights), closed)
            assert actual == identifiers, (weights, closed)
            assert response == predict(layout, weights, closed)
            checked += 1
    return checked


def response_metric_check():
    layout = Layout(2, 2)
    states = list(product(range(3, 6), repeat=layout.cells))
    maxima = {(left, right): [0, 0] for left, right in combinations(states, 2)}
    checks = 0
    for budget in range(layout.edge_count + 1):
        readable = min(layout.cells, budget // layout.lanes)
        for cut in combinations(range(layout.edge_count), budget):
            results = {x: predict(layout, x, cut) for x in states}
            for pair, recorded in maxima.items():
                a, b = (results[state] for state in pair)
                assert a[2] == b[2] and (a[0] is None) == (b[0] is None)
                for axis in (0, 1):
                    if a[axis] is not None:
                        recorded[axis] = max(recorded[axis], abs(a[axis] - b[axis]))
        for (left, right), actual in maxima.items():
            deltas = [a - b for a, b in zip(left, right, strict=True)]
            expected = max(sum(sorted((max(sign * delta, 0) for delta in deltas),
                                      reverse=True)[:readable]) for sign in (1, -1))
            assert actual == [expected, expected]
            checks += 1
    return checks


def cubic_cap_check():
    layout = Layout(2, 2)
    terminals = (2, 7)
    all_cases = 0
    subcritical, route_classes, forest_classes = set(), set(), set()
    for weights in product(range(3, 6), repeat=2):
        graph = layout.edges(weights)
        order = layout.order
        for terminal in terminals:
            p, q, r, s, middle = range(order, order + 5)
            graph.extend(((p, r, 1), (p, s, 1), (q, r, 1), (q, s, 1), (r, s, 1),
                          (p, middle, 1), (q, middle, 1), (terminal, middle, 1)))
            order += 5
        assert all(sum(v in edge[:2] for edge in graph) == 3 for v in range(order))
        subcritical.add(tuple(solve(order, terminals, graph, cut)[0]
                              for length in (0, 1) for cut in combinations(range(len(graph)), length)))
        route_profile, forest_profile = [], []
        for cut in combinations(range(len(graph)), 2):
            result, _ = solve(order, terminals, graph, cut)
            route_profile.append(result[0])
            forest_profile.append(result[1:])
            all_cases += 1
        route_classes.add(tuple(route_profile))
        forest_classes.add(tuple(forest_profile))
    assert len(subcritical) == 1
    assert len(route_classes) == len(forest_classes) == 9
    return {"all_degrees_three": True, "cases_checked": all_cases, "k_classes": 9}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    cases = [graph_check(n, k, w) for n, k, w in product((1, 2, 3), (2, 3), (1, 2, 3))]
    output = json.dumps({
        "format": "all-edges-failure-depth-v1",
        "graph_cases": cases,
        "shortest_path_and_forest_comparisons": sum(row["cases_checked"] for row in cases),
        "approximate_packing": approximate_check(),
        "unrestricted_edge_identifier_comparisons": canonical_edge_check(),
        "all_budget_pairwise_metric_comparisons": response_metric_check(),
        "two_active_cell_limit": two_active_cells_check(),
        "cubic_caps": cubic_cap_check(),
    }, sort_keys=True, indent=2) + "\n"
    if args.check is not None and args.check.read_text() != output:
        parser.exit(1, "saved failure-depth receipt differs from replay\n")
    print(output, end="")


if __name__ == "__main__":
    main()

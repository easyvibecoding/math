#!/usr/bin/env python3
"""Exact rank-two Gram feasibility on a supplied small-diameter decomposition."""

import argparse
from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
import json
from math import isqrt
from pathlib import Path
from random import Random


def edge(u, v):
    return min(u, v), max(u, v)


def bfs(adjacency, root):
    parents = {root: None}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in sorted(adjacency[u]):
            if v not in parents:
                parents[v] = u
                queue.append(v)
    return parents


def exact_square_root(value):
    n, d = isqrt(value.numerator), isqrt(value.denominator)
    if n * n == value.numerator and d * d == value.denominator:
        return Q(n, d)
    return None


def multiply_phase_word(word):
    # Each row represents coefficient * sqrt(radicand) * i**imaginary.
    terms = [(Q(1), Q(1), False)]
    for cosine, sign in word:
        radicand = 1 - cosine * cosine
        next_terms = []
        for coefficient, square, imaginary in terms:
            if cosine:
                next_terms.append((coefficient * cosine, square, imaginary))
            if radicand:
                factor = -sign if imaginary else sign
                next_terms.append((coefficient * factor, square * radicand, not imaginary))
        terms = next_terms
    return terms


def radical_sum_is_zero(terms):
    groups = {}
    for coefficient, radicand in terms:
        if not coefficient:
            continue
        for representative in groups:
            scale = exact_square_root(radicand / representative)
            if scale is not None:
                groups[representative] += coefficient * scale
                break
        else:
            groups[radicand] = coefficient
    return all(total == 0 for total in groups.values())


def invert(word):
    return tuple((cosine, -sign) for cosine, sign in word)


def decomposition_data(entries, bags, links):
    if not bags or any(not bag for bag in bags):
        raise ValueError("expected a nonempty tree of nonempty bags")
    vertices = set.union(*(set(bag) for bag in bags))
    graph = {v: set() for v in vertices}
    tree = {i: set() for i in range(len(bags))}
    for i, j in links:
        if i == j or j in tree[i]:
            raise ValueError("duplicate or self tree link")
        tree[i].add(j)
        tree[j].add(i)
    parents = bfs(tree, 0)
    if len(parents) != len(bags) or len(links) != len(bags) - 1:
        raise ValueError("bag links must form a tree")
    for v in vertices:
        containing = {i for i, bag in enumerate(bags) if v in bag}
        subtree = {i: tree[i] & containing for i in containing}
        if len(bfs(subtree, min(containing))) != len(containing):
            raise ValueError("running intersection failed")
    for (u, v), cosine in entries.items():
        if u >= v or not -1 <= cosine <= 1:
            raise ValueError("expected canonical edges with cosine in [-1, 1]")
        if not any(u in bag and v in bag for bag in bags):
            raise ValueError("edge has no containing bag")
        graph[u].add(v)
        graph[v].add(u)
    return graph, tree, parents


def decide(entries, bags, links):
    graph, tree, parents = decomposition_data(entries, bags, links)
    states = []
    path_support_outside_bag = False

    @lru_cache(maxsize=8192)
    def edge_is_real_part(word, target):
        terms = [(a, r) for a, r, imaginary in multiply_phase_word(word) if not imaginary]
        return radical_sum_is_zero([*terms, (-target, Q(1))])

    @lru_cache(maxsize=8192)
    def equal_unit_products(left, right):
        terms = multiply_phase_word(left) + [
            (-a, r, imaginary) for a, r, imaginary in multiply_phase_word(right)
        ]
        return all(radical_sum_is_zero([(a, r) for a, r, kind in terms if kind == imaginary])
                   for imaginary in (False, True))

    for bag in bags:
        anchor = min(bag)
        graph_parents = bfs(graph, anchor)
        paths = {}
        for v in bag:
            u = v
            path = []
            while u != anchor:
                if u not in graph_parents:
                    raise ValueError("bag spans graph components")
                p = graph_parents[u]
                path.append((p, u))
                u = p
            paths[v] = tuple(reversed(path))
        support = sorted({edge(u, v) for path in paths.values() for u, v in path})
        path_support_outside_bag |= any(u not in bag or v not in bag for u, v in support)
        local_edges = [e for e in combinations(sorted(bag), 2) if e in entries]
        local_states = []
        for signs in product((-1, 1), repeat=len(support)):
            by_edge = dict(zip(support, signs))
            state = {
                v: tuple((entries[edge(u, w)], by_edge[edge(u, w)] * (1 if u < w else -1))
                         for u, w in path)
                for v, path in paths.items()
            }
            if all(edge_is_real_part(invert(state[u]) + state[v], entries[u, v])
                   for u, v in local_edges):
                local_states.append(state)
        states.append(local_states)

    before_filter = max(map(len, states))
    for node in reversed(parents):
        parent = parents[node]
        if parent is None:
            continue
        overlap = sorted(set(bags[node]) & set(bags[parent]))
        if not overlap:
            if not states[node]:
                states[parent] = []
            continue
        base, *rest = overlap
        child_keys = [tuple(invert(state[base]) + state[v] for v in rest)
                      for state in states[node]]
        retained = []
        for state in states[parent]:
            key = tuple(invert(state[base]) + state[v] for v in rest)
            if any(all(equal_unit_products(a, b) for a, b in zip(key, child_key))
                   for child_key in child_keys):
                retained.append(state)
        states[parent] = retained
    return bool(states[0]), before_filter, path_support_outside_bag


def multiply(left, right):
    a, b = left
    c, d = right
    return a * c - b * d, a * d + b * c


def rational_phase_oracle(entries):
    """Independent brute force: propagate exact Gaussian-rational phases."""
    adjacency = {}
    phases = {}
    for (u, v), cosine in entries.items():
        adjacency.setdefault(u, set()).add(v)
        adjacency.setdefault(v, set()).add(u)
        sine = exact_square_root(1 - cosine**2)
        if sine is None:
            raise ValueError("rational oracle needs rational sines")
        phases[u, v] = cosine, sine
    forest = {}
    for v in sorted(adjacency):
        if v not in forest:
            forest.update(bfs(adjacency, v))
    tree_edges = [(p, v) for v, p in forest.items() if p is not None]
    for signs in product((-1, 1), repeat=len(tree_edges)):
        sign_by_child = {v: sign for (_, v), sign in zip(tree_edges, signs)}
        points = {}
        for v, p in forest.items():
            if p is None:
                points[v] = Q(1), Q(0)
            else:
                cosine, sine = phases[edge(p, v)]
                points[v] = multiply(points[p], (cosine, sign_by_child[v] * sine))
        if all(points[u][0] * points[v][0] + points[u][1] * points[v][1] == cosine
               for (u, v), cosine in entries.items()):
            return True
    return False


def parity_feasible(entries):
    """Always sufficient, and necessary if all phase relations are even."""
    masks = {cosine: 1 << i for i, cosine in enumerate(sorted(set(entries.values()) - {Q(1)}))}
    adjacency = {}
    for (u, v), cosine in entries.items():
        mask = masks.get(cosine, 0)
        adjacency.setdefault(u, []).append((v, mask))
        adjacency.setdefault(v, []).append((u, mask))
    potentials = {}
    for root in adjacency:
        if root in potentials:
            continue
        potentials[root] = 0
        stack = [root]
        while stack:
            u = stack.pop()
            for v, mask in adjacency[u]:
                expected = potentials[u] ^ mask
                if v in potentials:
                    if potentials[v] != expected:
                        return False
                else:
                    potentials[v] = expected
                    stack.append(v)
    return True


def rational_square(value):
    return value > 0 and exact_square_root(value) is not None


def check_square_class_certificate(labels):
    """Sufficient field-square certificate for absence of odd relations."""
    labels = sorted(set(labels) - {Q(1)})
    span = [Q(1)]
    for cosine in labels:
        if cosine == -1:
            continue
        generator = cosine**2 - 1
        if not any(rational_square(generator / s) for s in span):
            span.extend(generator * s for s in span[:])
    for cosine in labels:
        representative = Q(-1) if cosine == -1 else 2 * (1 + cosine)
        if any(rational_square(representative / s) for s in span):
            return False
        span.extend(representative * s for s in span[:])
    return True


def replay():
    rng = Random(76519)
    totals = {"feasible": 0, "infeasible": 0, "uses_paths_outside_bag": 0, "largest_bag_table": 0}
    palette = [Q(-1), Q(-4, 5), Q(-3, 5), Q(0), Q(3, 5), Q(5, 13), Q(1)]
    for run in range(180):
        n = rng.randrange(3, 10)
        bags = [{0, 1, 2}]
        links = []
        edges = {(0, 2), (1, 2)}
        for v in range(3, n):
            parent = rng.randrange(len(bags))
            u, w = rng.sample(sorted(bags[parent]), 2)
            links.append((parent, len(bags)))
            bags.append({u, w, v})
            edges.add(edge(u, v))
            if rng.randrange(4):
                edges.add(edge(w, v))
        if run % 2:
            entries = {e: rng.choice(palette) for e in sorted(edges)}
        else:
            unit = [(Q(1), Q(0)), (Q(0), Q(1)), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13))]
            points = [rng.choice(unit) for _ in range(n)]
            entries = {(u, v): points[u][0] * points[v][0] + points[u][1] * points[v][1]
                       for u, v in sorted(edges)}
        actual, table, outside = decide(entries, bags, links)
        assert actual == rational_phase_oracle(entries)
        totals["feasible" if actual else "infeasible"] += 1
        totals["uses_paths_outside_bag"] += outside
        totals["largest_bag_table"] = max(totals["largest_bag_table"], table)

    theta = {(0, 2): Q(0), (1, 2): Q(0), (0, 3): Q(1), (1, 3): Q(1),
             (0, 4): Q(-1), (1, 4): Q(1)}
    theta_bags = [{0, 1, x} for x in (2, 3, 4)]
    theta_links = [(0, 1), (0, 2)]
    assert all(decide({e: theta[e] for e in theta if e[1] in terminals},
                      [theta_bags[i] for i in (0, j)], [(0, 1)])[0]
               for j, terminals in ((1, {2, 3}), (2, {2, 4})))
    assert decide(theta, theta_bags, theta_links) == (False, 4, True)
    assert decide({**theta, (0, 4): Q(1)}, theta_bags, theta_links)[0]

    # For a unit-diagonal triangle with both first correlations 1/3,
    # the exact zero-determinant choices for the third are 1 and -7/9.
    for c, expected in ((Q(-7, 9), True), (Q(1), True), (Q(-3, 4), False)):
        entries = {(0, 1): Q(1, 3), (1, 2): Q(1, 3), (0, 2): c}
        determinant = 1 + 2 * c / 9 - c * c - Q(2, 9)
        assert decide(entries, [{0, 1, 2}], [])[0] == expected == (determinant == 0)

    independent = [Q(1), Q(0), Q(3, 5), Q(5, 13)]
    assert check_square_class_certificate(independent)
    assert not check_square_class_certificate([Q(-1), Q(0)])
    assert not check_square_class_certificate([Q(-1, 2)])
    for _ in range(120):
        entries = {(u, v): rng.choice(independent) for u, v in combinations(range(6), 2)
                   if rng.randrange(3)}
        assert parity_feasible(entries) == rational_phase_oracle(entries)
    dependent = {(0, 1): Q(3, 5), (1, 2): Q(3, 5), (0, 2): Q(-7, 25)}
    assert not check_square_class_certificate(dependent.values())
    assert not parity_feasible(dependent) and rational_phase_oracle(dependent)

    # Unbounded distinct rational labels with width 2 and diameter 2.
    # All complete paths 0-v-1 share endpoint directions 1 and i.
    count = 90
    book = {}
    for v in range(2, count + 2):
        t = Q(1, v)
        book[0, v] = (1 - t*t) / (1 + t*t)
        book[1, v] = (2 * t) / (1 + t*t)
    book_bags = [{0, 1, v} for v in range(2, count + 2)]
    book_links = [(0, i) for i in range(1, count)]
    assert decide(book, book_bags, book_links)[0]
    assert not decide({**book, (0, count + 1): Q(1), (1, count + 1): Q(1)},
                      book_bags, book_links)[0]

    try:
        decide(theta, theta_bags, [(0, 1)])
    except ValueError:
        pass
    else:
        raise AssertionError("malformed bag tree accepted")
    return {"randomized_rational_sine_cases": totals,
            "theta_separately_feasible_but_jointly_infeasible": True,
            "irrational_sine_triangle_cases": 3,
            "certified_arithmetic_parity_cases": 120,
            "parity_rejection_false_without_promise": True,
            "width_two_diameter_two_distinct_labels": len(set(book.values())),
            "width_two_diameter_two_negative_control": True,
            "malformed_decomposition_rejected": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    result = json.dumps(replay(), sort_keys=True, indent=2) + "\n"
    if args.check is None:
        print(result, end="")
    elif args.check.read_text() != result:
        raise SystemExit(f"replay disagrees with {args.check}")
    else:
        print(f"Verified {args.check}")


if __name__ == "__main__":
    main()

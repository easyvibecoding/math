#!/usr/bin/env python3
"""Witness a three-dimensional projective embedding of a 2-degenerate graph."""

import argparse
import heapq
from itertools import combinations
import json
from pathlib import Path
import random


def graph_from_json(data):
    n = data['vertices']
    faithful = data.get('faithful', False)
    if type(n) is not int or n < 0 or type(faithful) is not bool:
        raise ValueError('vertices must be nonnegative and faithful must be Boolean')
    edges = set()
    for u, v in data['edges']:
        if (type(u) is not int or type(v) is not int or
                not 0 <= u < n or not 0 <= v < n or u == v):
            raise ValueError('edge endpoints must be distinct vertices')
        edge = (min(u, v), max(u, v))
        if edge in edges:
            raise ValueError('repeated edge')
        edges.add(edge)
    return n, edges, faithful


def construction_order(n, edges):
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    remaining = [len(x) for x in neighbors]
    ready = [v for v, degree in enumerate(remaining) if degree <= 2]
    heapq.heapify(ready)
    order = []
    while ready:
        v = heapq.heappop(ready)
        earlier = tuple(sorted(u for u in neighbors[v] if remaining[u] >= 0))
        order.append((v, earlier))
        remaining[v] = -1
        for u in earlier:
            remaining[u] -= 1
            if remaining[u] == 2:
                heapq.heappush(ready, u)
    if len(order) != n:
        raise ValueError('the graph is outside the 2-degenerate class')
    return list(reversed(order))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def construct(order, seeds, modulus=None):
    vectors = [None] * len(order)
    free = iter(seeds)
    for v, earlier in order:
        if not earlier:
            value = tuple(next(free))
        elif len(earlier) == 1:
            value = cross(vectors[earlier[0]], next(free))
        else:
            value = cross(vectors[earlier[0]], vectors[earlier[1]])
        if modulus is not None:
            value = tuple(x % modulus for x in value)
        vectors[v] = value
    return vectors


def check_vectors(vectors, edges, faithful, modulus=None):
    def nonzero(x):
        return x != 0 if modulus is None else x % modulus != 0

    if any(not any(map(nonzero, vector)) for vector in vectors):
        return False
    for i, j in combinations(range(len(vectors)), 2):
        if not any(map(nonzero, cross(vectors[i], vectors[j]))):
            return False
        orthogonal = not nonzero(dot(vectors[i], vectors[j]))
        if (i, j) in edges:
            if not orthogonal:
                return False
        elif faithful and orthogonal:
            return False
    return True


def replay(graph, certificate):
    n, edges, faithful = graph
    order = construction_order(n, edges)
    modulus = certificate['modulus']
    seeds = certificate['seeds']
    if type(modulus) is not int or not 2 <= modulus < (1 << (12 * (n + 1))):
        return False
    if not isinstance(seeds, list) or len(seeds) != sum(len(parent) < 2 for _, parent in order):
        return False
    if any(not isinstance(seed, list) or len(seed) != 3 or
           not all(type(x) is int and 0 <= x < modulus for x in seed) for seed in seeds):
        return False
    vectors = construct(order, seeds, modulus)
    return check_vectors(vectors, edges, faithful, modulus)


def search(graph, trials, rng):
    n, edges, faithful = graph
    order = construction_order(n, edges)
    free = sum(len(parent) < 2 for _, parent in order)
    minimum = 1 << (12 * (n + 1) - 1)
    for _ in range(trials):
        modulus = rng.randrange(minimum, 2 * minimum)
        seeds = [[rng.randrange(modulus) for _ in range(3)] for _ in range(free)]
        vectors = construct(order, seeds, modulus)
        if check_vectors(vectors, edges, faithful, modulus):
            return {'modulus': modulus, 'seeds': seeds}
    return None


def from_hyperedges(point_count, hyperedges, faithful=True):
    return {
        'vertices': point_count + len(hyperedges),
        'edges': [[point, point_count + i] for i, edge in enumerate(hyperedges) for point in edge],
        'faithful': faithful,
    }


def pappus_controls():
    hyp = [[0, 1, 2], [3, 4, 5], [0, 4, 6], [1, 3, 6],
           [0, 5, 7], [2, 3, 7], [1, 5, 8], [2, 4, 8]]
    return (from_hyperedges(9, hyp + [[6, 7]], False),
            from_hyperedges(9, hyp + [[6, 7], [7, 8]], False))


def goncalves_hypergraph():
    pairs = tuple(combinations(range(4), 2))
    triples = tuple(combinations(range(4), 3))
    hyperedges = [[i for i, pair in enumerate(pairs) if key in pair] for key in range(4)]
    hyperedges.extend([i, len(pairs) + j] for i, pair in enumerate(pairs)
                      for j, triple in enumerate(triples) if set(pair) <= set(triple))
    return from_hyperedges(len(pairs) + len(triples), hyperedges)


def self_test():
    cycle = graph_from_json({'vertices': 6, 'edges': [[v, (v + 1) % 6] for v in range(6)],
                            'faithful': True})
    seed = 2026120303
    witness = search(cycle, 20, random.Random(seed))
    assert witness is not None and replay(cycle, witness)
    n, edges, faithful = cycle
    integral = construct(construction_order(n, edges), witness['seeds'])
    assert check_vectors(integral, edges, faithful)
    # A deliberate duplicate/zero assignment invalidates the certificate.
    tampered = dict(witness, seeds=[[0, 0, 0] for _ in witness['seeds']])
    assert not replay(cycle, tampered)
    # This modulus with a nonzero divisor of zero is still replayable when successful.
    composite = 1009 * 1013
    rng = random.Random(seed)
    certificate = {'modulus': composite,
                   'seeds': [[rng.randrange(composite) for _ in range(3)] for _ in witness['seeds']]}
    assert replay(cycle, certificate)
    pappusable, pappus_duplicate = pappus_controls()
    positive = graph_from_json(pappusable)
    pappus_witness = search(positive, 20, random.Random(seed))
    assert pappus_witness is not None and replay(positive, pappus_witness)
    assert not replay(graph_from_json(dict(pappusable, faithful=True)), pappus_witness)
    assert search(graph_from_json(dict(pappusable, faithful=True)), 64, random.Random(seed)) is None
    assert search(graph_from_json(pappus_duplicate), 64, random.Random(seed)) is None
    square = graph_from_json({'vertices': 4, 'edges': [[v, (v + 1) % 4] for v in range(4)]})
    assert search(square, 64, random.Random(seed)) is None
    goncalves = graph_from_json(goncalves_hypergraph())
    witness = search(goncalves, 20, random.Random(seed))
    assert witness is not None and replay(goncalves, witness)
    n, edges, exact = goncalves
    integral = construct(construction_order(n, edges), witness['seeds'])
    assert check_vectors(integral, edges, exact)
    print(json.dumps({'faithful_cycle': 'replayed_modular_and_integer',
                      'composite_modulus_witness': 'replayed',
                      'goncalves_incidence_graph': 'replayed_modular_and_integer',
                      'tampered_witness': 'rejected',
                      'pappus_omitted_incidence_edge_only': 'replayed',
                      'pappus_omitted_incidence_faithful': 'no_certificate_in_64_trials',
                      'pappus_duplicate_line_edge_only': 'no_certificate_in_64_trials',
                      'four_cycle': 'no_certificate_in_64_trials'}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graph', nargs='?', type=Path)
    parser.add_argument('--check', type=Path)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--trials', type=int)
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.graph is None:
        parser.error('supply a graph JSON path or --self-test')
    graph = graph_from_json(json.loads(args.graph.read_text()))
    if args.check is not None:
        certificate = json.loads(args.check.read_text())
        valid = replay(graph, certificate)
        print(json.dumps({'valid': valid}))
        raise SystemExit(0 if valid else 1)
    trials = args.trials if args.trials is not None else 200 * (graph[0] + 1)
    if trials < 1:
        parser.error('at least one trial is required')
    rng = random.Random(args.seed) if args.seed is not None else random.SystemRandom()
    witness = search(graph, trials, rng)
    if witness is None:
        print(json.dumps({'status': 'unknown', 'trials': trials}))
        raise SystemExit(2)
    print(json.dumps(witness))


if __name__ == '__main__':
    main()

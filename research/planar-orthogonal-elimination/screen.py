#!/usr/bin/env python3
"""Screen connected square-free bipartite graphs and the KS24 obstruction list."""

import argparse
import hashlib
import json
from pathlib import Path
import random
import subprocess

import networkx as nx

from verify import check_vectors, construct, construction_order, goncalves_hypergraph, graph_from_json, replay


def screen_through(geng, max_order):
    rng = random.Random(2026120303)
    summaries = []
    for n in range(1, max_order + 1):
        graph6 = subprocess.check_output([geng, '-qcbf', str(n)])
        streams = graph6.splitlines()
        planar = 0
        faithful = 0
        unknown = []
        for item in streams:
            graph = nx.from_graph6_bytes(item)
            if not nx.check_planarity(graph)[0]:
                continue
            planar += 1
            edges = {(min(i, j), max(i, j)) for i, j in graph.edges}
            plan = construction_order(n, edges)
            seed_count = sum(len(parents) < 2 for _, parents in plan)
            for _ in range(16):
                modulus = 1000003
                seeds = [[rng.randrange(modulus) for _ in range(3)] for _ in range(seed_count)]
                certificate = {'modulus': modulus, 'seeds': seeds}
                if replay((n, edges, True), certificate):
                    faithful += 1
                    break
            else:
                unknown.append(item.decode())
        summaries.append({'vertices': n, 'bipartite_square_free_connected': len(streams),
                          'planar': planar, 'faithful': faithful, 'unknown_graph6': unknown,
                          'graph6_sha256': hashlib.sha256(graph6).hexdigest()})
    return summaries


def catalogue_audit(path):
    counts = dict(entries=0, planar=0, bipartite=0, planar_bipartite=0, planar_2_degenerate=0)
    for line in path.read_text().splitlines():
        n, m, *raw_edges = line.split()
        n, edges, _ = graph_from_json({'vertices': int(n),
                                       'edges': [list(map(int, e.split('-'))) for e in raw_edges]})
        if len(edges) != int(m):
            raise ValueError('bad catalogue edge count')
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(edges)
        planar = nx.check_planarity(g)[0]
        bipartite = nx.is_bipartite(g)
        counts['entries'] += 1
        counts['planar'] += planar
        counts['bipartite'] += bipartite
        counts['planar_bipartite'] += planar and bipartite
        counts['planar_2_degenerate'] += planar and not nx.k_core(g, 3)
    return dict(counts, sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def goncalves_witness():
    n, edges, faithful = graph_from_json(goncalves_hypergraph())
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(edges)
    planar = nx.check_planarity(graph)[0]
    assert planar and nx.is_bipartite(graph)
    order = construction_order(n, edges)
    rng = random.Random(2026120303)
    modulus = 101
    free = sum(len(parents) < 2 for _, parents in order)
    for _ in range(100):
        seeds = [[rng.randrange(modulus) for _ in range(3)] for _ in range(free)]
        cert = {'modulus': modulus, 'seeds': seeds}
        if replay((n, edges, faithful), cert):
            assert check_vectors(construct(order, seeds), edges, faithful)
            return {'vertices': n, 'edges': len(edges), 'planar': planar, 'certificate': cert}
    raise AssertionError('Goncalves witness search did not finish')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--geng', required=True)
    parser.add_argument('--through', type=int, default=14)
    parser.add_argument('--catalogue', type=Path, required=True)
    args = parser.parse_args()
    result = {'networkx_version': nx.__version__, 'seed': 2026120303,
              'enumeration': screen_through(args.geng, args.through),
              'catalogue': catalogue_audit(args.catalogue),
              'goncalves': goncalves_witness()}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()

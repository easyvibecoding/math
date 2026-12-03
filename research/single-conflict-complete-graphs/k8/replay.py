#!/usr/bin/env python3
"""Check the explicit K8 local partition without a solver."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path


LISTS = ('ABC', 'ADE', 'ADB', 'BAF', 'ADE', 'CAB', 'BAF', 'BDA')


def counts(edges):
    assert [(i, j) for i, j, _, _ in edges] == list(combinations(range(8), 2))
    assert all(a in range(3) and b in range(3) for _, _, a, b in edges)
    histogram = Counter()
    unique = Counter()
    for colors in product(range(3), repeat=8):
        hits = [k for k, (i, j, a, b) in enumerate(edges) if (colors[i], colors[j]) == (a, b)]
        histogram[len(hits)] += 1
        if len(hits) == 1:
            unique[hits[0]] += 1
    return histogram, unique


def main():
    edges = json.loads(Path(__file__).with_name('witness.json').read_text())
    histogram, unique = counts(edges)
    assert histogram[0] == 0 and sum(histogram.values()) == 3**8
    assert set(unique) == set(range(28))
    modified = [row.copy() for row in edges]
    modified[0][2] = 1
    assert counts(modified)[0][0] > 0
    assert len(LISTS) == 8 and all(len(set(names)) == 3 for names in LISTS)
    edge_names = {(i, j): LISTS[i][a] for i, j, a, b in edges}
    assert all(edge_names[i, j] == LISTS[j][b] for i, j, a, b in edges)
    assert all(any(chosen[i] == chosen[j] == name for (i, j), name in edge_names.items())
               for chosen in product(*LISTS))
    # Reinterpreting the colors as rays in disjoint bases gives a four-cycle.
    ray_edges = {frozenset(((i, a), (j, b))) for i, j, a, b in edges}
    cycle = [(0, 0), (1, 0), (3, 1), (4, 0)]
    assert all(frozenset(e) in ray_edges for e in zip(cycle, cycle[1:] + cycle[:1]))
    print(json.dumps({'colors': 3, 'conflicts': len(edges), 'assignments': 3**8,
                      'assignments_by_hit_count': dict(sorted(histogram.items())),
                      'sole_hit_counts_in_table_order': [unique[i] for i in range(28)],
                      'adaptable_lists': LISTS,
                      'adaptable_edge_labels_in_table_order': ''.join(edge_names.values()),
                      'four_cycle_in_ray_interpretation': cycle}, indent=2))


if __name__ == '__main__':
    main()

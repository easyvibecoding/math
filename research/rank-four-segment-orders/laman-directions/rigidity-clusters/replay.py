"""Exact assembly controls for the rigidity-cluster decomposition."""

from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import runpy


CORE = runpy.run_path(str(Path(__file__).resolve().parents[1] / "replay.py"))


def macro_arcs(ports, flip):
    arcs = []
    for (u, v), (a, b) in ports:
        x, y = a*flip[u], b*flip[v]
        if x != y:
            arcs.append((u, v) if x > y else (v, u))
    return arcs


def macro_centers(n, ports, root):
    neighbors = defaultdict(list)
    degrees = [0]*n
    root_signs = []
    for i, ((u, v), (a, b)) in enumerate(ports):
        neighbors[u].append((v, i))
        neighbors[v].append((u, i))
        degrees[u] += 1
        degrees[v] += 1
        if u == root or v == root:
            root_signs.append((i, a if u == root else b))
    assert all(d <= 4 for d in degrees)
    assert degrees[root] < 4 or sum(s for _, s in root_signs)
    bonus = None
    if degrees[root] == 4 and abs(sum(s for _, s in root_signs)) == 2:
        major = 1 if sum(s for _, s in root_signs) > 0 else -1
        bonus = next(i for i, s in root_signs if s != major)

    distances, pending = {root: 0}, deque([root])
    while pending:
        u = pending.popleft()
        for v, _ in neighbors[u]:
            if v not in distances:
                distances[v] = distances[u]+1
                pending.append(v)
    assert len(distances) == n
    weights = [2*n+2*min(distances[u], distances[v])+int(i == bonus)
               for i, ((u, v), _) in enumerate(ports)]
    flip = [1]*n
    total = 0
    while True:
        for v in range(n):
            change = 0
            for _, i in neighbors[v]:
                (a, b), (first, second) = ports[i]
                mixed = first*flip[a] != second*flip[b]
                change += -weights[i] if mixed else weights[i]
            if change < 0:
                flip[v] *= -1
                total += 1
                break
        else:
            break
    assert total <= 8*n*n
    order = CORE["topological"](range(n), macro_arcs(ports, flip))
    assert order is not None
    centers = {v: Q(4*i) for i, v in enumerate(order)}
    labels = []
    for (u, v), (a, b) in ports:
        x, y = a*flip[u], b*flip[v]
        if x != y:
            t = (centers[u]+centers[v])/2
        elif x == 1:
            t = max(centers[u], centers[v])+1
        else:
            t = min(centers[u], centers[v])-1
        assert x*(t-centers[u]) >= 1 and y*(t-centers[v]) >= 1
        labels.append(t)
    return centers, flip, labels, total


def change_chart(lines, parameter):
    return {v: (s/(1+parameter*s), Q(-1), b/(1+parameter*s))
            for v, (s, _, b) in lines.items()}


def make_root_unbalanced(lines, ports, signs):
    assert len(ports) == 4 and sum(signs[v] for v in ports) == 0
    events = sorted((abs(t), t, v) for v, (s, _, _) in lines.items()
                    if s for t in (-1/s,))
    _, first, changed = next(event for event in events if event[2] in ports)
    ray = 1 if first > 0 else -1
    later = [t*ray for _, t, _ in events if t*ray > first*ray]
    farther = ray*min(later) if later else first+ray
    parameter = (first+farther)/2
    after = change_chart(lines, parameter)
    assert CORE["GEOMETRY"]["generic"](after)
    transformed = signs | {v: (signs[v] if 1+parameter*lines[v][0] > 0 else -signs[v])
                           for v in ports}
    assert [v for v in ports if signs[v] != transformed[v]] == [changed]
    assert sum(transformed[v] for v in ports)
    return after, transformed, parameter, changed


def small_clusters(n, edges):
    """Enumerate circuits on a small fixture and independently derive its support clusters."""
    cuts = {}
    for group in range(1, 1<<n):
        size = group.bit_count()
        if size < 2:
            continue
        rows = sum(1<<i for i, (u, v) in enumerate(edges)
                   if group & (1<<u) and group & (1<<v))
        if rows.bit_count() >= 2*size-2:
            cuts[group] = rows
    circuits = []
    for group, rows in cuts.items():
        size = group.bit_count()
        inside = [i for i in range(len(edges)) if rows & (1<<i)]
        proper = [(v, r) for v, r in cuts.items() if v != group and v & group == v]
        for chosen in combinations(inside, 2*size-2):
            trial = sum(1<<i for i in chosen)
            if all((trial & r).bit_count() <= 2*v.bit_count()-3 for v, r in proper):
                circuits.append(group)
    groups = []
    for mask in sorted(set(circuits)):
        hit = [g for g in groups if g & mask]
        for g in hit:
            mask |= g
            groups.remove(g)
        groups.append(mask)
    return sorted(tuple(v for v in range(n) if g & (1<<v)) for g in groups), len(circuits)


def polygon_path(size, cycle):
    links = []
    for a in range(size if cycle else size-1):
        b = (a+1) % size
        links += [(4*a+2, 4*b), (4*a+3, 4*b+1)]
    groups = [tuple(range(4*i, 4*i+4)) for i in range(size)]
    internal = [e for group in groups for e in combinations(group, 2)]
    return groups, internal, links


def assemble(groups, internal, links, directions, expected_circuits=None, frozen_obstruction=False):
    n = sum(map(len, groups))
    owner = {v: i for i, group in enumerate(groups) for v in group}
    outside = {u: v for a, b in links for u, v in ((a, b), (b, a))}
    assert len(outside) == 2*len(links)
    inner = defaultdict(list)
    for u, v in internal:
        assert owner[u] == owner[v]
        inner[u].append(v)
        inner[v].append(u)
    layout = {i: {v: (Q(k+1), Q(-1), Q((k+1)**2))
                  for k, v in enumerate(group)} for i, group in enumerate(groups)}
    profile = {}
    for v in range(n):
        chart = layout[owner[v]]
        ordered = sorted((CORE["GEOMETRY"]["meeting"](chart, v, w)[0], w)
                         for w in inner[v])
        row = [w for _, w in ordered]
        if v in outside:
            assert len(row) == 3
            single = row.pop(-1 if directions[v] > 0 else 0)
            profile[v] = (tuple(row), (single, outside[v]))
        elif len(row) == 4:
            profile[v] = (tuple(row[:2]), tuple(row[2:]))
        else:
            profile[v] = ((row[0],), tuple(row[1:]))

    def ports(signs):
        return [((owner[u], owner[v]), (signs[u], signs[v])) for u, v in links]

    degrees = [sum(v in outside for v in group) for group in groups]
    old = directions.copy()
    chart_change = None
    if min(degrees) == 4:
        root = 0
        if frozen_obstruction:
            assert all(CORE["topological"](range(len(groups)),
                       macro_arcs(ports(old), flip)) is None
                       for flip in product((-1, 1), repeat=len(groups)))
        if sum(directions[v] for v in groups[root] if v in outside) == 0:
            outer = [v for v in groups[root] if v in outside]
            updated, directions, p, v = make_root_unbalanced(layout[root], outer, directions)
            layout[root] = updated
            chart_change = {"parameter": str(p), "flipped_port": v}
    else:
        root = degrees.index(min(degrees))
    centers, flip, exterior, steps = macro_centers(len(groups), ports(directions), root)
    abscissas = {CORE["contact"](*e): t for e, t in zip(links, exterior, strict=True)}
    for i, chart in layout.items():
        local_edges = [e for e in internal if owner[e[0]] == i]
        local = CORE["coordinates"](chart, local_edges)
        scale = Q(1, 2)/(1+max(map(abs, local.values())))
        abscissas.update({e: centers[i]+flip[i]*scale*t for e, t in local.items()})
    assert CORE["separates"](profile, abscissas)
    if expected_circuits is not None:
        found, count = small_clusters(n, CORE["contacts"](profile))
        assert found == sorted(groups) and count == expected_circuits
    lines, record = CORE["close_layout"](profile, abscissas, Q(1, 128))
    assert lines is not None
    return CORE["compact_record"](profile, lines, {}) | {
        "cluster_sizes": list(map(len, groups)), "pinned_rank_levels": record["pinned_ranks"],
        "orientation_flips": steps, "root_degree": degrees[root], "chart_change": chart_change,
        "fixed_signed_centers_impossible": frozen_obstruction,
    }


def main():
    result = {}
    pieces, edges, links = polygon_path(3, True)
    signs = {v: 1-2*(v % 2) for pair in links for v in pair}
    signs[10] *= -1
    signs[11] *= -1
    result["fully_regular_doubled_triangle"] = assemble(
        pieces, edges, links, signs, expected_circuits=3, frozen_obstruction=True)

    rng = Random(210029)
    for size in (2, 5, 9):
        pieces, edges, links = polygon_path(size, False)
        signs = {v: rng.choice((-1, 1)) for pair in links for v in pair}
        result[f"doubled_path_{size}"] = assemble(
            pieces, edges, links, signs, expected_circuits=2 if size == 2 else None)

    pieces = [tuple(range(6)), tuple(range(6, 10))]
    absent = {(0,1), (2,3), (4,5), (0,2)}
    edges = [e for e in combinations(pieces[0], 2) if e not in absent]
    _, count = small_clusters(6, edges)
    assert count > 1
    edges += list(combinations(pieces[1], 2))
    links = [(0, 6), (2, 7)]
    result["multiple_circuits_in_one_cluster"] = assemble(
        pieces, edges, links, {0: 1, 2: -1, 6: -1, 7: 1}, expected_circuits=count+1)
    result["multiple_circuits_in_one_cluster"]["circuits"] = count+1
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

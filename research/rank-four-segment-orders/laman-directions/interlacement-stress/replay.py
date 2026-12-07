"""Construct unit direction-row dependencies from a cycle's interlacement."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import accumulate, combinations, permutations, product
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
CORE = runpy.run_path(str(HERE.parent / "replay.py"))
SHORT = runpy.run_path(str(HERE.parent / "high-connectivity-stress" / "replay.py"))
edge = CORE["contact"]


def signed_interlacement(word):
    positions = defaultdict(list)
    for j, u in enumerate(word):
        positions[u].append(j)
    assert max(map(len, positions.values()), default=0) <= 2
    pairs = {u: row for u, row in positions.items() if len(row) == 2}
    signed = {u: {} for u in pairs}
    for u, v in combinations(pairs, 2):
        a, b = pairs[u]
        c, d = pairs[v]
        value = int(a < c < b < d)-int(c < a < d < b)
        if value:
            signed[u][v], signed[v][u] = value, -value
    return pairs, signed


def components(graph):
    unseen = set(graph)
    while unseen:
        start = min(unseen)
        queue = deque([start])
        unseen.remove(start)
        connected = {start}
        while queue:
            u = queue.popleft()
            adjacent = set(graph[u]) & unseen
            unseen -= adjacent
            connected |= adjacent
            queue.extend(sorted(adjacent))
        yield sorted(connected)


def edge_times(word):
    pairs, signed = signed_interlacement(word)
    jumps = dict.fromkeys(pairs, Q(0))
    advance = 0

    def image(u):
        return sum(sign*jumps[v] for v, sign in signed[u].items())

    for group in components(signed):
        if all(len(signed[v]) == len(group)-1 for v in group):
            return None, group
        center, a, b = next(
            (v, x, y) for v in group for x, y in combinations(sorted(signed[v]), 2)
            if x not in signed[y]
        )
        jumps.update({center: Q(3, 2), a: Q(signed[center][a]), b: Q(signed[center][b])})
        active = {center, a, b}
        while len(active) < len(group):
            u, v = next((w, p) for w in group if w not in active
                        for p in sorted(set(signed[w]) & active))
            if not image(u):
                margin = min(abs(image(w))-abs(jumps[w]) for w in active)
                assert margin > 0
                jumps[v] += min(Q(1), margin)/4
                advance += 1
            active.add(u)
            assert all(abs(image(w)) > abs(jumps[w]) for w in active)

    delta = [Q(0)]*len(word)
    for u, (p, q) in pairs.items():
        delta[p], delta[q] = jumps[u], -jumps[u]
    times = tuple(accumulate(delta))
    assert times[-1] == 0
    for u, (p, q) in pairs.items():
        a, b = sorted((times[p-1], times[p]))
        c, d = sorted((times[q-1], times[q]))
        assert b < c or d < a
        assert times[q]-times[p-1] == image(u)
    return times, advance


def band(values, base):
    lo, hi = min(values), max(values)
    return [base+(t-lo+1)/(hi-lo+2) for t in values]


def cycle_edges(word):
    edges = [edge(u, v) for u, v in zip(word, word[1:]+word[:1], strict=True)]
    assert all(u != v for u, v in edges) and len(set(edges)) == len(edges)
    return edges


def profile_from_words(words):
    rows = defaultdict(list)
    edges = set()
    for word in words:
        power = set(cycle_edges(word))
        assert not edges & power
        edges |= power
        for i, v in enumerate(word):
            rows[v].append((word[i-1], word[(i+1) % len(word)]))
    assert max(map(len, rows.values())) <= 2
    return {u: tuple(rows[u]) for u in sorted(rows)}


def restriction(profile, allowed):
    return {u: tuple(filtered for block in branches
                     if (filtered := tuple(v for v in block if edge(u, v) in allowed)))
            for u, branches in profile.items()}


def pooled(profile, words):
    times = {}
    for i, word in enumerate(words):
        values, _ = edge_times(word)
        local = dict(zip(cycle_edges(word), band(values, 2*i), strict=True))
        assert not set(local) & times.keys()
        times.update(local)
    remaining = set(CORE["contacts"](profile))-times.keys()
    if remaining:
        rest, _ = CORE["static_times"](restriction(profile, remaining))
        times.update(zip(sorted(rest), band([rest[e] for e in sorted(rest)], 2*len(words)),
                         strict=True))
    assert CORE["separates"](profile, times)
    return times


def minimum_proper_cut(profile):
    n = len(profile)
    edges = CORE["contacts"](profile)
    cuts = (set(row) for k in range(2, n-1)
            for row in combinations(sorted(profile), k))
    return min(sum((u in shore) != (v in shore) for u, v in edges) for shore in cuts)


def realize(profile, times, with_lines=False):
    lines, info = CORE["close_layout"](profile, times, Q(1, 64))
    assert lines is not None
    record = CORE["compact_record"](profile, lines, {
        "full_direction_rank": info["pinned_ranks"][0],
        "certified_relations": len(times)-info["pinned_ranks"][0],
    })
    return (record, lines) if with_lines else record


def suppress_complement(profile, cycle):
    left = set(CORE["contacts"](profile))-set(cycle_edges(cycle))
    graph = defaultdict(list)
    for u, v in sorted(left):
        graph[u].append(v)
        graph[v].append(u)
    core = set(profile)-set(cycle)
    terminal = core | {u for u in graph if len(graph[u]) == 1}
    paths, used = [], set()
    for start in sorted(terminal):
        for u in graph[start]:
            if edge(start, u) in used:
                continue
            path = [start, u]
            while u not in terminal:
                last = path[-2]
                u, = set(graph[u])-{last}
                path.append(u)
            assert start != u, "loopless complement required"
            paths.append(tuple(path))
            used.update(edge(a, b) for a, b in zip(path, path[1:]))
    pure = left-used
    return core, paths, pure


def one_cycle_near_quartic(profile, word):
    core, paths, pure = suppress_complement(profile, word)
    selected, _ = edge_times(word)
    times = dict(zip(cycle_edges(word), band(selected, 0), strict=True))
    times.update(dict.fromkeys(pure, Q(3, 2)))
    relations = 1 + sum(1 for _ in SHORT["connected_paths"](sorted(pure)))
    dropped, components_seen = 0, 0
    for component in SHORT["connected_paths"](paths):
        ordinary = {v for path in component for v in (path[0], path[-1]) if v in core}
        links = [path for path in component if path[0] in core and path[-1] in core]
        if ordinary:
            components_seen += 1
            dropped += len(component)-len(links)
            labels, repair = SHORT["compatible_values"](component, profile)
            relations += len(links)-2*len(ordinary)+2-int(repair is not None)
            times.update(labels)
        else:
            assert len(component) == 1
            times.update({edge(u, v): Q(3, 2) for path in component
                          for u, v in zip(path, path[1:])})
    assert relations >= 2
    assert set(times) == set(CORE["contacts"](profile))
    assert CORE["separates"](profile, times)
    return realize(profile, times) | {
        "leaf_paths_dropped_for_count": dropped, "outside_components": components_seen,
        "guaranteed_relations": relations,
    }


def augmented_port_labels(profile, word, pairs):
    values, _ = edge_times(word)
    edges = CORE["contacts"](profile)
    tied = dict(zip(cycle_edges(word), band(values, 0), strict=True))
    selected = set(tied)
    roles = {}
    for u, groups in profile.items():
        touched = [i for i, block in enumerate(groups)
                   if any(edge(u, v) in selected for v in block)]
        if len(touched) == 2:
            continue
        port = sum(map(len, groups)) == 3
        first = next(i for i, b in enumerate(groups) if len(b) == 2) if port else (
            touched[0] if touched else 0)
        if touched:
            assert touched == [first]
        roles[u] = {v: i == first for i, b in enumerate(groups) for v in b}
    parent = {u: u for u in roles}

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v

    def merge(u, v):
        parent[root(u)] = root(v)

    for a, b in pairs:
        merge(a, b)
    mixed = []
    for u, v in sorted(set(edges)-selected):
        a, b = roles[u][v], roles[v][u]
        if not (a or b):
            merge(u, v)
        elif a != b:
            mixed.append((v, u) if a else (u, v))
    comp = {u: root(u) for u in roles}
    signs, _ = CORE["monochrome_free_colors"](set(comp.values()), comp, mixed)
    arcs = [(u, v) for u, v in mixed if signs[u] == signs[v]]
    order = CORE["topological"](roles, arcs)
    assert order is not None
    threshold = {u: signs[u]*(i+2) for i, u in enumerate(order)}
    for u, v in sorted(set(edges)-selected):
        lower, upper = [], []
        for a, b in ((u, v), (v, u)):
            t = threshold[a]
            (upper if roles[a][b] == (t > 0) else lower).append(t)
        if lower and upper:
            assert max(lower) < min(upper)
            value = Q(max(lower)+min(upper), 2)
        elif lower:
            value = Q(max(lower)+1)
        elif upper:
            value = Q(min(upper)-1)
        else:
            raise AssertionError("an edge contributes two threshold bounds")
        tied[u, v] = value
    assert CORE["separates"](profile, tied)
    return tied, signs


def ray_words(directions):
    # For a generic covector of form (-t,1), sample each interval, then
    # quotient by simultaneous negation of all four entries.
    cuts = sorted({y/x for x, y in directions if x})
    assert cuts
    sample = [cuts[0]-1] + [(a+b)/2 for a, b in zip(cuts, cuts[1:])] + [cuts[-1]+1]
    words = set()
    for t in sample:
        raw = tuple(y-t*x > 0 for x, y in directions)
        words.add(min(raw, tuple(not s for s in raw)))
    return words


def port_test(profile, word):
    ports = sorted(u for u, blocks in profile.items() if sum(map(len, blocks)) == 3)
    assert len(ports) == 4
    a, b, c, d = ports
    cuts = {(False, *bits) for bits in ((False, True, True),
                                       (True, False, True), (True, True, False))}
    all_words, observed = set(), []
    checks = 0
    for pairs in (((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c))):
        ts, signs = augmented_port_labels(profile, word, pairs)
        expected = tuple(signs[u] > 0 for u in ports)
        assert all(signs[u] == signs[v] for u, v in pairs)
        report, lines = realize(profile, ts, with_lines=True)
        checks += report["literal_pairs"]
        ds = []
        for u in ports:
            x0, x1 = [sorted(CORE["GEOMETRY"]["meeting"](lines, u, v)[0] for v in group)
                      for group in profile[u]]
            one, two = (x0, x1) if len(x0) == 1 else (x1, x0)
            sign = 1 if one[0] > two[-1] else -1
            assert (sign > 0) == (signs[u] > 0)
            m, _, _ = lines[u]
            ds.append((Q(sign), sign*m))
        w = ray_words(ds)
        assert len(w) == 4
        observed.append(expected)
        all_words |= w
    assert (False,)*4 in all_words or cuts <= all_words
    assert (False,)*4 in all_words or len(all_words) >= 5
    return {"port_words_for_matchings": observed,
            "distinct_projection_words": len(all_words), "literal_pairs": checks}


def projection_word_controls():
    constant = (False,)*4
    all_cuts = {v for v in product((False, True), repeat=4)
                if not v[0] and sum(v) == 2}
    counts = Counter()
    for slots in permutations(range(4)):
        for signs in product((-1, 1), repeat=4):
            words = ray_words(tuple((Q(s), Q(s*t)) for s, t in zip(signs, slots, strict=True)))
            assert len(words) == 4
            if constant in words:
                counts["open_halfplane"] += 1
            else:
                assert len(words & all_cuts) == 2
                counts["enclosing_origin"] += 1
    assert sum(counts.values()) == 384
    return dict(counts)


def matching_words(n):
    frozen = [-1]*(2*n)
    def walk(label):
        if label == n:
            yield tuple(frozen)
            return
        a = frozen.index(-1)
        frozen[a] = label
        for b in range(a+1, len(frozen)):
            if frozen[b] == -1:
                frozen[b] = label
                yield from walk(label+1)
                frozen[b] = -1
        frozen[a] = -1
    return walk(0)


def main():
    histogram = {}
    for n in range(1, 7):
        summary = Counter()
        for word in matching_words(n):
            t, info = edge_times(word)
            summary["pass" if t is not None else "clique_component"] += 1
            if t is not None:
                summary["perturbed_extensions"] += info
        histogram[n] = dict(summary)
    pattern = (0,3,1,4,0,5,2,6,1,7,2,8)
    p, q = (3,5,6), (4,7,8)
    quartic = profile_from_words((pattern, p, q))
    assert minimum_proper_cut(quartic) == 6
    full = realize(quartic, pooled(quartic, (pattern, p, q)))
    edges = set(CORE["contacts"](quartic))
    reduced = restriction(quartic, edges-{edge(p[0],p[1])})
    assert minimum_proper_cut(reduced) >= 5
    near = realize(reduced, pooled(reduced, (pattern, q)))
    near_single = one_cycle_near_quartic(reduced, pattern)

    small_circuit = restriction(quartic, edges-{edge(p[0],p[1]), edge(q[0],q[1])})
    assert len(CORE["contacts"](small_circuit)) == 2*len(small_circuit)-2
    interface = port_test(small_circuit, pattern)
    triangle = {0: ((1,2),(3,)), 1: ((0,2),(3,)),
                2: ((0,1),(3,)), 3: ((0,),(1,2))}
    mixed_words = port_test(triangle, (0,1,2))
    assert mixed_words["distinct_projection_words"] == 5

    tap = {}
    for n in (5, 7, 9):
        profile, order = SHORT["barrier_profile"](n)
        outer_edge = edge(0, next(v for v in profile[0][0]))
        keep = set(CORE["contacts"](profile))-{outer_edge}
        profile = restriction(profile, keep)
        tap[n] = one_cycle_near_quartic(profile, order)

    # The one-cycle drawing theorem is an independent positive control
    # for a word whose interlacement graph is a clique.
    obstruction = profile_from_words(((0,2,1,3,0,4,1,5),))
    t, clique = edge_times((0,2,1,3,0,4,1,5))
    assert t is None and clique == [0,1]
    circle = runpy.run_path(str(HERE.parents[1] / "single-block-cycle" / "circular-offset-replay.py"))
    circle_lines, info = circle["circular_layout"](obstruction)
    control = CORE["compact_record"](obstruction, circle_lines, {})
    return {"chord_diagrams": histogram, "high_cut_quartic": full,
            "near_quartic_two_cycles": near, "near_quartic_one_cycle": near_single,
            "two_circuit_cut_port_control": interface, "broken_tap_ring": tap,
            "nonconstant_port_control": mixed_words,
            "projection_word_controls": projection_word_controls(),
            "unit_stress_only_negative": control | {"clique": clique}}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))

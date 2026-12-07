"""Construct at most nine scalar values for a rank-four block profile."""

from collections import defaultdict


def edge_key(u, v):
    return min(u, v), max(u, v)


def root(parent, v):
    while parent[v] != v:
        v = parent[v]
    return v


def directed_runs(arcs):
    outgoing, indegree = defaultdict(list), defaultdict(int)
    left = set(arcs)
    for u, v in arcs:
        outgoing[u].append(v)
        indegree[v] += 1

    def follow(edge):
        tails = []
        while edge in left:
            left.remove(edge)
            u, v = edge
            tails.append(u)
            if indegree[v] != 1 or len(outgoing[v]) != 1:
                break
            edge = v, outgoing[v][0]
        return tails

    for edge in sorted(arcs):
        u, _ = edge
        if indegree[u] != 1 or len(outgoing[u]) != 1:
            yield False, follow(edge)
    while left:
        yield True, follow(min(left))


def forest_breaks(runs, component):
    names = set(component.values())
    parent = dict(zip(sorted(names), sorted(names), strict=True))
    comparisons = defaultdict(list)

    def take(word, start):
        for i in (start, start+1):
            first, second = word[i:i+2]
            a, b = root(parent, first), root(parent, second)
            if a != b:
                parent[a] = b
                comparisons[first].append(second)
                comparisons[second].append(first)
                return i
        raise AssertionError("three remaining occurrences belong to one path")

    count_cycles = 0
    for cyclic, run in runs:
        word = [component[v] for v in run]
        i = 0
        if cyclic:
            assert len(word) >= 3
            count_cycles += 1
            q = take(word, 0)
            word = word[q:]+word[:q]
            i = 2
        while len(word)-i >= 3:
            i = take(word, i)+2

    signs = {}
    for start in sorted(names):
        if start in signs:
            continue
        signs[start] = 1
        visit = [start]
        while visit:
            v = visit.pop()
            for w in comparisons[v]:
                if w not in signs:
                    signs[w] = -signs[v]
                    visit.append(w)
                else:
                    assert signs[w] == -signs[v]
    return {v: signs[c] for v, c in component.items()}, count_cycles


def nine_levels(profile, topological):
    edges = sorted({edge_key(u, v) for u, groups in profile.items()
                    for group in groups for v in group})
    roles = {v: {w: k for k, group in enumerate(groups) for w in group}
             for v, groups in profile.items() if len(groups) == 2}
    first = dict.fromkeys(roles, 0)
    fixed_edges = [(u, v) for u, v in edges if u in roles and v in roles]
    neighbors = defaultdict(list)
    for u, v in fixed_edges:
        neighbors[u].append(v)
        neighbors[v].append(u)

    def toward_zero(u, v):
        return roles[u][v] == first[u]

    flips = 0
    while True:
        choice = next((u for u in roles
                       if 2*sum(toward_zero(u, v) != toward_zero(v, u)
                                for v in neighbors[u]) > len(neighbors[u])), None)
        if choice is None:
            break
        first[choice] ^= 1
        flips += 1
    assert flips <= len(fixed_edges)

    parent = dict(zip(roles, roles, strict=True))
    arcs = []
    for u, v in fixed_edges:
        a, b = toward_zero(u, v), toward_zero(v, u)
        if not a and not b:
            parent[root(parent, u)] = root(parent, v)
        elif a != b:
            arcs.append((v, u) if a else (u, v))
    component = {v: root(parent, v) for v in roles}
    tails = defaultdict(int)
    for u, _ in arcs:
        tails[component[u]] += 1
    assert all(x <= 2 for x in tails.values())
    signs, count_cycles = forest_breaks(directed_runs(arcs), component)
    same = [(u, v) for u, v in arcs if signs[u] == signs[v]]
    order = topological(roles, same)
    assert order is not None
    ranks = dict.fromkeys(roles, 1)
    successors = defaultdict(list)
    for u, v in same:
        successors[u].append(v)
    for u in order:
        for v in successors[u]:
            ranks[v] = max(ranks[v], ranks[u]+1)
    peak = max(ranks.values(), default=0)
    assert peak <= 4

    values = {}
    for u, v in edges:
        tails = [a for a, b in ((u, v), (v, u)) if a in roles and not toward_zero(a, b)]
        if not tails:
            x = 0
        elif len(tails) == 2:
            x = 9*signs[tails[0]]
        elif u in roles and v in roles:
            src = tails[0]
            x = (2*ranks[src]+1)*signs[src]
        else:
            x = 9*signs[tails[0]]
        values[u, v] = x
    return values, {"flips": flips, "same_sign_height": peak, "directed_cycles": count_cycles}

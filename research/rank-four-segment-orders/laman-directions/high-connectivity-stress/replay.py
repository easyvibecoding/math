"""Exact independent relation pooling for a marked short induced cycle."""

from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, count
import json
from pathlib import Path
from random import Random
import runpy


CORE = runpy.run_path(str(Path(__file__).resolve().parents[1] / "replay.py"))
edge = CORE["contact"]


def cycle_edges(order):
    return {edge(u, v) for u, v in zip(order, order[1:]+order[:1], strict=True)}


def check_cuts(n, edges):
    neighbors = [sum(1<<w for w in range(n) if edge(v, w) in edges) for v in range(n)]
    full = (1<<n)-1
    for group in range(1, 1<<(n-1)):
        if 2 <= group.bit_count() <= n-2:
            assert sum((neighbors[v] & (full^group)).bit_count()
                       for v in range(n) if group & (1<<v)) >= 6


def connected_paths(paths):
    adjacent = defaultdict(list)
    for i, path in enumerate(paths):
        adjacent[path[0]].append(i)
        adjacent[path[-1]].append(i)
    left = set(adjacent)
    while left:
        start = min(left)
        active = [start]
        component = set()
        left.remove(start)
        while active:
            v = active.pop()
            for i in adjacent[v]:
                component.add(i)
                for w in (paths[i][0], paths[i][-1]):
                    if w in left:
                        left.remove(w)
                        active.append(w)
        yield [paths[i] for i in sorted(component)]


def named_roles(paths, profile, retained):
    role = {v: {} for v in retained}
    port = {v: {w: i for i, block in enumerate(profile[v]) for w in block}
            for v in retained}
    for i, path in enumerate(paths):
        for v, w in ((path[0], path[1]), (path[-1], path[-2])):
            if v in role:
                role[v][i] = port[v][w]
    return role


def parallel_naming(paths, roles):
    bundles = defaultdict(list)
    for i, path in enumerate(paths):
        u, v = path[0], path[-1]
        if u in roles and v in roles:
            bundles[edge(u, v)].append(i)
    constraints = defaultdict(list)
    for (u, v), marks in bundles.items():
        if len(marks) == 1:
            continue
        allowed = []
        for reflected in (0, 1):
            mixed = {(roles[u][e], roles[v][e]^reflected) for e in marks
                     if roles[u][e] != roles[v][e]^reflected}
            if len(mixed) < 2:
                allowed.append(reflected)
        if not allowed:
            return None, marks
        if len(allowed) == 1:
            constraints[u].append((v, allowed[0], marks))
            constraints[v].append((u, allowed[0], marks))
    parity = {}
    for start in sorted(roles):
        if start in parity:
            continue
        parity[start] = 0
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v, flip, marks in constraints[u]:
                value = parity[u]^flip
                if v in parity and parity[v] != value:
                    return None, marks
                if v not in parity:
                    parity[v] = value
                    queue.append(v)
    return parity, None


def compatible_values(paths, profile):
    retained = {v for path in paths for v in (path[0], path[-1])}
    roles = named_roles(paths, profile, retained)
    parity, bad = parallel_naming(paths, roles)
    repair = None
    if bad:
        i = next(i for i in bad if len(paths[i]) > 2)
        u, repair = paths[i][:2]
        paths = paths[:i]+[(u, repair), paths[i][1:]]+paths[i+1:]
        roles = named_roles(paths, profile, retained)
        parity, bad = parallel_naming(paths, roles)
        assert bad is None
    parent = dict.fromkeys(retained)

    def root(v):
        while parent[v] is not None:
            v = parent[v]
        return v

    mixed = []
    for i, path in enumerate(paths):
        u, v = path[0], path[-1]
        if u not in roles or v not in roles:
            continue
        a, b = roles[u][i]^parity[u], roles[v][i]^parity[v]
        if a and b and root(u) != root(v):
            parent[root(u)] = root(v)
        if a != b:
            mixed.append((u, v) if a else (v, u))
    assert all((v, u) not in mixed for u, v in mixed)
    comp = {v: root(v) for v in roles}
    signs, _ = CORE["monochrome_free_colors"](set(comp.values()), comp, mixed)
    order = CORE["topological"](retained, [(u, v) for u, v in mixed if signs[u] == signs[v]])
    assert order is not None
    thresholds = {v: signs[v]*(i+1) for i, v in enumerate(order)}
    values = []
    for i, path in enumerate(paths):
        lower, upper = [], []
        for v in (path[0], path[-1]):
            if v in roles:
                t = thresholds[v]
                group_t = not (roles[v][i]^parity[v])
                limits = upper if group_t == (t > 0) else lower
                limits.append(t)
        if lower and upper:
            assert max(lower) < min(upper)
            values.append(Q(max(lower)+min(upper), 2))
        elif lower:
            values.append(Q(max(lower)+1))
        elif upper:
            values.append(Q(min(upper)-1))
        else:
            values.append(Q(0))
    a, b = min(values), max(values)
    out = {edge(u, v): 1+(x-a+1)/(b-a+2)
           for path, x in zip(paths, values, strict=True) for u, v in zip(path, path[1:])}
    return out, repair


def suppress_complement(n, complement, removed):
    adjacency = defaultdict(list)
    for u, v in sorted(complement):
        adjacency[u].append(v)
        adjacency[v].append(u)
    paths, used = [], set()
    for u in range(n):
        if u in removed:
            continue
        for w in adjacency[u]:
            walk = [u, w]
            while w in removed:
                previous = walk[-2]
                used.add(w)
                w = next(v for v in adjacency[w] if v != previous)
                walk.append(w)
            assert u != w, "suppression produced a loop"
            if u < w:
                paths.append(tuple(walk))
    pure = {e for e in complement if set(e) <= removed-used}
    return paths, pure, sum(1 for _ in connected_paths(sorted(pure)))


def pool(profile, order, expected_rank_fail=False, exhaustive_cuts=False):
    n = len(profile)
    all_edges = set(CORE["contacts"](profile))
    cycle = cycle_edges(order)
    removed = set(order)
    assert cycle <= all_edges
    assert all(len(blocks) == 2 and all(len(block) == 2 for block in blocks)
               for blocks in profile.values())
    paths, pure, cycles = suppress_complement(n, all_edges-cycle, removed)
    if exhaustive_cuts:
        check_cuts(n, all_edges)
    repairs, components = [], 0
    coords = dict.fromkeys(cycle, Q(0)) | dict.fromkeys(pure, Q(3, 2))
    for component in connected_paths(paths):
        labels, repair = compatible_values(component, profile)
        coords.update(labels)
        components += 1
        if repair is not None:
            repairs.append(repair)
    assert set(coords) == all_edges and CORE["separates"](profile, coords)
    bound = 1+2*components-len(repairs)+cycles
    lines, info = CORE["close_layout"](profile, coords, Q(1, 128))
    report = {"supports": n, "cycle_length": len(order), "components": components+cycles,
              "kept_supports": repairs, "lower_bound_on_relations": bound}
    if expected_rank_fail:
        assert lines is None and info == {"supports": tuple(range(n)), "pinned_rank": 2*n-2}
        return report | {"pinned_rank": info["pinned_rank"]}
    assert bound >= 3 and lines is not None and info["pinned_ranks"][0] <= 2*n-3
    return report | {"pinned_rank": info["pinned_ranks"][0]} | CORE["compact_record"](
        profile, lines, {})


def marked_cycle_profile(n, edges, order, rng):
    profile = CORE["example_profile"](range(n), edges, rng)
    cycle = cycle_edges(order)
    for v in order:
        row = [w for part in profile[v] for w in part]
        profile[v] = (tuple(w for w in row if edge(v,w) in cycle),
                      tuple(w for w in row if edge(v,w) not in cycle))
    return profile


def alternating_components():
    order = (6, 9, 7, 10, 8, 11)
    edges = cycle_edges(order)
    profile = {}
    for offset in (0, 3):
        for j in range(3):
            v, w = offset+j, offset+(j+1)%3
            p = 6+offset+j
            edges.update((edge(v,w), edge(v,p), edge(p,w)))
            previous, last = offset+(j-1)%3, 6+offset+(j-1)%3
            if j == 0:
                profile[v] = ((previous, p), (last, w))
            else:
                profile[v] = ((previous, w), (last, p))
    for j, v in enumerate(order):
        near = tuple(u for u in range(6) if edge(u,v) in edges)
        profile[v] = ((order[j-1], order[(j+1)%6]), near)
    return pool(profile, order, exhaustive_cuts=True)


def barrier_profile(r):
    order = tuple(r+2*((2*i)%r)+b for b in (0, 1) for i in range(r))
    profile = {}
    for i in range(r):
        a, b = r+2*((i-1)%r), r+2*i
        profile[i] = ((a, b+1), (a+1, b)) if i == 0 else ((a, b), (a+1, b+1))
    for j, v in enumerate(order):
        i = (v-r)//2
        profile[v] = ((order[j-1], order[(j+1)%len(order)]), (i, (i+1)%r))
    return profile, order


def tied_cycle_barrier(r):
    profile, order = barrier_profile(r)
    edges = set(CORE["contacts"](profile))
    assert all(not {edge(a,b),edge(b,c),edge(a,c)} <= edges
               for a,b,c in combinations(range(3*r),3))
    return pool(profile, order, expected_rank_fail=True, exhaustive_cuts=(r == 5))


def mix_lines(a, b, step):
    return tuple((1-step)*u+step*v for u, v in zip(a, b, strict=True))


def extend_barrier(r, previous):
    profile, _ = barrier_profile(r+2)
    _, order = barrier_profile(r)
    fixed = {v if v < r else v+2: line for v, line in previous.items()}
    shifted = tuple(v+2 for v in order)
    next_neighbor = dict(zip(shifted, shifted[1:]+shifted[:1], strict=True))
    prototype = fixed | {r: fixed[r-1], r+1: fixed[r-1]}
    inserted = {}
    for new, old in ((r, r-2), (r+1, r-1)):
        for superscript in (0, 1):
            parent = r+2+2*old+superscript
            copy = r+2+2*new+superscript
            inserted[copy] = parent, next_neighbor[parent]
    edges = CORE["contacts"](profile)
    for exponent in count(1):
        step = Q(1, 2**exponent)
        options = {v: mix_lines(fixed[a], fixed[b], step)
                   for v, (a, b) in inserted.items()}
        trial = prototype | options
        labels = CORE["coordinates"](trial, edges)
        if labels is not None and CORE["separates"](profile, labels):
            break

    target = dict(fixed)
    for v in sorted(set(trial)-fixed.keys()):
        for i in count(1):
            pick = (Q(i), Q(-1), Q(i*i))
            if CORE["GEOMETRY"]["generic"](target | {v: pick}):
                target[v] = pick
                break
    for bits in count(1):
        step = Q(1, 2**bits)
        generic = {v: mix_lines(trial[v], target[v], step) for v in target}
        labels = CORE["coordinates"](generic, edges)
        if (labels is not None and CORE["separates"](profile, labels)
                and CORE["GEOMETRY"]["generic"](generic)):
            assert all(generic[v] == line for v, line in fixed.items())
            return generic, {"copy_halvings": exponent, "regularization_halvings": bits,
                             "retained_support_lines": len(previous)}


def untied_barrier_family():
    base = ((-897,5065),(4082,5159),(6372,-5080),(9670,-2100),(177,-4315),
            (7789,-11896),(-2424,-2477),(-7761,5940),(-5643,-7160),(-10539,7042),
            (9070,-4124),(-4704,1765),(-6422,-4020),(-3390,-2065),(-8178,-7367))
    lines = {v: (Q(s), Q(-1), Q(b)) for v, (s,b) in enumerate(base)}
    assert CORE["GEOMETRY"]["generic"](lines)
    out = {}
    record = {}
    for r in range(5, 14, 2):
        profile, ring = barrier_profile(r)
        labels = CORE["coordinates"](lines, CORE["contacts"](profile))
        assert CORE["separates"](profile, labels)
        assert len({labels[e] for e in cycle_edges(ring)}) > 1
        out[r] = CORE["compact_record"](profile, lines, record)
        if r+2 <= 13:
            lines, record = extend_barrier(r, lines)
    return out


def direct_ring(r, step, twist=True):
    order = tuple(r+(step*i)%r for i in range(r))
    assert len(set(order)) == r
    profile = {}
    for i in range(r):
        p, q = (i-1)%r, (i+1)%r
        a, b = r+p, r+i
        profile[i] = ((p,b),(a,q)) if twist and i == 0 else ((p,q),(a,b))
    for j,v in enumerate(order):
        i = v-r
        profile[v] = ((order[j-1],order[(j+1)%r]),(i,(i+1)%r))
    return profile, order


def reject_tie(profile, order, also_tied=()):
    fixed = cycle_edges(order) | set(also_tied)
    times, _ = CORE["static_times"](profile, fixed)
    assert times is not None and all(times[e] == 0 for e in fixed)
    assert CORE["separates"](profile, times)
    rank, failure = CORE["kernel_partition"](sorted(profile), times)
    assert rank is None and failure == {"supports":tuple(sorted(profile)),
                                         "pinned_rank":2*len(profile)-2}
    return failure["pinned_rank"]


def loopless_tie_boundary():
    report = {}
    for r,step in ((4,1),(5,2),(7,3)):
        profile, order = direct_ring(r,step)
        reject_positive = reject_tie(profile,order)
        reject_zero = reject_tie(profile,order,((0,1),))
        assert reject_positive == reject_zero
        report[r] = {"untouched_outer_cycle":list(order),"pinned_rank_after_tie":reject_zero,
                     "zero_direct_contact_checked":True}
    coefficients = ((-12698,-5093),(-14432,-1634),(-7642,-6520),
                    (7422,4511),(3967,511),(6865,-5664),(-569,13198),
                    (-40,-428),(5064,5753),(1107,-8088))
    profile,order = direct_ring(5,2)
    lines = {v:(Q(m),Q(-1),Q(b)) for v,(m,b) in enumerate(coefficients)}
    check_cuts(len(profile), set(CORE["contacts"](profile)))
    assert CORE["GEOMETRY"]["generic"](lines)
    assert CORE["GEOMETRY"]["orders_valid"](profile,lines)
    report[5]["untied"] = CORE["compact_record"](profile,lines,{})
    positive, positive_order = direct_ring(5,2,twist=False)
    tied = pool(positive,positive_order,exhaustive_cuts=True)

    # One direct link plus three subdivided parallel links on five supports.
    order = (2,3,4)
    rows = {v:((order[i-1],order[(i+1)%3]),(0,1)) for i,v in enumerate(order)}
    catalogue = runpy.run_path(str(Path(__file__).resolve().parents[2]/"five_lines.py"))
    witnesses = catalogue["labelled_catalogue"](catalogue["rational_catalogue"](5))
    compatible = 0
    for m,b in witnesses.values():
        lines = {v:(Q(m[v]),Q(-1),Q(b[v])) for v in range(5)}
        if not CORE["GEOMETRY"]["orders_valid"](rows,lines):
            continue
        value = CORE["coordinates"](lines,list(combinations(range(5),2)))
        chosen = []
        for v in (0,1):
            marks = sorted((u for u in range(5) if u != v), key=lambda u:value[edge(u,v)])
            first = marks[:2]
            pair = first if 1-v in first else marks[2:]
            chosen.append(next(u for u in pair if u != 1-v))
        assert chosen[0] == chosen[1]
        compatible += 1
    assert compatible == 480
    different = rows | {0:((1,2),(3,4)), 1:((0,3),(2,4))}
    failure = reject_tie(different,order,((0,1),))
    return {"mixed_direct_doubles":report,"compatible_double_cycle":tied,
            "four_parallel":{"pinned_rank_after_tie":failure,"profile":different,
                 "same_order_catalogue_witnesses":compatible,
                 "full_five_line_catalogue":len(witnesses)}}


def main():
    rng = Random(602613)
    out = {}
    for side in (4, 5, 7):
        order = (0, 1, 1+side, side)
        profile = marked_cycle_profile(side**2, CORE["torus"](side), order, rng)
        out[f"torus_{side}"] = pool(profile, order)
    order = (0, 1, 2, 6, 5, 4)
    profile = marked_cycle_profile(16, CORE["torus"](4), order, rng)
    out["square_torus_cycle_with_chord"] = pool(profile, order, exhaustive_cuts=True)
    out["two_repaired_components"] = alternating_components()
    out["tied_cycle_barriers"] = {r: tied_cycle_barrier(r) for r in (5, 7, 11)}
    out["untied_cycle_realizations"] = untied_barrier_family()
    out["loopless_tie_boundary"] = loopless_tie_boundary()
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

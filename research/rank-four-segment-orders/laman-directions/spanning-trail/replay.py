"""Exact replay of the mixed shortcut and the squared-path alternative."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import runpy


HERE = Path(__file__).resolve().parent
RANK4 = HERE.parents[1]
CIRCUITS = runpy.run_path(str(HERE.parent / "circuit-construction" / "replay.py"))
SQUARES = runpy.run_path(str(RANK4 / "single-block-cycle" / "cycle-square-classification.py"))
SMALL = runpy.run_path(str(RANK4 / "three-contact-cuts" / "glue.py"))
PATHS = runpy.run_path(str(RANK4 / "single-block-cycle" / "circular-offset-replay.py"))
CORE = CIRCUITS["CORE"]
GEO = CORE["GEOMETRY"]
edge = CORE["contact"]
get_edges = CORE["contacts"]


def occurrences(profile):
    roles = {(v, u): (v, i) for v, parts in profile.items()
             for i, row in enumerate(parts) for u in row}
    graph = defaultdict(list)
    for (v, u), a in roles.items():
        graph[a].append(roles[u, v])
    if not graph:
        return [], []
    unseen = set(graph)
    paths, cycles = [], []
    while unseen:
        ends = sorted(u for u in unseen if len(graph[u]) == 1)
        start = ends[0] if ends else min(unseen)
        row = [start]
        for u in row:
            following = sorted(v for v in graph[u] if v in unseen and v not in row)
            if following:
                row.append(following[0])
        unseen.difference_update(row)
        target = paths if ends else cycles
        target.append(tuple(v for v, _ in row))
    return paths, cycles


def shortcut(profile, v, pair):
    a, b = pair
    c, = set(sum(profile[v], ()))-{a, b}
    assert len(sum(profile[v], ())) == 3 and edge(a, b) not in get_edges(profile)
    changed = {u: row for u, row in profile.items() if u != v}
    for u, substitute in ((a, b), (b, a), (c, None)):
        changed[u] = CIRCUITS["remove_contact"](profile[u], v, substitute)
    assert len(get_edges(changed)) == len(get_edges(profile))-2
    return changed, (v, a, b, c)


def evaluate_fan(profile):
    """Return the exact sequence of sufficient reductions or the cycle square."""
    original = set(get_edges(profile))
    paths, cycles = occurrences(profile)
    assert len(paths) == len(cycles) == 1 and set(cycles[0]) == set(profile)
    assert len(profile) >= 7
    full_path, = paths
    far = full_path[-1]
    current, history = profile, []
    path = full_path

    def mixed(path, current):
        u, c = path[:2]
        cycle_ends = sorted(set(sum(current[u], ()))-{c})
        edges = set(get_edges(current))
        pair = next(((a,c) for a in cycle_ends if edge(a,c) not in edges), None)
        return pair, cycle_ends

    def advance(pair):
        nonlocal current, path
        updated, indices = shortcut(current, path[0], pair)
        history.append((current, updated, indices))
        current = updated
        path = path[1:]

    def finish_triangle(shore, b):
        x = path[0]
        core = set(current) & shore
        assert core == {b,x,far}
        assert all(edge(a,c) in get_edges(current) for a,c in combinations(core,2))
        assert all(sum(edge(a,c) in original for a in shore) <= 2 for c in profile if c not in shore)
        first, ends = mixed(path, current)
        if first is not None:
            advance(first)
            return "mixed", current, history
        Z, = set(sum(current[x], ()))-core
        assert path == (x,far) and set(ends) == {b,Z}
        advance(tuple(ends))
        return "collapsed_cycle", current, history

    first, (a, b) = mixed(path, current)
    if first is not None:
        advance(first)
        return "mixed", current, history
    u, c = path[:2]
    assert edge(a,b) not in original
    advance((a,b))
    if far == c:
        return "collapsed_cycle", current, history
    if far in (a,b):
        return finish_triangle({u,c,a,b}, b if a == far else a)
    first, _ = mixed(path, current)
    if first is not None:
        advance(first)
        return "mixed", current, history
    t2 = path[1]
    assert t2 in (a,b)
    side_support = b if t2 == a else a
    prefix = [u,c,t2]

    while True:
        S = set(prefix) | {side_support}
        internal = {e for e in original if set(e) <= S}
        predicted = {edge(a,b) for i,a in enumerate(prefix) for b in prefix[i+1:i+3]}
        predicted |= {edge(side_support,prefix[0]), edge(side_support,prefix[1])}
        assert internal == predicted
        assert full_path[:len(prefix)-1] == tuple(prefix[:-1])
        assert path[0] == prefix[-2] and far not in S
        if len(S) == len(profile)-2:
            Z, = set(profile)-S-{far}
            order = (*prefix,Z,far,side_support)
            square = {edge(v, order[(i+d) % len(order)])
                      for i,v in enumerate(order) for d in (1,2)}
            absent = edge(prefix[0],far)
            assert original == square-{absent}
            return "square_minus_far", (order, absent), history

        step, ends = mixed(path, current)
        if step is not None:
            advance(step)
            return "mixed", current, history
        z, = set(sum(profile[path[0]], ()))-S
        assert path[1] == prefix[-1] and set(ends) == {side_support,z}
        assert edge(side_support,z) not in original
        assert edge(prefix[-1],z) in original
        advance(tuple(ends))
        prefix.append(z)
        if z == far:
            return finish_triangle(set(prefix) | {side_support}, side_support)


def normalized(blocks):
    return sorted(tuple(sorted(row)) for row in blocks)


def draw_square(profile, order, missing):
    completed = dict(profile)
    u, v = missing
    for a,b in ((u,v),(v,u)):
        completed[a] = tuple((*r,b) if len(r) == 1 else r for r in completed[a])
    reference = {name: SQUARES["profile"](order,dict.fromkeys(order,name))
                 for name in "NSX"}
    kinds = {v: next(name for name, rows in reference.items()
                     if normalized(rows[v]) == normalized(completed[v]))
             for v in order}
    counts = Counter()
    lines = SQUARES["construct_deleted"](order, kinds, frozenset(missing), counts)
    assert GEO["orders_valid"](profile, lines)
    return lines, {"completion": "".join(kinds[v] for v in order),
                   "referenced_construction": dict(counts)}


def verify_layout(profile, shore=None):
    if shore is not None:
        return split_layout(profile, shore)
    route, target, history = evaluate_fan(profile)
    if route in ("mixed", "collapsed_cycle"):
        paths, cycles = occurrences(target)
        assert (len(paths),len(cycles)) == ((1,0) if route == "mixed" else (0,1))
        lines, slots = PATHS["circular_layout"](target)
        for before, after, (v,a,b,c) in reversed(history):
            old = lines
            lines, _ = CIRCUITS["insert"](before, after, lines, v, a, b, c)
            assert all(lines[x] == row for x, row in old.items())
            lines, _ = CIRCUITS["compact"](before, lines)
        details = {"terminal_path_slots": slots}
    else:
        order, missing = target
        lines, details = draw_square(profile, order, missing)
        details["near_cycle"] = list(order)
        details["missing_far_contact"] = list(missing)
    assert GEO["generic"](lines) and GEO["orders_valid"](profile, lines)
    return CORE["compact_record"](profile, lines, details | {
        "route": route,
        "same_block_shortcuts": len(history) - int(route == "mixed"),
        "shortcut_steps": [list(step) for _,_,step in history],
    })


def cyclic_edges(order):
    return {edge(v,order[(i+1)%len(order)]) for i,v in enumerate(order)}


def trail_profile(n, P, edges):
    path_edges = {edge(u,v) for u,v in zip(P,P[1:])}
    assert path_edges <= edges
    graph = CIRCUITS["adjacency"](range(n), edges-path_edges)
    assert all(row and len(row)%2 == 0 for row in graph.values())
    stack, rev = [P[0]], []
    while stack:
        u = stack[-1]
        if graph[u]:
            v = min(graph[u])
            graph[u].remove(v)
            graph[v].remove(u)
            stack.append(v)
        else:
            rev.append(stack.pop())
    if any(graph.values()):
        return None
    C = rev[::-1][:-1]
    rows = defaultdict(list)
    for j,v in enumerate(C):
        rows[v].append((C[j-1],C[(j+1)%len(C)]))
    for j,v in enumerate(P):
        rows[v].append(P[max(0,j-1):j]+P[j+1:j+2])
    profile = {v: tuple(rows[v]) for v in sorted(rows)}
    assert set(get_edges(profile)) == edges
    return profile


def cut_bound(profile, minimum=5):
    vertices = sorted(profile)
    edges = get_edges(profile)
    # This exhaustive check is used only for the bounded audit cases.
    for k in range(2, (len(profile)//2)+1):
        for group in combinations(vertices,k):
            S = set(group)
            count = sum((u in S) != (v in S) for u,v in edges)
            if count < minimum:
                return False
    return True


def square_examples():
    result = {}
    for n in (7, 8, 10, 13, 19, 31):
        order = tuple(range(n))
        square = cyclic_edges(order) | {edge(u,(u+2)%n) for u in order}
        edges = square-{(0,n-2)}
        for skip_after in (None, min(4, n-6), 0):
            P = order[:-1] if skip_after is None else order[:skip_after+1]+order[skip_after+2:-1]
            profile = trail_profile(n, P, edges)
            assert profile is not None
            if n <= 13:
                assert cut_bound(profile)
            report = verify_layout(profile)
            if skip_after is None:
                assert report["route"] == "square_minus_far"
            else:
                assert report["route"] == "mixed"
            result[f"{n}-{skip_after}"] = report
    return result


def nonsquare_examples():
    rng = Random(248059)
    result = {}
    for n in (8,10,12,14):
        closed = cyclic_edges((0,1,2)) | cyclic_edges((0,*range(3,n)))
        found = None
        for _ in range(1000):
            tail = list(range(1,n))
            rng.shuffle(tail)
            P = tuple(tail)
            edges = closed | {edge(u,v) for u,v in zip(P,P[1:])}
            if len(edges) != 2*n-1:
                continue
            profile = trail_profile(n, P, edges)
            if profile is None or not cut_bound(profile):
                continue
            # For n >= 7, a square minus a far edge has n-1 triangles.
            triangles = sum(all(edge(a,b) in edges for a,b in combinations(S,2))
                            for S in combinations(range(n),3))
            if triangles != n-1:
                found = profile
                break
        assert found is not None
        report = verify_layout(found)
        assert report["route"] == "mixed"
        result[n] = report
    return result


def restricted_profile(profile, shore):
    return {v: tuple(new for row in profile[v]
                     if (new := tuple(u for u in row if u in shore))) or ((),)
            for v in sorted(shore)}


def exterior_window(profile, lines, u, foreign):
    blocks = profile[u]
    axis = CIRCUITS["axis"](lines[u])
    data = [sorted(GEO["meeting"](lines,u,v)[axis] for v in row if v in lines)
            for row in blocks]
    if data[0] and data[1]:
        if max(data[0]) < min(data[1]):
            separator, lower = (max(data[0])+min(data[1]))/2, 0
        else:
            assert max(data[1]) < min(data[0])
            separator, lower = (max(data[1])+min(data[0]))/2, 1
    elif data[0]:
        separator, lower = max(data[0])+1, 0
    elif data[1]:
        separator, lower = max(data[1])+1, 1
    else:
        separator, lower = Q(0), 0
    return (None,separator) if foreign in blocks[lower] else (separator,None)


def line_chart(line):
    a,b,c = line
    return ((Q(0),-c/b),(Q(1),-a/b)) if b else ((-c/a,Q(0)),(Q(0),Q(1)))


def split_layout(profile, shore):
    opposite = set(profile)-set(shore)
    left_profile = restricted_profile(profile, shore)
    right_profile = restricted_profile(profile, opposite)
    assert not occurrences(left_profile)[1] and not occurrences(right_profile)[1]
    left, _ = PATHS["circular_layout"](left_profile)
    right, _ = PATHS["circular_layout"](right_profile)
    contacts = []
    for u, v in get_edges(profile):
        if (u in shore) == (v in shore):
            continue
        if v in shore:
            u, v = v, u
        contacts.append((u,v,exterior_window(profile,left,u,v),
                         exterior_window(profile,right,v,u)))
    assert len(contacts) in (2,3)
    drawing = SMALL["match_open_windows"](
        {v:line_chart(row) for v,row in left.items()},
        {v:line_chart(row) for v,row in right.items()}, contacts)
    lines = {v:GEO["through"](p, SMALL["add"](p,d)) for v,(p,d) in drawing.items()}
    assert GEO["generic"](lines) and GEO["orders_valid"](profile,lines)
    return CORE["compact_record"](profile, lines, {"cut_size":len(contacts),
                                                  "route":"contact_cut"})


def cut_examples():
    results = {}
    for size in (2,3):
        if size == 2:
            # A marked triangle turns into an open path on the first K5.
            first = set(combinations(range(5),2))-{(0,2)}
            second = set(combinations(range(5,10),2))
            P = (0,1,2)
        else:
            first = set(combinations(range(5),2))-{(0,4)}
            second = set(combinations(range(5,10),2))-{(5,9)}
            P = (0,1,4,5,6,9)
        edges = (first-{(1,3)}) | (second-{(6,8)}) | {(1,6),(3,8)}
        if size == 3:
            edges.add((4,5))
        profile = trail_profile(10, P, edges)
        assert profile is not None and in_scope(profile)
        results[size] = verify_layout(profile, set(range(5)))
    return results


def cut_four_examples():
    results = {}
    diamond = {(0,1),(0,2),(0,3),(1,2),(1,3)}
    complement = set(combinations(range(4,8),2))
    edges = diamond | complement | {(2,4),(2,5),(3,6),(3,7)}
    rows = [("two_cubic_endpoints", 8, (0,1), edges)]
    rows.append(("exterior_detour", 8, (0,1,4,6,2), diamond | complement
                 | {(1,4),(2,6),(3,5),(3,7)}))
    # Force the two singly attached points to use the same outside receiver.
    complement = set(combinations(range(4,9),2))-{(4,5),(4,6)}
    rows.append(("terminal_triangle_one_receiver",9,(0,1,2),diamond|complement
                 | {(1,4),(2,4),(3,5),(3,6)}))
    # The other cubic first appears after growing an original squared path.
    m = 6
    long = {edge(u,v) for u in range(m) for v in range(u+1,min(u+3,m))}
    long |= {(0,m),(1,m)}
    complement = set(combinations(range(m+1,m+5),2))
    rows.append(("late_cubic",m+5,tuple(range(m)),long|complement
                 | {(m,m+1),(m,m+2),(m-2,m+3),(m-1,m+4)}))
    for name,n,path,edges in rows:
        profile = trail_profile(n,path,edges)
        assert profile is not None and in_scope(profile) and cut_bound(profile,4)
        assert not cut_bound(profile,5)
        results[name] = verify_layout(profile)
    assert results["two_cubic_endpoints"]["route"] == "collapsed_cycle"
    assert results["terminal_triangle_one_receiver"]["route"] == "collapsed_cycle"
    assert results["late_cubic"]["same_block_shortcuts"] >= 3
    return results


def in_scope(profile):
    path, cycles = occurrences(profile)
    return len(path) == len(cycles) == 1 and set(cycles[0]) == set(profile)


def key_for(profile):
    parts = []
    for v, row in sorted(profile.items()):
        near = sorted(sum(row, ()))
        if len(near) == 3:
            single, = next(block for block in row if len(block)==1)
            parts.append(near.index(single))
        else:
            block = next(block for block in row if near[0] in block)
            mate, = set(block)-{near[0]}
            parts.append(near.index(mate)-1)
    return "".join(map(str,parts))


def five_key(profile):
    vertices = sorted(profile)
    a,b = next(e for e in combinations(vertices,2) if e not in get_edges(profile))
    relabel = {a:1,b:2} | dict(zip([v for v in vertices if v not in (a,b)],
                                 (3,4,5),strict=True))
    new = {relabel[v]: tuple(tuple(relabel[w] for w in row) for row in parts)
           for v,parts in profile.items()}
    return key_for(new)


def small_boundaries():
    source = RANK4.parent / "value-ranked-extensions-2026-12-03" / "segments"
    bank = json.loads((source/"six-line-witnesses.json").read_text())
    variants = {"K5-minus-edge-plus-isolate": (range(1,6), {(1,2)}),
                "octahedron-minus-edge": (range(6), {(0,1),(0,2),(2,3),(4,5)}),
                "two-stars": (range(6), {(0,1),(0,2),(3,4),(3,5)})}
    result, stalled_calibrations = {}, {}
    for name,(vertices,absent) in variants.items():
        graph = CIRCUITS["adjacency"](vertices, set(combinations(vertices,2))-absent)
        witness = bank[name]
        counts = Counter()
        for rows in product(*(CIRCUITS["options"](graph[v])[1:] for v in vertices)):
            profile = dict(zip(vertices, rows, strict=True))
            key = key_for(profile)
            valid = key in witness
            counts["profiles"] += 1
            if not valid:
                counts["negative"] += 1
            if in_scope(profile):
                counts["in_scope"] += 1
                if not valid:
                    counts["negative_in_scope"] += 1
            if len(profile) != 6:
                continue
            available = []
            for v in profile:
                if len(graph[v]) != 3:
                    continue
                for a,b in combinations(sorted(graph[v]),2):
                    if edge(a,b) in absent:
                        later, _ = shortcut(profile,v,(a,b))
                        available.append(five_key(later))
            works = any(k in bank["K5-minus-edge-plus-isolate"] for k in available)
            assert not works or valid
            if valid and not works:
                counts["feasible_without_any_feasible_shortcut"] += 1
                if name not in stalled_calibrations:
                    lines = {v:(Q(m),Q(-1),Q(b)) for v,(m,b) in
                             enumerate(witness[key])}
                    assert GEO["orders_valid"](profile,lines)
                    stalled_calibrations[name] = {"key":key,"reduced_keys":available,
                        "literal_pairs":GEO["literal"](profile,lines)["literal_pairs"]}
        result[name] = dict(counts)
    assert result["K5-minus-edge-plus-isolate"]["negative_in_scope"] == 18
    assert result["octahedron-minus-edge"]["negative_in_scope"] == 2
    assert result["two-stars"].get("negative",0) == 0
    return {"small_catalogues": result, "cubic_shortcut_boundary": stalled_calibrations}


if __name__ == "__main__":
    print(json.dumps({"square_family":square_examples(),
                      "other_carriers":nonsquare_examples(),
                      "cut_two_and_three":cut_examples(),
                      "cut_four":cut_four_examples(),
                      **small_boundaries()}, indent=2, sort_keys=True))

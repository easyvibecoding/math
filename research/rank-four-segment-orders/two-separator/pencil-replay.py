"""Replay exact lifts by lines through, or close to, one common point."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, count
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
CIRCLE = runpy.run_path(str(HERE.parent / "single-block-cycle" / "circular-offset-replay.py"))
G = CIRCLE["LAYOUT"]
meet, through = G["meeting"], G["through"]


def neighbors(profile, v):
    return tuple(w for block in profile[v] for w in block)


def require_profile(profile):
    for v, blocks in profile.items():
        ns = neighbors(profile, v)
        if (len(blocks) > 2 or any(not 1 <= len(b) <= 2 for b in blocks)
                or v in ns or len(set(ns)) != len(ns)
                or any(w not in profile or v not in neighbors(profile, w) for w in ns)):
            raise ValueError(f"invalid carrier row {v}")


def separated_classes(profile, v, cluster):
    inside = tuple(w for w in neighbors(profile, v) if w in cluster)
    outside = tuple(w for w in neighbors(profile, v) if w not in cluster)
    if any(inside and outside and any(a in group and b in group for a in inside for b in outside)
           for group in profile[v]):
        raise ValueError(f"mixed internal and external contacts at {v}")
    if inside and outside and len(profile[v]) != 2:
        raise ValueError(f"no internal/external split at {v}")
    if len(inside) > 2 or len(outside) > 2:
        raise ValueError(f"more than two contacts of one kind at {v}")
    return inside, outside


def collapse(profile, fresh):
    require_profile(profile)
    ports = {v: separated_classes(profile, v, fresh)[1] for v in sorted(fresh)}
    old = tuple(v for v in profile if v not in fresh)
    slot = {(v, w): i for v in old for i, block in enumerate(profile[v]) for w in block}
    records = {}
    for v in old:
        for w in set(neighbors(profile, v)) - fresh:
            if v < w:
                records[v, w] = (slot[v, w], slot[w, v])
    for v, ns in ports.items():
        if len(ns) != 2:
            continue
        a, b = sorted(ns)
        target = slot[a, v], slot[b, v]
        if (a, b) in records and records[a, b] != target:
            raise ValueError(f"virtual pair {a, b} would occupy opposite blocks")
        records[a, b] = target
    rows = {v: [[] for _ in profile[v]] for v in old}
    for (a, b), (i, j) in sorted(records.items()):
        rows[a][i].append(b)
        rows[b][j].append(a)
    reduced = {v: tuple(tuple(row) for row in rows[v] if row) for v in old}
    require_profile(reduced)
    return reduced, ports


def generic_with_fixed(profile, seed, fixed, extra=None):
    def valid(lines):
        return G["orders_valid"](profile, lines) and (extra is None or extra(lines))

    assert valid(seed)
    assert all(G["generic"]({v: seed[v], w: seed[w]})
               for v in profile for w in neighbors(profile, v) if v < w)
    final = dict(fixed)
    for v in seed:
        if v not in fixed:
            final[v] = G["regular_near"](seed[v], final, lambda line:
                                         valid(seed | final | {v: line}))
    assert G["generic"](final) and valid(final)
    return final


def choose_pole(old, anchors):
    barriers = tuple(old.values()) + tuple(through(a, b) for a, b in combinations(sorted(set(anchors)), 2))
    for t in count(0):
        pole = Q(t), Q(t*t)
        if pole not in anchors and all(G["dot"](line, pole) for line in barriers):
            return pole


def routes_at_pole(profile, fixed, ports):
    anchors = {}
    occupied = defaultdict(lambda: ([], []))
    slot = {(v, w): i for v in fixed for i, block in enumerate(profile[v]) for w in block}
    for v in fixed:
        for w in neighbors(profile, v):
            if w in fixed:
                occupied[v][slot[v, w]].append(meet(fixed, v, w))
    for v, ns in ports.items():
        if len(ns) == 2:
            anchors[v] = meet(fixed, *ns)
            for w in ns:
                occupied[w][slot[w, v]].append(anchors[v])
    for v, ns in ports.items():
        if len(ns) != 1:
            continue
        w, = ns
        a, b, c = fixed[w]
        k = int(not b)
        first, second = [[p[k] for p in row] for row in occupied[w]]
        low_first = not first or not second or max(first) < min(second)
        i = slot[w, v]
        other = (first, second)[1-i]
        low = (i == 0) == low_first
        u = min(other)-1 if low and other else max(other)+1 if other else Q(v)
        p = (u, -(a*u+c)/b) if b else (-c/a, u)
        occupied[w][i].append(p)
        anchors[v] = p
    for v in ports.keys() - anchors.keys():
        anchors[v] = Q(v*v+17), Q(3*v+11)
    pole = choose_pole(fixed, tuple(anchors.values()))
    fresh = sorted(ports)
    for bits in count(4):
        epsilon = Q(1, 2**bits)
        rays = {}
        for j, v in enumerate(fresh, 1):
            p, q = anchors[v]
            dx, dy = p-pole[0], q-pole[1]
            rays[v] = through(pole, (p-j*epsilon*dy, q+j*epsilon*dx))
        if (all(a[0]*b[1] != a[1]*b[0] for a, b in combinations(rays.values(), 2))
                and all(fixed[w][0]*rays[v][1] != fixed[w][1]*rays[v][0]
                        for v, ns in ports.items() for w in ns)
                and G["orders_valid"](profile, fixed | rays)):
            return fixed | rays, pole


def collapsed_lift(profile, fresh, fixed):
    reduced, ports = collapse(profile, fresh)
    assert set(reduced) == set(fixed)
    assert G["generic"](fixed) and G["orders_valid"](reduced, fixed)
    seed, pole = routes_at_pole(profile, fixed, ports)
    return generic_with_fixed(profile, seed, fixed), reduced, pole


def walk(graph, component, start):
    order = [start]
    seen = {start}
    while more := graph[order[-1]] - seen:
        v = min(more)
        order.append(v)
        seen.add(v)
    assert seen == component
    return order


def route_order(profile, old, ports):
    single = {s: set() for s, ns in ports.items() if ns}
    block = {}
    for v in old:
        for i, row in enumerate(profile[v]):
            pair = tuple(w for w in row if w not in old)
            if len(pair) == 2:
                a, b = pair
                assert b not in single[a]
                single[a].add(b)
                single[b].add(a)
                block[frozenset(pair)] = v, i
    order = []
    closed = []
    for component in CIRCLE["components"](single):
        ends = [s for s in component if len(single[s]) < 2]
        if ends:
            order.extend(walk(single, component, min(ends)))
            continue
        for pair, (v, i) in block.items():
            if pair <= component and all(w not in component for j, row in enumerate(profile[v])
                                         if i != j for w in row):
                a, b = sorted(pair)
                single[a].remove(b)
                single[b].remove(a)
                order.extend(walk(single, component, a))
                break
        else:
            group = {v for s in component for v in ports[s]}
            assert all(len(ports[s]) == 2 for s in component)
            assert all(set(neighbors(profile, v)) <= component for v in group)
            closed.append(({v: tuple(tuple(next(w for w in ports[s] if w != v) for s in row)
                                       for row in profile[v]) for v in sorted(group)}, sorted(component)))
    return order, closed


def free_receivers(profile, fresh):
    """Construct with variable receiver lines and a simple graph of doubled contacts."""
    require_profile(profile)
    old = set(profile) - fresh
    ports = {v: separated_classes(profile, v, fresh)[1] for v in sorted(fresh)}
    pairs = [frozenset(ns) for ns in ports.values() if len(ns) == 2]
    if len(pairs) != len(set(pairs)):
        raise ValueError("receiver pairs are not simple")
    for v in old:
        if any(w in old for w in neighbors(profile, v)):
            separated_classes(profile, v, old)
    order, closed = route_order(profile, old, ports)
    pole = Q(0), Q(0)
    seed = {s: (Q(j), Q(-1), Q(0)) for j, s in enumerate(order, 1)}
    reserved = {v for group, _ in closed for v in group}
    for j, v in enumerate(sorted(old - reserved), 1):
        has_old = any(w in old for w in neighbors(profile, v))
        seed[v] = (Q(-j), Q(-1), Q(1)) if has_old else (Q(1), Q(0), Q(-j))
    for group, middle in closed:
        raw, _ = CIRCLE["circular_layout"](group)
        for t in count(1):
            shift = Q(t), Q(t*t)
            moved = {v: (a, b, c-a*shift[0]-b*shift[1]) for v, (a,b,c) in raw.items()}
            if any(not line[2] for line in moved.values()):
                continue
            rays = {s: through(pole, meet(moved, *ports[s])) for s in middle}
            all_rays = {s:line for s,line in seed.items() if s in fresh} | rays
            if all(a[0]*b[1] != a[1]*b[0] for a, b in combinations(all_rays.values(), 2)):
                seed |= moved | rays
                break
    for s in sorted(fresh - seed.keys()):
        for m in count(1):
            if all(a+m*b for v, (a,b,_) in seed.items() if v in fresh):
                seed[s] = Q(m), Q(-1), Q(0)
                break
    return generic_with_fixed(profile, seed, {}), order, closed


def subdivide(profile, cycles):
    edges = [(v, w) for v in profile for w in neighbors(profile, v) if v < w]
    edges.sort()
    names = {edge: max(profile)+1+j for j, edge in enumerate(edges)}
    new = {v: tuple(tuple(names[tuple(sorted((v,w)))] for w in row) for row in blocks)
           for v, blocks in profile.items()}
    for cycle in cycles:
        for j, edge in enumerate(cycle):
            new[names[edge]] = (edge, (names[cycle[j-1]], names[cycle[(j+1)%len(cycle)]]))
    for edge, v in names.items():
        new.setdefault(v, (edge,))
    return new, set(names.values())



def square_subdivision(n, near_step, far_step):
    old = {i: (tuple(sorted(((i-1)%n,(i+1)%n))), tuple(sorted(((i-2)%n,(i+2)%n))))
           for i in range(n)}
    cycles = [tuple(tuple(sorted((j*step%n,(j*step+distance)%n))) for j in range(n))
              for distance,step in ((1,near_step),(2,far_step))]
    assert all(len(set(cycle)) == n for cycle in cycles)
    profile, fresh = subdivide(old, cycles)
    assert all(len(neighbors(profile,v)) == 4 for v in profile)
    recovered, _ = collapse(profile, fresh)
    assert recovered == old
    return old, profile, fresh


def girth(profile):
    def shortest_path(u, v):
        reached = {u}
        frontier = {u}
        for distance in count(1):
            if not frontier:
                return float("inf")
            frontier = {y for x in frontier for y in neighbors(profile,x)
                        if (x,y)!=(u,v) and y not in reached}
            if v in frontier:
                return distance
            reached |= frontier
    return 1 + min(shortest_path(v,w) for v in profile for w in neighbors(profile,v) if v<w)


def record(profile, lines):
    return {"profile":profile, "layout":lines, **G["literal"](profile, lines)}


def replay():
    fixed_case = {
        0: ((6,7),(2,)), 1: ((6,7),(5,)), 2: ((3,8),(0,)), 3: ((2,8),),
        4: ((5,),(9,)), 5: ((1,),(4,)), 6: ((0,1),(7,10)), 7: ((0,1),(6,8)),
        8: ((2,3),(7,9)), 9: ((4,),(8,10)), 10: ((9,6),),
    }
    fixed = {i: (Q(i+1),Q(-1),Q((i+1)**2)) for i in range(6)}
    lines, reduced, pole = collapsed_lift(fixed_case, set(range(6,11)), fixed)
    assert all(lines[i] == fixed[i] for i in fixed)
    invalid = fixed_case | {0:((6,),(7,2))}
    try:
        collapse(invalid, set(range(6,11)))
    except ValueError as error:
        reject = str(error)
    else:
        raise AssertionError("distinct receiving blocks were merged")

    old, profile, fresh = square_subdivision(5,2,1)
    assert girth(profile) >= 4
    pencil_layout, order, closed = free_receivers(profile, fresh)
    assert not closed and len(order)==10

    old_large, large, fresh_large = square_subdivision(13,5,6)
    assert girth(large)==6
    layout_large, order_large, closed = free_receivers(large, fresh_large)
    assert not closed and len(order_large)==26

    one_cycle = CIRCLE["word_profile"](CIRCLE["choose_word"](6))
    second, fresh2 = subdivide(one_cycle, ())
    a,b = max(second)+1,max(second)+2
    s,t = max(second)+3,max(second)+4
    second |= {a:((b,),(s,)), b:((a,),(t,)), s:((a,),(t,)), t:((b,),(s,))}
    other, more_order, closed = free_receivers(second, fresh2 | {s,t})
    assert len(closed)==1 and len(more_order)==2

    opposite = {0: ((2,3),(4,5)),1:((2,4),(3,5))}
    inner = ((2,5),(3,4))
    opposite |= {v:((0,1),inner[1-i]) for i,row in enumerate(inner) for v in row}
    raw = {0: (Q(0),Q(1),Q(0)),1:(Q(0),Q(1),Q(-1))}
    raw |= {v: through((Q(x),Q(0)),(Q(y,10),Q(1)))
            for v,x,y in zip(range(2,6),(0,2,4,6),(1,3,2,5),strict=True)}
    assert all(meet(raw,v,w)[1]>1 for v in inner[0] for w in inner[1])
    boundary = generic_with_fixed(opposite,raw,{})
    return {
        "fixed_lift": record(fixed_case, lines)|{"fixed":fixed, "reduced":reduced, "pole":pole},
        "wrong_receiver_blocks":reject,
        "subdivided_pentagons":record(profile,pencil_layout)|{"old_obstruction":old, "direction_order":order},
        "subdivided_odd_square":record(large,layout_large)|{"old_obstruction":old_large, "girth":6},
        "closed_transition_fallback":record(second,other)|{"direction_order":more_order, "closed_virtual_profiles":[row for row,_ in closed]},
        "incompatible_pencil_orders":record(opposite,boundary)|{"provisional":raw,"common_pole_limit":False},
    }


if __name__ == "__main__":
    print(json.dumps(replay(),default=str,indent=2,sort_keys=True))

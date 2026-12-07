"""Exact two-sided presentations of exceptional parallel quotients."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE / "replay.py"))
MANY = runpy.run_path(str(HERE / "many_cycles_replay.py"))
CORE, PARALLEL = BASE["CORE"], BASE["PARALLEL"]
edge = BASE["edge"]


def exceptional_links(word, profile, shared):
    private = set(word)-shared
    paths,cancelled = BASE["expand_cycles"](word,private)
    assert cancelled == 0 and len(private) >= 2 and all(p[0] != p[-1] for p in paths)
    roles = PARALLEL["named_roles"](paths,profile,private)
    parity,bad = PARALLEL["parallel_naming"](paths,roles)
    assert parity is None and bad is not None
    return paths


def lookup(paths):
    return {u:i for i,p in enumerate(paths) for u in p[1:-1]}


def ordinary_indices(profile, paths, active):
    result = {}
    for i in active:
        low,_,high = MANY["exceptional_paths"](profile,paths,paths[i])
        result[i] = {k for k,p in enumerate(paths) if p in low+high}
    return result


def find_gap(red, blue, profile, shared):
    at_red,at_blue = lookup(red),lookup(blue)
    cells = {(at_red[u],at_blue[u]) for u in shared}
    red_ordinary = ordinary_indices(profile,red,set(at_red.values()))
    blue_ordinary = ordinary_indices(profile,blue,set(at_blue.values()))
    for x,y in product(sorted(shared),repeat=2):
        if (at_red[y] in red_ordinary[at_red[x]] and
                at_blue[x] in blue_ordinary[at_blue[y]] and
                (at_red[y],at_blue[x]) not in cells):
            return x,y
    assert len(cells) == len(set(at_red.values()))*len(set(at_blue.values()))
    return None


def path_times(path, label):
    return {edge(u,v):Q(label) for u,v in zip(path,path[1:])}


def hub_times(profile, paths, breaker, column, sign):
    where = lookup(paths)
    broken = paths[where[breaker]]
    chosen = paths[where[column]]
    low,(split,mate),high = MANY["exceptional_paths"](profile,paths,broken)
    anchor_lower = chosen in low
    assert anchor_lower or chosen in high
    labels = (Q(-3),Q(-2),Q(-1)) if sign<0 else (Q(1),Q(2),Q(3))
    if anchor_lower != (sign>0):
        labels = labels[::-1]
    lo,mid,hi = labels
    assigned = {}
    for family,value in ((low,lo),(high,hi),((mate,),mid)):
        for path in family:
            assigned.update(path_times(path,0 if path == chosen else value))
    k = split.index(breaker)
    assigned.update(path_times(split[:k+1],lo))
    assigned.update(path_times(split[k:],hi))
    return assigned


def two_hubs(groups, profile, paths, shared, x, y):
    red = hub_times(profile,paths[0],x,y,-1)
    blue = hub_times(profile,paths[1],y,x,1)
    labels = red | blue
    assert not (set(red)&set(blue)) and CORE["separates"](profile,labels)
    red_hub,blue_hub = (Q(0),Q(0)),(Q(1),Q(0))
    assigned = {u:red_hub for u in (set(groups[0][0])-shared) | {x}}
    assigned.update({u:blue_hub for u in (set(groups[1][0])-shared) | {y}})
    for u in sorted(shared-{x,y}):
        a, = {t for e,t in red.items() if u in e}
        b, = {t for e,t in blue.items() if u in e}
        slope = b/(b-a)
        assigned[u] = slope,-a*slope
    assert all(t*assigned[u][0]+assigned[u][1] == t*assigned[v][0]+assigned[v][1]
               for (u,v),t in labels.items())
    lines,stats = CORE["close_layout"](profile,labels,Q(1,128))
    assert lines is not None,stats
    return lines,{"mode":"empty_cell","red_breaker":x,"blue_breaker":y,
                  "pinned_rank":stats["pinned_ranks"][0]}


def coarse_order(private, left, split, mate, right, opposite_path):
    tokens = {}
    paths = list(left)+[mate]+list(right)
    levels = list(range(-len(left),0))+[0]+list(range(1,len(right)+1))
    for path,level in zip(paths,levels,strict=True):
        tokens.update({tag:Q(10*level) for _,tag in BASE["tokens"](path,private)})
    side = [v in opposite_path for v in split[1:-1]]
    first = next(i for i,(u,v) in enumerate(zip(side,side[1:]),1) if u != v)
    tokens.update({("shared",v):Q(-1 if i<first else 1)
                   for i,v in enumerate(split[1:-1])})
    p = {u:t for (kind,u),t in tokens.items() if kind == "shared"}
    slots = {u:t for (kind,u),t in tokens.items() if kind == "edge"}
    return p,slots


def path_ranks(vertices, edges):
    adjacency = {u:set() for u in vertices}
    for u,v in edges:
        if u in adjacency and v in adjacency:
            adjacency[u].add(v)
            adjacency[v].add(u)
    order = []
    pending = set(vertices)
    while pending:
        u = min(v for v in pending if len(adjacency[v]) <= 1)
        while True:
            pending.remove(u)
            order.append(u)
            if not adjacency[u]:
                break
            v, = adjacency[u]
            adjacency[v].remove(u)
            u = v
    return {u:i for i,u in enumerate(order)}


def refine_cells(groups, p, q):
    cells = defaultdict(list)
    for u in sorted(p):
        cells[p[u],q[u]].append(u)
    red = MANY["shared_edges"](groups[0],set(p))
    blue = MANY["shared_edges"](groups[1],set(p))
    for edges,own,other in ((red,p,q),(blue,q,p)):
        assert all((own[u],other[u]) == (own[v],other[v]) or
                   abs(own[u]-own[v]) < abs(other[u]-other[v]) for u,v in edges)
    delta = Q(1,1000*len(p))
    rp,bq = {},{}
    for nodes in cells.values():
        rp.update({u:p[u]+delta*i for u,i in path_ranks(nodes,red).items()})
        bq.update({u:q[u]+delta*i for u,i in path_ranks(nodes,blue).items()})
    assert all(rp[u] != rp[v] or bq[u] != bq[v] for u,v in red|blue)
    return rp,bq,len(cells)


def full_grid(groups, profile, paths, shared):
    partitions = []
    for color in paths:
        selected = next(p for p in color if len(p)>2)
        left,(split,mate),right = MANY["exceptional_paths"](profile,color,selected)
        ordinary = next(p for p in left+right if len(p)>2)
        partitions.append((left,split,mate,right,ordinary))
    r,b = partitions
    p,red_slots = coarse_order(set(groups[0][0])-shared,*r[:4],b[4])
    q,blue_slots = coarse_order(set(groups[1][0])-shared,*b[:4],r[4])
    assert set(p) == set(q) == shared
    p,q,cells = refine_cells(groups,p,q)
    data = ((p,red_slots,{"route":"grid_red"}),(q,blue_slots,{"route":"grid_blue"}))
    lines,info = BASE["construct_two_sides"](profile,groups,shared,data)
    return lines,{"mode":"complete_grid","coarse_cells":cells,**info}


def both_exceptional(words):
    groups = ((words[0],),(words[1],))
    profile,shared = BASE["group_profile"](groups)
    paths = tuple(exceptional_links(w,profile,shared) for w in words)
    gap = find_gap(*paths,profile,shared)
    if gap:
        lines,meta = two_hubs(groups,profile,paths,shared,*gap)
    else:
        lines,meta = full_grid(groups,profile,paths,shared)
    return MANY["certify"](words,lines,meta)


def grid_words(n,m,reverse=False,extra=False):
    rows = [[f"x{i}{j}" for j in range(m)] for i in range(n)]
    cols = [list(col) for col in zip(*rows,strict=True)]
    if extra:
        rows[1].insert(2,"extra")
        cols[1].insert(0,"extra")
    if reverse:
        for j,col in enumerate(cols):
            if j % 2 == 1:
                col.reverse()
    result = []
    for a,b,chains in (("u","v",rows),("w","z",cols)):
        if len(chains) == 3:
            chains = [*chains,[]]
        result.append(tuple(v for i,chain in enumerate(chains) for v in ((a,b)[i%2],*chain)))
    return tuple(result)


def compatible_repeated():
    # Joining both visits of e from the three-trail control changes only its split.
    words = (tuple("uAvCzEuBvDzF"),
             ("e","x","B","D","x","f","y","C","E","y","g","w","A","F","w","e","f","g"))
    groups = ((words[0],),(words[1],))
    lines,routes,removed = MANY["solve_separating"](groups)
    assert routes[:1] == ["short_ring_step"] and removed[:2] == ["x","B"]
    return MANY["certify"](words,lines,{"mode":"compatible_repeated","routes":routes,
                                      "smoothed":removed,"blue_runs":MANY["runs_of"](groups)})


def small_private_negative():
    profile = [((i^1,6),(4,5)) for i in range(4)]+[
        ((0,2),(1,3)),((0,3),(1,2)),((0,2),(1,3))]
    MANY["cut_check"](dict(enumerate(profile)))
    parity = runpy.run_path(str(HERE.parents[1] / "projective-chart" / "parity-replay.py"))
    result = parity["classify"](profile)
    assert result["status"] == "nonrealizable"
    assert result["plucker_certificate"] == {"units":[(223,0),(226,0),(211,0)],
                                             "contradiction":212}
    return result | {"profile":profile,"high_cut_checked":True}


if __name__ == "__main__":
    cases = {"empty_cell":(tuple("uAvBuCvD"),tuple("wAzCwBzD")),
             "complete_3x3":grid_words(3,3),"complete_3x4":grid_words(3,4,True),
             "complete_4x4":grid_words(4,4,True),
             "multi_support_cell":grid_words(3,3,extra=True)}
    records = {name: both_exceptional(words) for name,words in cases.items()}
    assert records["multi_support_cell"]["tie_constraints_checked"] >= 1
    records["compatible_repeated"]=compatible_repeated()
    records["one_private_negative"]=small_private_negative()
    print(json.dumps(records,sort_keys=True,indent=2))

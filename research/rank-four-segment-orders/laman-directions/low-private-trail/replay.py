"""Exact boundary layouts for a low-private trail facing an exceptional quotient."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, count
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
CLOSED = HERE.parent/"two-closed-separation"
BASE = runpy.run_path(str(CLOSED/"replay.py"))
MANY = runpy.run_path(str(CLOSED/"many_cycles_replay.py"))
BOTH = runpy.run_path(str(CLOSED/"two_private_replay.py"))
edge = BASE["edge"]


def words(text):
    return tuple(tuple(row.split()) for row in text)


def check(profile, lines, meta):
    edges = BASE["CORE"]["contacts"](profile)
    cut_min = min(sum(len(set(e)&set(group))==1 for e in edges)
                  for s in range(2,len(profile)-1)
                  for group in combinations(sorted(profile),s))
    return BASE["CORE"]["compact_record"](profile,lines,
             {"minimum_essential_cut":cut_min,**meta})


def given_layout(profile, coefficients, name):
    lines = {u:(Q(m),Q(-1),Q(b)) for u,(m,b) in enumerate(coefficients)}
    assert BASE["GEO"]["generic"](lines)
    assert BASE["GEO"]["orders_valid"](profile,lines)
    return check(profile,lines,{"route":name,
                               "slope_and_intercept":coefficients,"profile":profile})


def small_strips():
    # Shared labels X,Y,Z,P,Q,R are 0,1,2,3,4,5.
    red = (0,1,2,3,4,5)
    blue = (6,0,2,7,4,6,1,7,5,3)
    profile,_ = BASE["input_profile"](red,blue)
    assert profile[6] == ((3,0),(4,1)) and profile[7] == ((2,4),(1,5))
    twisted = [( -65,124),(-121,-11),(129,26),(105,-93),(138,-25),
               (-69,66),(69,9),(-142,104)]
    cases = {"two_twisted_strips":given_layout(profile,twisted,"twisted_3_by_3")}
    for j,coefficients in enumerate((
        [(131,63),(51,119),(58,-125),(-79,90),(40,-128),(45,-21),(-124,7),(-24,18)],
        [(8,-140),(-36,47),(81,-3),(35,64),(37,18),(26,22),(146,105),(-5,149)],
    )):
        red = (7,0,1,2,7,4-j,3+j)
        blue = (5,0,2,6,4,5,1,6,3)
        profile,_ = BASE["input_profile"](red,blue)
        cases[f"one_private_3_by_2_{j}"] = given_layout(profile,coefficients,"3_by_2")
    return cases


def named_bands(profile, blue_word, shared, tap):
    links = BOTH["exceptional_links"](blue_word,profile,shared)
    chosen = next(p for p in links if tap in p[1:-1])
    low,(active,mate),high = MANY["exceptional_paths"](profile,links,chosen)
    q,slots = {},{}
    for paths,values in ((low,range(-len(low),0)),(high,range(1,len(high)+1))):
        for path,t in zip(paths,values,strict=True):
            if len(path)==2:
                slots[edge(*path)] = Q(10*t)
            else:
                for u in path[1:-1]:
                    q[u] = Q(10*t)
    return q,slots,active,mate


def weighted_demo():
    red,blue = words(("A C B F D","u A F v C z D u B v z"))
    profile,shared = BASE["input_profile"](red,blue)
    q,slots,active,mate = named_bands(profile,blue,shared,"A")
    lo,hi = active[1:-1]
    q.update({lo:Q(-1),hi:Q(1),mate[1]:Q(0)})
    p = {"A":Q(-4),"F":Q(1,4),"B":Q(0),"C":Q(1,2),"D":Q(3,4)}
    groups = ((red,),(blue,))
    data = ((p,{},{"route":"separate_red_runs"}),
            (q,slots,{"route":"interleaved_links"}))
    lines,meta=BASE["construct_two_sides"](profile,groups,shared,data)
    return check(profile,lines,{"route":"weighted","words":(red,blue),**meta})


def short_bridge_demo():
    red,blue = words(("A C B D E","u A v C w D z E u B v w z"))
    profile,shared = BASE["input_profile"](red,blue)
    q,slots,active,mate = named_bands(profile,blue,shared,"A")
    lo,hi = active[0],active[-1]
    a,b = active[1],mate[1]
    q[a],q[b] = Q(0),Q(0)
    p = {v:Q(i,10) for i,v in enumerate(red,1)}

    # Near x=1 the line of a tied tap moves along -p_i.
    # At the lower endpoint the order of a,b must agree with p_i,
    # after multiplying by the chosen sign of the bridge slope.
    sign = -1 if p[a]<p[b] else 1
    y0 = Q(-3)
    fixed = {lo:(Q(sign),-sign*y0),hi:(Q(-sign),sign*y0)}
    inside = defaultdict(list)
    for a,b in slots:
        inside[a].append(b)
        inside[b].append(a)
    path = [lo]
    while path[-1]!=hi:
        prior = path[-2:]
        path.append(next(v for v in inside[path[-1]] if v not in prior))
    assert len(path)==4
    y = [slots[edge(*pair)] for pair in zip(path,path[1:])]
    for choice in count(2):
        X = [fixed[lo][0]*y[0]+fixed[lo][1],Q(choice),
             fixed[hi][0]*y[-1]+fixed[hi][1]]
        internal = {}
        for i,u in enumerate(path[1:-1],1):
            m=(X[i]-X[i-1])/(y[i]-y[i-1])
            internal[u] = m,X[i]-m*y[i]
        data = fixed | internal
        if all(data[u]!=data[v] for u,v in zip(path,path[1:])):
            break
    shared_lines = {u:(q[u]-p[u],Q(-2),q[u]+p[u]) for u in p}
    for n in range(4,80):
        eps=Q(1,2**n)
        blue_lines = {u:(Q(1),-eps*m,-1-eps*b) for u,(m,b) in data.items()}
        all_lines = shared_lines|blue_lines
        if BASE["separate"](profile,((red,),(blue,)),all_lines):
            break
    else:
        raise AssertionError("bridge comparison failed")
    lines,_,_=BASE["finish_two_sides"](profile,((red,),(blue,)),all_lines,[])
    return check(profile,lines,{"route":"tied_taps","words":(red,blue),
                               "compressed_private_path":path,"epsilon_exponent":n})


def cycle_sizes(profile):
    port = {(u,v):(u,i)
            for u,blocks in enumerate(profile)
            for i,block in enumerate(blocks) for v in block}
    graph = defaultdict(set)
    for u,v in port:
        graph[port[u,v]].add(port[v,u])
    assert all(len(adjacent)==2 for adjacent in graph.values())
    remaining = set(graph)
    sizes = []
    while remaining:
        stack = [min(remaining)]
        component = set()
        while stack:
            u = stack.pop()
            if u not in component:
                component.add(u)
                stack.extend(graph[u]-component)
        remaining -= component
        sizes.append(len(component))
    return sorted(sizes)


def free_switch(profile):
    before = cycle_sizes(profile)
    assert len(before)==2
    rows = []
    for u,expected in ((0,[1,1]),(6,[2,3])):
        (a,b),(c,d) = profile[u]
        alternatives = []
        for blocks in (((a,c),(b,d)),((a,d),(b,c))):
            changed = list(profile)
            changed[u] = blocks
            sizes = cycle_sizes(changed)
            assert sum(sizes)==sum(before)
            alternatives.append({"split":blocks,"cycle_sizes":sizes})
        assert sorted(len(row["cycle_sizes"]) for row in alternatives)==expected
        rows.append({"free_support":u,"alternatives":alternatives})
    return {"before_cycle_sizes":before,"cases":rows}


if __name__ == "__main__":
    negative = BOTH["small_private_negative"]()
    print(json.dumps(small_strips() | {
        "weighted_demo":weighted_demo(),
        "short_bridge":short_bridge_demo(),
        "one_private_negative":negative,
        "free_switch":free_switch(negative["profile"]),
    },sort_keys=True,indent=2))

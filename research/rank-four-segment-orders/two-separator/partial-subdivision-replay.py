"""Recognize partial subdivisions of carriers with two consistent colors."""

from fractions import Fraction as Q
from itertools import count
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
PENCIL = runpy.run_path(str(HERE/"pencil-replay.py"))
G = PENCIL["G"]
meet = PENCIL["meet"]
finish = PENCIL["generic_with_fixed"]
record = PENCIL["record"]

sys.path.insert(0, str(HERE.parent/"clustered-blocks"))
try:
    ORDERS = runpy.run_path(str(HERE.parent/"clustered-blocks"/"closed_cycle_replay.py"))
finally:
    sys.path.pop(0)


def edge(a,b):
    return tuple(sorted((a,b)))


def colored_orders(vertices, marks):
    """Return two compatible orders, or the supports of an intact odd square."""
    if len(vertices)==1:
        one = tuple(vertices)
        return (one,one),("singleton",one)
    adjacency = [{v:set() for v in vertices} for _ in (0,1)]
    for (u,v),c in marks.items():
        if u in vertices and v in vertices:
            adjacency[c][u].add(v)
            adjacency[c][v].add(u)
    for c,neighbors in enumerate(adjacency):
        groups = list(PENCIL["CIRCLE"]["components"](neighbors))
        if len(groups)==1:
            continue
        suborders = []
        traces = []
        for group in groups:
            orders,trace = colored_orders(group,marks)
            if orders is None:
                return None,trace
            suborders.append(orders)
            traces.append(trace)
        first = tuple(v for left,_ in suborders for v in left)
        chunks = suborders if c==1 else reversed(suborders)
        second = tuple(v for _,right in chunks for v in right)
        return (first,second),("component split",c,traces)

    walks = []
    closed = []
    for neighbors in adjacency:
        ends = [v for v,ns in neighbors.items() if len(ns)==1]
        walks.append(tuple(PENCIL["walk"](neighbors,vertices,min(ends or vertices))))
        closed.append(not ends)
    left,right = walks
    if all(closed):
        pair,trace = ORDERS["cycle_orders"](left,right)
        if pair is None:
            assert ORDERS["is_odd_square"](left,right)
            return None,("odd square",left,right)
    elif closed[0]:
        pair,trace = ORDERS["cycle_path_orders"](left,right)
    elif closed[1]:
        pair,trace = ORDERS["cycle_path_orders"](right,left)
        pair = pair[0],pair[1][::-1]
    else:
        pair,trace = ORDERS["path_pair_orders"](left,right)
    return pair,("connected pair",trace)


def separated_layout(vertices, marks):
    orders,trace = colored_orders(vertices,marks)
    if orders is None:
        return None,trace
    intercepts,slopes = orders
    assert ORDERS["compare_orders"](intercepts,slopes,marks)
    first = {v:i for i,v in enumerate(intercepts)}
    raw = {v:(Q(i),Q(-1),Q(first[v])) for i,v in enumerate(slopes)}

    def valid(lines):
        for (u,v),color in marks.items():
            if lines[u][0]*lines[v][1] == lines[v][0]*lines[u][1]:
                return False
            if (2*color-1)*meet(lines,u,v)[0] <= 0:
                return False
        return all(b for _,b,_ in lines.values())

    fixed = {}
    for v,line in raw.items():
        fixed[v] = G["regular_near"](line,fixed,lambda row:
                                     valid(raw | fixed | {v:row}))
    assert G["generic"](fixed) and valid(fixed)
    return fixed,trace


def renamed_profile(vertices, marks, chosen, added_edges):
    name = {old:max(vertices)+1+j for j,old in enumerate(sorted(chosen))}
    blocks = {v:([],[]) for v in sorted(vertices)}
    for (u,v),color in marks.items():
        moved = name.get((u,v))
        blocks[u][color].append(v if moved is None else moved)
        blocks[v][color].append(u if moved is None else moved)
    profile = {v:tuple(tuple(row) for row in rows if row) for v,rows in blocks.items()}
    additional = {v:[] for v in name.values()}
    for a,b in added_edges:
        u,v = name[a],name[b]
        additional[u].append(v)
        additional[v].append(u)
    for uv,s in name.items():
        profile[s] = (uv,tuple(additional[s])) if additional[s] else (uv,)
    PENCIL["require_profile"](profile)
    return profile,name

def far_returns(profile, fixed, ports, colors):
    feet = {v:-c/b for v,(_,b,c) in fixed.items()}
    receivers = {}
    for s,ns in ports.items():
        if len(ns)==2:
            color = colors[s]
            u,v = sorted(ns,key=lambda w: color*(-fixed[w][0]/fixed[w][1]),reverse=True)
            delta = color*(-fixed[u][0]/fixed[u][1]+fixed[v][0]/fixed[v][1])
            assert delta>0
            receivers[s] = u,v,delta
    limits = (*feet.values(),*(2*feet[u]-feet[v] for u,v,_ in receivers.values()))
    height = 1 + max(limits,default=Q(0))
    pole = Q(0),height
    slopes = {}
    for j,(s,ns) in enumerate(ports.items(),1):
        if not ns:
            slopes[s] = Q(j)
            continue
        color = colors[s]
        if s in receivers:
            u,v,delta = receivers[s]
            length = (height-2*feet[u]+feet[v])/delta
            assert length>0
            x = color*length/2
        else:
            u, = ns
            x = Q(color)
        y = (-fixed[u][0]*x-fixed[u][2])/fixed[u][1]
        if s in receivers:
            assert fixed[v][0]*(2*x)+fixed[v][1]*(2*y-height)+fixed[v][2]==0
        slopes[s] = (y-height)/x

    def exterior(lines):
        return all(lines[s][0]*lines[r][1]!=lines[r][0]*lines[s][1]
                   and colors[s]*meet(lines,s,r)[0]>0 for s,ns in ports.items() for r in ns)

    for k in count(4):
        draft = fixed | {s:(slope+Q(j,2**k),Q(-1),height)
                          for j,(s,slope) in enumerate(slopes.items(),1)}
        if len({draft[s][0] for s in slopes})==len(slopes) and exterior(draft) and G["orders_valid"](profile,draft):
            break
    final = finish(profile,draft,fixed,exterior)
    assert all(line==final[v] for v,line in fixed.items())
    return final,pole


def partial_layout(vertices, marks, chosen, added_edges):
    if not chosen <= marks.keys():
        raise ValueError("every subdivision needs an original contact")
    profile,name = renamed_profile(vertices,marks,chosen,added_edges)
    kept = {p:c for p,c in marks.items() if p not in chosen}
    fixed,trace = separated_layout(vertices,kept)
    if fixed is None:
        assert not set(trace[1]).intersection(v for p in chosen for v in p)
        return {"realizable":False,"obstruction":trace}
    colors = {s:2*marks[p]-1 for p,s in name.items()}
    final,pole = far_returns(profile,fixed,{s:p for p,s in name.items()},colors)
    return record(profile,final)|{"realizable":True, "fixed":fixed, "chosen":sorted(chosen),
                                  "pole":pole, "order_trace":trace}


def receiver_colors(profile, fresh):
    reduced,ports = PENCIL["collapse"](profile,fresh)
    slot = {(v,w):i for v in reduced for i,row in enumerate(profile[v]) for w in row}
    originals = {edge(v,w):(slot[v,w],slot[w,v]) for v in reduced
                 for w in PENCIL["neighbors"](profile,v) if w in reduced and v<w}
    collapsed = dict(originals)
    for s,ns in ports.items():
        if len(ns)==2:
            u,v = sorted(ns)
            collapsed[u,v] = slot[u,s],slot[v,s]
    adjacency = {v:[] for v in reduced}
    for (u,v),(i,j) in collapsed.items():
        adjacency[u].append((v,i^j))
        adjacency[v].append((u,i^j))
    phase = {}
    for start in reduced:
        if start in phase:
            continue
        pending = [start]
        phase[start] = 0
        while pending:
            u = pending.pop()
            for v,parity in adjacency[u]:
                desired = phase[u]^parity
                if v not in phase:
                    phase[v] = desired
                    pending.append(v)
                elif phase[v]!=desired:
                    raise ValueError("collapsed slots have no consistent two-coloring")
    real = {(u,v):phase[u]^i for (u,v),(i,_) in originals.items()}
    colors = {s:2*(phase[ns[0]]^slot[ns[0],s])-1 for s,ns in ports.items() if ns}
    assert all(2*(phase[v]^slot[v,s])-1 == colors[s] for s,ns in ports.items() for v in ns)
    return real,ports,colors


def collapsed_recognition(profile, fresh):
    real,ports,colors = receiver_colors(profile,fresh)
    fixed,trace = separated_layout(profile.keys()-fresh,real)
    if fixed is None:
        assert not set(trace[1]).intersection(v for ns in ports.values() for v in ns)
        return {"realizable":False,"obstruction":trace}
    final,pole = far_returns(profile,fixed,ports,colors)
    return record(profile,final)|{"realizable":True,"pole":pole,
                                  "old_coloring":[(*p,c) for p,c in real.items()],
                                  "order_trace":trace}

def joins(chosen, close=False):
    row = sorted(chosen)
    return tuple(zip(row,row[1:])) + (((row[-1],row[0]),) if close else ())


def square(n,offset=0):
    return {edge(offset+j,offset+(j+d)%n):d-1 for d in (1,2) for j in range(n)}


def test_square(n, chosen, close=False):
    return partial_layout(set(range(n)),square(n),chosen,joins(chosen,close))


def replay():
    single = {(0,1)}
    mixed_cycle = {(0,1),(3,4),(0,2),(4,6)}
    one_color = {edge(j,(j+2)%19) for j in range(0,19,2)}
    marks = square(13)
    mixed_dense = {p for p,c in marks.items() if (sum(p)+c)%3!=0}
    disconnected = square(7)|square(9,7)
    hits = {(0,1),(7,9)}
    two_paths = dict.fromkeys(((0,1),(1,2),(2,3),(4,5),(5,6)),0)|dict.fromkeys(
        ((1,3),(0,3),(0,2),(2,4),(4,6)),1)
    supplied_group = {
        0: ((6,7),(2,)), 1: ((6,7),(5,)), 2: ((3,8),(0,)), 3: ((2,8),),
        4: ((5,),(9,)), 5: ((1,),(4,)), 6: ((0,1),(7,10)), 7: ((0,1),(6,8)),
        8: ((2,3),(7,9)), 9: ((4,),(8,10)), 10: ((9,6),),
    }
    frustrated = {0:((1,3),(2,)),1:((2,4),(0,)),2:((0,5),(1,)),
                  3:((0,),),4:((1,),),5:((2,),)}
    try:
        receiver_colors(frustrated,set())
    except ValueError as outside_scope:
        scope = str(outside_scope)
    else:
        raise AssertionError("a triangle of alternating receiver colors was accepted")
    frustrated_lines,_ = PENCIL["CIRCLE"]["circular_layout"](frustrated)
    return {
        "pentagons_one_contact":test_square(5,single),
        "odd_square_both_colors_on_cycle":test_square(7,mixed_cycle,True),
        "odd_square_only_far_contacts":test_square(19,one_color),
        "odd_square_many_both_colors":test_square(13,mixed_dense,True),
        "two_obstructions_both_hit":partial_layout(set(range(16)),disconnected,hits,joins(hits)),
        "two_obstructions_one_unhit":partial_layout(set(range(16)),disconnected,single,()),
        "different_color_partitions":partial_layout(set(range(7)),two_paths,set(),()),
        "coloring_after_simultaneous_deletion":collapsed_recognition(supplied_group,set(range(6,11))),
        "outside_family_but_realizable":record(frustrated,frustrated_lines)|{"scope":scope},
    }


if __name__ == "__main__":
    print(json.dumps(replay(),default=str,indent=2,sort_keys=True))

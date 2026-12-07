"""Reversible order shortening at adjacent blue ends."""

from fractions import Fraction as F
from itertools import count, pairwise, permutations
from pathlib import Path
from random import Random
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"clustered-blocks"))
from closed_cycle_replay import path_pair_orders
sys.path.pop(0)
G = runpy.run_path(str(HERE.parent/"fixed-free-layouts"/"replay.py"))


def edges(*paths):
    return {tuple(sorted((a,b))) for path in paths for a,b in pairwise(path)}


def initials(red):
    return tuple(path[0] for path in red),tuple(path[-1] for path in red)


def preserves(first,second,red,blue):
    assert set(first)==set(second)
    a,b = ({v:i for i,v in enumerate(row)} for row in (first,second))
    return (all((a[u]<a[v])==(b[u]<b[v]) for u,v in red)
            and all((a[u]<a[v])!=(b[u]<b[v]) for u,v in blue))


def step(red,blue):
    old_red,old_blue = edges(*red),edges(blue)
    u,v = blue[0],blue[-1]
    if tuple(sorted((u,v))) not in old_red:
        return "nonadjacent",()
    here = next(path for path in red if u in path)
    ends = {here[0],here[-1]}
    if {u,v}<=ends:
        return "two_port_path",()
    for w in (u,v):
        if w in ends:
            continue
        i = here.index(w)
        a,b = here[i-1],here[i+1]
        if tuple(sorted((a,b))) not in old_blue:
            return "drop_blue_end",(w,)
    if u not in ends and v not in ends:
        return "drop_both_blue_ends",(u,v)

    if u in ends:
        u,v = v,u
        blue = blue[::-1]
    # v is the protected endpoint. The other red neighbor of u is p,
    # necessarily the blue neighbor of v since deleting u is blocked.
    p, = {here[here.index(u)-1],here[here.index(u)+1]}-{v}
    assert p==blue[-2]
    if p in ends:
        return "three_support_path",()
    t, = {here[here.index(p)-1],here[here.index(p)+1]}-{u}
    if t!=blue[1]:
        return "drop_neighbor_of_protected_end",(p,)
    return "drop_shifted_pair",(u,p)


def restricted(paths,removed):
    cut = set(removed)
    return tuple(tuple(v for v in row if v not in cut) for row in paths)


def plan(red,blue):
    steps = []
    while len(blue)>6:
        kind,removed = step(red,blue)
        if not removed:
            return red,blue,kind,steps
        R = restricted(red,removed)
        B, = restricted((blue,),removed)
        assert not edges(*R)&edges(B) and initials(R)==initials(red)
        steps.append((kind,removed,red,blue))
        red,blue = R,B
    return red,blue,"finite_base",steps


def merge(old, local, gone):
    result = list(old)
    index = 0
    for v in local:
        if v in gone:
            result.insert(index,v)
            index+=1
        else:
            index = result.index(v)+1
    return tuple(result)


def lift(first,second,red,blue,removed):
    new = set(removed)
    r = {e for e in edges(*red) if set(e)&new}
    b = {e for e in edges(blue) if set(e)&new}
    local = {v for e in r|b for v in e}
    first_local,second_local = (tuple(v for v in p if v in local) for p in (first,second))
    options = list(permutations(sorted(local)))
    for a in options:
        if tuple(v for v in a if v not in new)!=first_local:
            continue
        for c in options:
            if tuple(v for v in c if v not in new)!=second_local or not preserves(a,c,r,b):
                continue
            f,g = merge(first,a,new),merge(second,c,new)
            assert preserves(f,g,edges(*red),edges(blue))
            return f,g
    raise ValueError("a local endpoint return failed")


def order_search(red,blue):
    """Small finite search used only in the replay's test cases."""
    low,high = map(set,initials(red))
    n = len(blue)
    to_id = {v:i for i,v in enumerate(sorted(blue))}
    from_id = {i:v for v,i in to_id.items()}
    graph = {i:[] for i in from_id}
    for rows,same in ((edges(*red),True),(edges(blue),False)):
        for u,v in rows:
            a,b = to_id[u],to_id[v]
            graph[a].append((b,same))
            graph[b].append((a,same))
    needed = sum(1<<to_id[u] for u in low)
    high_mask = sum(1<<to_id[u] for u in high)

    def choose(past,state,reaches):
        if len(past)==n:
            return tuple(past),reaches
        for v in from_id:
            bit = 1<<v
            if bit&state or bit&high_mask and state&needed!=needed:
                continue
            fresh = list(reaches)
            for u,same in graph[v]:
                if not state&(1<<u):
                    continue
                a,b = (u,v) if same else (v,u)
                if fresh[b]&(1<<a):
                    break
                targets = (1<<b)|fresh[b]
                for i,row in enumerate(fresh):
                    if i==a or row&(1<<a):
                        fresh[i]|=targets
            else:
                answer = choose(past+(v,),state|bit,fresh)
                if answer is not None:
                    return answer
        return None

    result = choose((),0,[0]*n)
    if result is None:
        return None
    token,reaches = result
    remaining = set(from_id)
    second = []
    while remaining:
        v = next(v for v in sorted(remaining) if all(not reaches[u]&(1<<v) for u in remaining))
        second.append(from_id[v])
        remaining.remove(v)
    return tuple(from_id[i] for i in token),tuple(second)


def short_path_orders(red,blue,kind):
    ends = {blue[0],blue[-1]}
    short = next(path for path in red if ends<=set(path))
    long = next(path for path in red if path!=short)
    low,high = initials(red)
    for p,c in ((low if low[0] in short else low[::-1]),(high if high[0] in short else high[::-1])):
        if tuple(sorted((p,c))) in edges(blue):
            break
    else:
        raise ValueError("no marked pair supplies the low block")
    v = next(t for t in (short[0],short[-1]) if t!=p)
    d = next(t for t in (long[0],long[-1]) if t!=c)
    B, = restricted((blue,),short)
    first,second = path_pair_orders(long,B)[0]
    if first.index(c)>first.index(d):
        first,second = first[::-1],second[::-1]
    ordinate = {v:F(i) for i,v in enumerate(first)}
    slope = {v:F(i) for i,v in enumerate(second)}
    ordinate[p],slope[p] = ordinate[c]+F(1,4),F(-2)
    ordinate[v] = F(len(long)+1)
    slope[v] = F(-1 if kind=="two_port_path" else -3)
    if kind=="three_support_path":
        u = short[1]
        ordinate[u],slope[u] = F(len(long)+2),F(-1)
    return tuple(sorted(ordinate,key=ordinate.get)),tuple(sorted(slope,key=slope.get))


def certified_replay(red,blue):
    R,B,kind,steps = plan(red,blue)
    if kind in ("two_port_path","three_support_path"):
        order = short_path_orders(R,B,kind)
    else:
        order = order_search(R,B)
    assert order is not None
    for _,removed,old_red,old_blue in reversed(steps):
        order = lift(*order,old_red,old_blue,removed)
    low,high = initials(red)
    first,second = order
    assert preserves(*order,edges(*red),edges(blue))
    assert (max(map(first.index,low))<min(map(first.index,high))
            or max(map(first.index,high))<min(map(first.index,low)))
    return order,[name for name,_,_,_ in steps],kind


def literal_layout(red,blue,orders):
    W = -1
    r,b = edges(*red),edges(blue)
    low,high = initials(red)
    groups = {v:(tuple(sorted(u if w==v else w for u,w in r if v in (u,w)))+((W,) if v in low+high else ()),
                 tuple(sorted(u if w==v else w for u,w in b if v in (u,w))))
              for v in blue}
    groups[W] = low,high
    first,second = orders
    baseline = {u:(F(second.index(u)),F(-1),F(i)) for i,u in enumerate(first)}
    fixed = {W:(F(1),F(0),F(0))}
    placed = dict(fixed)
    for v,line in baseline.items():
        placed[v] = G["regular_near"](line,placed,
            lambda sample:G["orders_valid"](groups,baseline|placed|{v:sample}))
    assert G["generic"](placed) and G["orders_valid"](groups,placed)
    return {"supports_by_equation":placed,**G["literal"](groups,placed)}


def fixture(n,cut,prefix,suffix,wanted,seed):
    red = (tuple(range(cut)),tuple(range(cut,n)))
    R = edges(*red)
    special = (0,cut)
    if all(v not in prefix+suffix for v in special):
        pool = [(v,) for v in range(n) if v not in (*prefix,*suffix,*special)]+[special]
    else:
        pool = [(v,) for v in range(n) if v not in prefix+suffix]
    rng = Random(seed)
    for _ in range(2000):
        rng.shuffle(pool)
        candidate = (*prefix,*(v for row in pool for v in row),*suffix)
        if (not R&edges(candidate) and special in edges(candidate)
                and step(red,candidate)[0]==wanted):
            return red,candidate
    raise ValueError(f"no fixture for {wanted}")


def small_profiles():
    counts = {}
    for n in range(4,7):
        successes = 0
        for cut in range(2,n//2+1):
            red = (tuple(range(cut)),tuple(range(cut,n)))
            R = edges(*red)
            ports = {tuple(sorted(e)) for e in initials(red)}
            for a,b in sorted(R):
                for middle in permutations([x for x in range(n) if x not in (a,b)]):
                    path = (a,*middle,b)
                    B = edges(path)
                    if not R&B and ports&B:
                        assert order_search(red,path) is not None
                        successes+=1
        counts[n] = successes
    return counts


def replay():
    fixtures = {
        "drop_blue_end":(16,8,(2,),(3,)),
        "drop_both_blue_ends":(16,8,(2,4),(1,3)),
        "drop_neighbor_of_protected_end":(16,8,(7,5),(6,)),
        "drop_shifted_pair":(16,8,(7,5),(4,6)),
        "two_port_path":(24,2,(0,2),(1,)),
        "three_support_path":(25,3,(2,0,3),(1,)),
    }
    records = {}
    for index,(wanted,params) in enumerate(fixtures.items()):
        red,blue = fixture(*params,wanted,17071+index)
        order,trace,kind = certified_replay(red,blue)
        records[wanted] = {"red":red,"blue":blue,"orders":order,"shortenings":trace,
                           "terminal":kind,**literal_layout(red,blue,order)}
    return {"base_counts":small_profiles(),"fixtures":records,
            "literal_pairs":sum(case["literal_pairs"] for case in records.values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

"""Rational layouts from circularly ordered blocks, with short chords translated to tangents."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import count, product
from math import factorial
from pathlib import Path
from random import Random
import json
import runpy

HERE = Path(__file__).resolve().parent
CORE = runpy.run_path(str(HERE/"replay.py"))
LAYOUT = CORE["LAYOUT"]


@lru_cache(maxsize=40)
def pi_bounds(terms):
    return CORE["pi_interval"](terms)


@lru_cache(maxsize=2048)
def sin_bounds(angle_over_pi, terms):
    angle_over_pi = (angle_over_pi+1)%2-1
    lo,hi = sorted(p*angle_over_pi for p in pi_bounds(terms))
    mid = (lo+hi)/2
    center = sum((-1)**k*mid**(2*k+1)/factorial(2*k+1) for k in range(terms))
    error = (hi-lo)/2 + F(4**(2*terms),factorial(2*terms))
    scale=2**(2*terms)
    return F(((center-error)*scale)//1,scale),F(-((-(center+error)*scale)//1),scale)


def cos_bounds(angle_over_pi, terms):
    return sin_bounds(F(1,2)+angle_over_pi,terms)


def central(interval):
    return (interval[0]+interval[1])/2


def bounds_cases():
    tested = 0
    for N in (10,11,12,14,19,24,32,48):
        def offset(k):
            if k==3:
                return F(1),F(1)
            if k==N-3:
                return F(-1),F(-1)
            return cos_bounds(F(k,N),16)
        for k,l in product(range(3,N-2),repeat=2):
            delta=2+l-k
            if delta in (0,1,2):
                continue
            x,y = offset(k),offset(l)
            cosine = cos_bounds(F(delta,N),16)
            a = CORE["subtract"](y,CORE["multiply"](x,cosine))
            b = CORE["subtract"](x,CORE["multiply"](y,cosine))
            if delta>0:
                assert a[1]<0<b[0]
            else:
                assert b[1]<0<a[0]
            tested += 1
    return tested


def components(graph):
    unseen=set(graph)
    while unseen:
        start=min(unseen)
        seen={start}
        pending=[start]
        while pending:
            added=set(graph[pending.pop()])-seen
            seen|=added
            pending.extend(added)
        unseen-=seen
        yield seen


def positions(profile):
    owner={ (v,w):(v,i) for v,rows in profile.items() for i,row in enumerate(rows) for w in row }
    assert all((w,v) in owner for v,w in owner)
    graph={b:set() for b in owner.values()}
    for (v,w),b in owner.items():
        graph[b].add(owner[w,v])
    assert all(1<=len(row)<=2 for row in graph.values())
    groups=list(components(graph))
    circles=[part for part in groups if all(len(graph[v])==2 for v in part)]
    if circles and len(groups)>1:
        raise ValueError("the circular method needs paths or a single nonempty component")
    pos={}
    index=0
    for group in groups:
        ends=[v for v in group if len(graph[v])==1]
        place=min(ends or group)
        visited=set()
        while place is not None:
            visited.add(place)
            pos[place]=index
            index+=1
            place=min(graph[place]-visited,default=None)
        assert group==visited
        if not circles:
            index+=2
    return pos,index if circles else max(10,index)


def offset_bound(k,N,terms):
    if k==3 and N==6:
        return F(0)
    if k==3:
        return F(1)
    if k==N-3:
        return F(-1)
    return central(cos_bounds(F(k,N),terms))


def rounded_layout(profile, pos, N, terms):
    raw={}
    grid=2**terms
    for v,blocks in profile.items():
        points=[pos[v,i] for i,row in enumerate(blocks) if row]
        if not points:
            raw[v]=(F(1),F(0),F(0))
            continue
        a=points[0]
        if len(points)==1:
            angle,offset=F(2*a,N),F(1)
        else:
            k=(points[1]-a)%N
            assert 3<=k<=N-3
            angle,offset=F(2*a+k,N),offset_bound(k,N,terms)
        x=central(cos_bounds(angle,terms))
        y=central(sin_bounds(angle,terms))
        raw[v]=tuple(F(round(grid*z),grid) for z in (x,y,-offset))
    return raw


def valid_on_halves(profile, lines):
    for v,blocks in profile.items():
        a,b,c=lines[v]
        if not (a or b):
            return False
        has_two=len(blocks)==2 and all(blocks)
        for i,block in enumerate(blocks):
            for w in block:
                A,B,C=lines[w]
                denominator=a*B-b*A
                if not denominator:
                    return False
                # With the perpendicular foot as origin, the scale factor
                # a^2+b^2 is positive and the oriented tangent is (-b,a).
                numerator=c*(a*A+b*B)-C*(a*a+b*b)
                if has_two and (2*i-1)*numerator*denominator<=0:
                    return False
    return True


def circular_layout(profile, extra=None):
    pos,N=positions(profile)

    def valid(lines):
        return valid_on_halves(profile,lines) and (extra is None or extra(lines))

    for scale in count(0):
        raw=rounded_layout(profile,pos,N,16*(2**scale))
        if valid(raw):
            break
    placed={}
    for v,line in raw.items():
        sign = 1 if next(x for x in line[:2] if x)>0 else -1
        def keep(test):
            return valid(raw|placed|{v:LAYOUT["scaled"](sign,test)})
        test = LAYOUT["regular_near"](line,placed,keep)
        placed[v] = LAYOUT["scaled"](sign,test)
    assert LAYOUT["generic"](placed)
    return placed,N


def euler_completion(profile):
    """Complete free supports as Euler paths, or one Euler circuit."""
    owners = {(v,w):(v,slot if len(blocks)==2 else -1)
              for v,blocks in profile.items() for slot,part in enumerate(blocks) for w in part}
    pairs = [(owners[v,w],owners[w,v]) for v,w in owners if v<w]
    contacts = len(pairs)
    if not contacts:
        return profile
    topology = defaultdict(set)
    for a,b in pairs:
        topology[a].add(b)
        topology[b].add(a)
    groups = list(components(topology))
    odd = [v for v in topology if len(topology[v])%2]
    if len(groups)>1 and any(not set(odd).intersection(group) for group in groups):
        raise ValueError("the prescribed transition system has a separate even component")
    apex = (max(profile)+1,-1)
    for v in sorted(odd):
        pairs.append((v,apex))
    adjacent = defaultdict(list)
    for i,(a,b) in enumerate(pairs):
        adjacent[a].append((i,b))
        adjacent[b].append((i,a))
    stack = [(apex if odd else min(adjacent),-1)]
    visited, loop = set(), []
    while stack:
        v,_ = stack[-1]
        while adjacent[v] and adjacent[v][-1][0] in visited:
            adjacent[v].pop()
        if not adjacent[v]:
            loop.append(stack.pop())
            continue
        e,w = adjacent[v].pop()
        visited.add(e)
        stack.append((w,e))
    loop.reverse()
    assert len(loop)==len(pairs)+1 and loop[0][0]==loop[-1][0]
    completed = defaultdict(list)
    for i,(part,prev) in enumerate(loop[:-1]):
        if part==apex or part[1]!=-1:
            continue
        use = (loop[-1][1] if i==0 else prev,loop[i+1][1])
        local = tuple(b[0] if a==part else a[0] for e in use if e<contacts for a,b in (pairs[e],))
        if local:
            completed[part[0]].append(local)
    out = {v:blocks if len(blocks)==2 else tuple(completed[v]) for v,blocks in profile.items()}
    for v,blocks in out.items():
        assert len(blocks)<=2 and all(len(b)<=2 for b in blocks)
        assert sorted(x for b in blocks for x in b)==sorted(x for b in profile[v] for x in b)
    return out


def word_profile(sequence):
    slots=defaultdict(list)
    for i,v in enumerate(sequence):
        slots[v].append((sequence[i-1],sequence[(i+1)%len(sequence)]))
    assert all(len(row)==2 for row in slots.values())
    assert all(v not in row[0]+row[1] and len(set(row[0]+row[1]))==4 for v,row in slots.items())
    return {v:tuple(row) for v,row in sorted(slots.items())}


def choose_word(n):
    rng=Random(8790121+n)
    source=[i for i in range(n) for _ in range(2)]
    for _ in range(10000):
        rng.shuffle(source)
        try:
            word_profile(source)
            return tuple(source)
        except AssertionError:
            pass
    raise ValueError("no simple carrier for the replay")


def literal(profile, lines):
    # Empty blocks carry no ordering requirement.
    simplified={v:tuple(block for block in rows if block) for v,rows in profile.items()}
    return LAYOUT["literal"](simplified,lines)


def forest(profile, cuts):
    edges={frozenset(e) for e in cuts}
    return {v:tuple(tuple(w for w in row if frozenset((v,w)) not in edges) for row in blocks)
            for v,blocks in profile.items()}


def controls():
    outcome={}
    seven=dict(enumerate(CORE["SEVEN"]))
    lines,N=circular_layout(seven)
    outcome["regular_polygon_control_repaired"] = {"positions":N,**literal(seven,lines)}
    for n in (19,34):
        word=choose_word(n)
        profile=word_profile(word)
        lines,N=circular_layout(profile)
        outcome[f"single_cycle_{n}"]={"positions":N,"cycle_word":word,**literal(profile,lines)}
        if n==19:
            cuts=[(word[i],word[i+1]) for i in (2,7,15,22)]
            new=forest(profile,cuts)
            lines,N=circular_layout(new)
            outcome["several_paths"]={"positions":N,"cuts":cuts,**literal(new,lines)}
    both_types=word_profile(choose_word(13))
    selected={v:(rows if v%3==0 else (rows[0]+rows[1],)) for v,rows in both_types.items()}
    finished=euler_completion(selected)
    lines,N=circular_layout(finished)
    outcome["free_supports_euler_cycle"]={"positions":N,**literal(finished,lines)}
    selected={v:(rows if v%3==0 else (rows[0]+rows[1],)) for v,rows in
              forest(both_types,[(0,both_types[0][0][0]),(1,both_types[1][1][0])]).items()}
    finished=euler_completion(selected)
    lines,N=circular_layout(finished)
    outcome["free_supports_euler_paths"]={"positions":N,**literal(finished,lines)}
    tangent={0:((1,2),()),1:((0,2),()),2:((0,1),())}
    lines,N=circular_layout(tangent)
    outcome["one_block_triangular_cycle"]={"positions":N,**literal(tangent,lines)}
    antipodal={0:((4,1),(2,3)),1:((0,2),()),2:((1,0),()),
               3:((0,4),()),4:((3,0),())}
    lines,N=circular_layout(antipodal)
    assert N==6
    outcome["antipodal_six_slots"]={"positions":N,**literal(antipodal,lines)}
    return outcome


if __name__=="__main__":
    print(json.dumps({"angle_bounds_checked":bounds_cases(),"rational_layouts":controls()},
                     indent=2,sort_keys=True))

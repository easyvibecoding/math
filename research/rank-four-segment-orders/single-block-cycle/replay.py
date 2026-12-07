"""Parity orientations and rational chord witnesses for one block cycle."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import cos, factorial, pi, sin
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
SIGNS = runpy.run_path(str(HERE.parent / "projective-chart" / "parity-replay.py"))
LAYOUT = runpy.run_path(str(HERE.parent / "fixed-free-layouts" / "replay.py"))

SEVEN = (((2,3),(4,5)), ((3,4),(5,6)), ((0,4),(5,6)), ((0,5),(1,6)),
         ((0,2),(1,6)), ((0,2),(1,3)), ((1,3),(2,4)))
RESCUE = ("-1/85","32/137","45/101","121/147","219/154","426/175","859/194",
          "93523/67","-524/135","-331/185","-156/127","-69/88","-54/103","-32/145")


def marked(profile):
    owner = {(i,j): (i,b) for i,row in enumerate(profile) for b,block in enumerate(row) for j in block}
    assert all((j,i) in owner for i,j in owner)
    return owner


def requirements(owner, count):
    """Build the pivot equalities and all triangle edges they use."""
    used, turns = set(), []
    for I in combinations(range(count), 3):
        if any((i,j) not in owner for i,j in combinations(I, 2)):
            continue
        opposite = {k: owner[k,i] != owner[k,j] for k,i,j in
                    ((I[0],I[1],I[2]), (I[1],I[0],I[2]), (I[2],I[0],I[1]))}
        for k in I:
            i,j = (v for v in I if v != k)
            if opposite[i] and opposite[j]:
                turns.append((i,j,k))
                used.update(combinations(I,2))
    return turns, used


def circle_order(size, owner, edges):
    graph = {(v,b): set() for v in range(size) for b in (0,1)}
    for i,j in edges:
        a,b = owner[i,j], owner[j,i]
        graph[a].add(b)
        graph[b].add(a)
    assert max(map(len,graph.values())) <= 2
    unused, ordered = set(graph), []
    while unused:
        tips = [x for x in unused if len(graph[x]) <= 1]
        current = min(tips or unused)
        component, previous = [], None
        while current in unused:
            unused.remove(current)
            component.append(current)
            remaining = graph[current] - {previous}
            previous, current = current, min(remaining, default=None)
        if not tips and (ordered or unused):
            return None
        ordered += component
    return tuple(ordered)


def circle_sign(order, a, b):
    """Orient the adjacent edge forward, reversing when its chords interlace."""
    n = len(order)
    pa,pb = order[a],order[b]
    qa,qb = order[a[0],1-a[1]],order[b[0],1-b[1]]
    turn = (pb-pa)%n
    assert turn in (1,n-1)
    def inside(x):
        return 0 < (x-pa)%n < (qa-pa)%n
    interlace = inside(pb) != inside(qb)
    return 1 if (turn == 1) != interlace else -1


def parity_assignment(profile):
    n = len(profile)
    owners = marked(profile)
    turns, triangle_edges = requirements(owners, n)
    w = circle_order(n,owners,triangle_edges)
    if w is None:
        return None
    p = {a:i for i,a in enumerate(w)}
    oriented = {}
    for (i,j), a in owners.items():
        if i<j:
            s = circle_sign(p,a,owners[j,i]) if (i,j) in triangle_edges else 1
            oriented[i,j],oriented[j,i] = s,-s
    for i,j,k in turns:
        assert oriented[i,k]*oriented[j,k] == (-1)**(owners[k,i][1]+owners[k,j][1])

    # Give all determinant variables an explicit assignment, independently
    # check the original XOR equations, and leave unused bits zero.
    bits = {t:1<<i for i,t in enumerate(combinations(range(n+1),3))}
    chi = {}
    def put(a,b,c,value):
        entry = tuple(sorted((a,b,c)))
        inversions = sum(i>j for i,j in combinations((a,b,c),2))
        canonical = value*(-1)**inversions
        assert chi.setdefault(entry,canonical)==canonical
    for i,j in all_edges(owners):
        s = (-1)**(owners[i,j][1]+owners[j,i][1])*oriented[i,j]
        put(n,i,j,s)
    for v,blocks in enumerate(profile):
        for a,b in product(*blocks):
            s = (-1)**(owners[a,v][1]+owners[b,v][1])
            put(v,a,b,-s*oriented[v,a]*oriented[v,b])
    value = sum(bits[entry] for entry,sign in chi.items() if sign<0)
    comparisons,_ = SIGNS["equations"](profile)
    assert all(((mask&value).bit_count()%2)^c==0 for _,(mask,c) in comparisons)
    return len(triangle_edges)


def all_edges(owners):
    return {tuple(sorted((i,j))) for i,j in owners}


def parity_controls():
    out = {}
    for n in (5,6):
        counts = Counter()
        neighborhoods = [[w for w in range(n) if w!=v and (n==5 or w!=v^1)] for v in range(n)]
        for p in SIGNS["profiles"](neighborhoods):
            owners = marked(p)
            eligible = parity_assignment(p)
            complete_cycle = circle_order(n,owners,all_edges(owners)) is not None
            if complete_cycle:
                assert eligible is not None
                counts["single_cycle"] += 1
            elif eligible is not None:
                counts["triangle_edge_paths_after_deletion"] += 1
            else:
                counts["outside_criterion"] += 1
        out[str(n)] = dict(counts)
    with_unused_cycle = (((1,),(2,)), ((0,),(2,)), ((0,1),(3,)), ((4,6),(2,)),
                         ((3,5),()), ((4,6),()), ((3,5),()))
    owners = marked(with_unused_cycle)
    assert circle_order(7,owners,all_edges(owners)) is None
    retained = parity_assignment(with_unused_cycle)
    assert retained == 3
    out["unused_cycle_control"] = {"full_edges":len(all_edges(owners)),
                                   "triangle_edges":retained}
    p = tuple((((v-1)%7,(v+1)%7),((v-2)%7,(v+2)%7)) for v in range(7))
    assert parity_assignment(p) is None
    assert SIGNS["parity"](SIGNS["equations"](p)[0])[1]
    return out


def conic(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def chords(w, points):
    locations = dict(zip(w,points,strict=True))
    return {v:LAYOUT["through"](locations[v,0],locations[v,1]) for v,_ in w}


def atan_interval(inverse, terms=16):
    assert terms%2 == 0
    x = F(1,inverse)
    lower = sum((-1)**i*x**(2*i+1)/F(2*i+1) for i in range(terms))
    return lower, lower + x**(2*terms+1)/(2*terms+1)


def pi_interval(terms=16):
    a,b = atan_interval(5,terms),atan_interval(239,terms)
    return 16*a[0]-4*b[1],16*a[1]-4*b[0]


@lru_cache(maxsize=128)
def sine_interval(offset, length):
    a,b = sorted(p*F(offset,length) for p in pi_interval())
    midpoint = (a+b)/2
    v = sum((-1)**i*midpoint**(2*i+1)/factorial(2*i+1) for i in range(20))
    error = (b-a)/2 + F(4**40,factorial(40))
    return v-error, v+error


def multiply(X,Y):
    z = [a*b for a,b in product(X,Y)]
    return min(z),max(z)


def subtract(X,Y):
    return X[0]-Y[1],X[1]-Y[0]


def ratio(X,Y):
    assert Y[0]*Y[1]>0
    return multiply(X,(1/Y[1],1/Y[0]))


def regular_defect(w):
    position = {b:i for i,b in enumerate(w)}
    def contact_parameter(support, other):
        p,q = (position[support,i] for i in (0,1))
        a,b = (position[other,i] for i in (0,1))
        def value(k):
            return multiply(sine_interval(k-a,len(w)),sine_interval(k-b,len(w)))
        x,y = value(p),value(q)
        return ratio(x,subtract(x,y))
    E, R, S = (contact_parameter(1,i) for i in (3,5,6))
    r,s = subtract(R,E),subtract(S,E)
    assert r[0]>0>s[1]
    def outward(X):
        lo,hi = X
        return [str(F(lo*1000//1,1000)), str(F(-(-hi*1000//1),1000))]
    return {"support":1, "parameter_5_minus_3":outward(r), "parameter_6_minus_3":outward(s)}


def chord_control():
    owners = marked(SEVEN)
    w = circle_order(len(SEVEN),owners,all_edges(owners))
    assert w is not None
    w = w[:1] + w[:0:-1]
    # Stereographic parameter descends through the cut just once.
    T = tuple(map(F,RESCUE))
    assert sum(a>b for a,b in zip(T,T[1:]+T[:1]))==1
    rescued = chords(w,list(map(conic,T)))
    assert LAYOUT["generic"](rescued) and LAYOUT["orders_valid"](dict(enumerate(SEVEN)),rescued)
    return {"word":w,"regular_polygon":regular_defect(w),
            "rational_same_word":LAYOUT["literal"](dict(enumerate(SEVEN)),rescued)}


def cyclic_distance(i,j,N):
    return min((i-j)%N,(j-i)%N)


def modular_word(h):
    g = 2*h+1
    N = 2*g*h
    part = [(i*(1-2*g)+g)%N for i in range(N)]
    assert all(part[part[i]]==i and i!=part[i] for i in range(N))
    label = {i:k for k,i in enumerate(i for i in range(N) if i<part[i])}
    word = tuple((label[i],0) if i<part[i] else (label[part[i]],1) for i in range(N))
    degree = N//2
    profile = [[None,None] for _ in range(degree)]
    separation = N
    for i,(v,b) in enumerate(word):
        j=(i+1)%N
        profile[v][b] = (word[(i-1)%N][0],word[j][0])
        separation = min(separation, cyclic_distance(i,part[j],N),
                         cyclic_distance(j,part[i],N),cyclic_distance(part[i],part[j],N))
    assert all(len({x for block in row for x in block})==4 for row in profile)
    assert separation>=g-1 and 28*(g-1)**2>22*N
    return profile,word,separation


def modular_control(h):
    profile,w,separation = modular_word(h)
    # Rounded trigonometric proposals only initialize the rational layout.
    # All intersection orders and point--segment pairs below are exact.
    grid=2**32
    points=[tuple(F(round(grid*v),grid) for v in (cos(2*pi*i/len(w)),sin(2*pi*i/len(w))))
            for i in range(len(w))]
    candidate = chords(w,points)
    rows = dict(enumerate(profile))
    assert LAYOUT["orders_valid"](rows,candidate)
    placed = {}
    for v,line in candidate.items():
        def keep(test):
            return LAYOUT["orders_valid"](rows,candidate | placed | {v:test})
        placed[v] = LAYOUT["regular_near"](line,placed,keep)
    assert LAYOUT["generic"](placed)
    return {"minimum_cross_distance":separation,**LAYOUT["literal"](rows,placed)}


def tangent_layout(n):
    profile = {v: (((v-2)%n,(v-1)%n),((v+1)%n,(v+2)%n)) for v in range(n)}
    packed = tuple(profile.values())
    owner = marked(packed)
    assert circle_order(n,owner,all_edges(owner)) is not None
    assert all((a,b) in owner for row in packed for a,b in row)
    grid=2**32
    raw = {v:(F(round(grid*cos(2*pi*v/n)),grid),
              F(round(grid*sin(2*pi*v/n)),grid),F(-1)) for v in profile}
    assert LAYOUT["orders_valid"](profile,raw)
    placed = {}
    for v,line in raw.items():
        def keep(test):
            return LAYOUT["orders_valid"](profile,raw | placed | {v:test})
        placed[v] = LAYOUT["regular_near"](line,placed,keep)
    assert LAYOUT["generic"](placed)
    return profile, placed

def tangent_square(n):
    return LAYOUT["literal"](*tangent_layout(n))

def main():
    controls = {"parity":parity_controls(),"fixed_geometry_control":chord_control(),
                "modular_family":{h:modular_control(h) for h in (2,3,4)},
                "fully_blocked_squares":{n:tangent_square(n) for n in (7,12,23)}}
    print(json.dumps(controls,indent=2,sort_keys=True))


if __name__=="__main__":
    main()

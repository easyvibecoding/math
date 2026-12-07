"""Exact one-sided virtual-corner check on a four-contact matching."""
from fractions import Fraction as Q
from itertools import combinations, count
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
dir = HERE.parent
sys.path.insert(0, str(dir))
RAYS = runpy.run_path(str(dir / "ray-glue-replay.py"))
GEO = RAYS["LAYOUT"]
at, sub = RAYS["at"], RAYS["subtract"]
edge = lambda a,b: tuple(sorted((a,b)))


def line_columns(old,new,epsilon,point):
    weights = list(RAYS["barycentric"](old,point))
    weights[1:] = [epsilon*x for x in weights[1:]]
    den = sum(weights)
    assert den > 0
    return tuple(sum(x*y for x,y in zip(weights,c,strict=True))/den
                 for c in zip(*new,strict=True))


def cut_contact(layout,a,b):
    return at(layout[a],RAYS["contact"](layout[a],layout[b])[0])


def point_with_gap(layout,a,reference,free=0):
    marks = [RAYS["contact"](layout[a],layout[b])[0] for b in reference]
    return at(layout[a],max(marks,default=Q(0))+1+free)


def build_side(n,base,removed):
    vertices = tuple(f"{base}{i:02}" for i in range(n))
    edges = {edge(vertices[i],vertices[(i+d)%n]) for i in range(n) for d in (1,2)}
    deleted = [edge(vertices[i],vertices[j]) for i,j in removed]
    assert set(deleted) <= edges
    layout = {u:((Q(0),Q(i*i)),(Q(1),Q(i))) for i,u in enumerate(vertices,1)}
    return vertices,edges-set(deleted),layout


def run(target_n, source_n):
    ids, target_edges, left = build_side(target_n,"L",((0,2),(3,5)))
    receivers = tuple(ids[i] for i in (0,2,3,5))
    cap = edge(*receivers[:2])
    if source_n == 4:
        right = RAYS["old_lines"]("R",((2,1),(-1,3),(-3,-1),(1,-2)))
        ports = tuple(right)
        source_edges = set(combinations(ports,2))
    else:
        names,source_edges,right = build_side(source_n,"R",((0,2),(3,5)))
        ports = tuple(names[i] for i in (0,2,5,3))
    cut = set(zip(receivers,ports,strict=True))
    profile = {}
    for piece,edges,own,other in ((left,target_edges,receivers,ports),
                                  (right,source_edges,ports,receivers)):
        for u in piece:
            nodes = [b if u==a else a for a,b in edges if u in (a,b)]
            if u not in own:
                order = sorted(nodes,key=lambda w:RAYS["contact"](piece[u],piece[w])[0])
                profile[u] = (tuple(order[:2]),tuple(order[2:]))
                continue
            k = own.index(u)
            external = other[k]
            if piece is left and u in cap:
                pseudo = cap[1-k]
                order = sorted(nodes+[pseudo],key=lambda w:RAYS["contact"](piece[u],piece[w])[0])
                profile[u] = tuple(tuple(external if x==pseudo else x for x in row)
                                   for row in (order[:2],order[2:]))
            else:
                order = sorted(nodes,key=lambda w:RAYS["contact"](piece[u],piece[w])[0])
                profile[u] = (tuple(order[:2]),(order[-1],external))
    P = cut_contact(left,*cap)
    C,D = (point_with_gap(left,a,[w for row in profile[a] for w in row if w in left],step)
           for a,step in zip(receivers[2:],(Q(1,3),Q(1,5)),strict=True))
    one,two = (point_with_gap(right,a,[w for row in profile[a] for w in row if w in right],step)
               for a,step in zip(ports[:2],(Q(1,7),Q(1,11)),strict=True))
    points = RAYS["old_points"](right) | {one,two}
    for h in count(2):
        location = [at(right[a],Q(2**h)) for a in ports[2:]]
        old = one,*location
        if all(RAYS["barycentric"](old,p)[0]>0 for p in points):
            break
    lam,mu,nu = RAYS["barycentric"](old,two)
    # A linear evaluation of receiver 2 on an affine point.
    ev = lambda p: RAYS["det"](left[receivers[1]][1],sub(p,P))
    d1 = left[receivers[0]][1]
    coeff = RAYS["det"](left[receivers[1]][1],d1)
    assert coeff != 0 and lam>0
    for j in range(2,80):
        eps = Q(1,2**j)
        offset = -eps*(mu*ev(C)+nu*ev(D))/(lam*coeff)
        target = RAYS["add"](P,RAYS["scale"](offset,d1)),C,D
        if RAYS["area"](target) == 0:
            continue
        if any(sum(c*w for c,w in zip((Q(1),eps,eps),RAYS["barycentric"](old,p),strict=True))<=0
               for p in points):
            continue
        placed = {}
        for u,(p,d) in right.items():
            e,f = [line_columns(old,target,eps,t) for t in (p,RAYS["add"](p,d))]
            placed[u] = e,sub(f,e)
        merging = left | placed
        if not RAYS["generic"](merging.values()):
            continue
        lines = {u:GEO["through"](p,RAYS["add"](p,d)) for u,(p,d) in merging.items()}
        if not GEO["orders_valid"](profile,lines):
            continue
        marks = (target[0],line_columns(old,target,eps,two),C,D)
        assert all(cut_contact(merging,x,y) == p for x,y,p in zip(receivers,ports,marks,strict=True))
        assert all(merging[x] == left[x] for x in left)
        break
    else:
        raise AssertionError("no rational placement at 78 tested precision levels")
    paths = []
    for e,f in combinations(combinations(range(4),2),2):
        if set(e) & set(f):
            continue
        if all(edge(receivers[i],receivers[j]) not in target_edges and
               edge(ports[i],ports[j]) not in source_edges for i,j in (e,f)):
            paths.append((e,f))
    return {"source":source_n,"target":target_n,"far_exponent":h,"weight_exponent":j,
            "matching_cap_pairs":paths,"literal":GEO["literal"](profile,lines),
            "anchors":[list(map(str,p)) for p in marks]}


if __name__ == "__main__":
    print(json.dumps([run(i,j) for i,j in ((7,4),(7,9),(11,4),(15,13))],indent=2,sort_keys=True))

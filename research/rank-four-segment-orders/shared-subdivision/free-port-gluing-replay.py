"""Rational controls for disjoint pieces joined by a small matching of ports."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import json
import runpy

HERE=Path(__file__).resolve().parent
prior=runpy.run_path(str(HERE/'double-blocked-replay.py'))
widen=runpy.run_path(str(HERE/'blocked-replay.py'))['widen_singletons']
helper=prior['prior']
edge,line,literal,read_back,verify,orders_valid,layout=(
    helper[k] for k in ('edge','line','literal','read_back','verify_intersections',
                        'orders_valid','receiving_layout')
)


def piece(mode, names):
    labels = {str(i):names[i] for i in range(4)} | {'W':names[4]}
    groups = ((0,1),(2,3)) if mode==0 else ((0,2),(1,3))
    red = {(0,1),(2,3)}
    blue = {(0,2),(1,2),(1,3)}
    first, second = prior['small_orders'](4,groups,red,blue)
    groups = tuple(tuple(map(str,g)) for g in groups)
    red,blue = ({edge(str(a),str(b)) for a,b in es} for es in (red,blue))
    rows = {v:(tuple(w for w in '0123' if edge(v,w) in red)+('W',),
               tuple(w for w in '0123' if edge(v,w) in blue)) for v in '0123'}
    rows['W'] = groups
    marks = red|blue|{edge(v,'W') for v in '0123'}
    raw = layout(rows,marks,groups,red,blue,tuple(map(str,first)),tuple(map(str,second)))
    return ({labels[v]:eq for v,eq in raw.items()},
            {labels[v]:tuple(tuple(labels[w] for w in row) for row in rs) for v,rs in rows.items()},
            {edge(labels[a],labels[b]) for a,b in marks})


def add_auxiliary(lines, label):
    for i in range(1,100):
        maybe = lines | {label:(F(i),F(1),F(i*i))}
        try:
            verify(maybe)
            return maybe
        except ValueError:
            continue
    raise ValueError('the test had no generic auxiliary support')


def affine(source,target):
    s0,s1,s2 = source
    p0,p1,p2 = target
    a,b = s1[0]-s0[0],s2[0]-s0[0]
    c,d = s1[1]-s0[1],s2[1]-s0[1]
    denominator = a*d-b*c
    if not denominator or (p1[0]-p0[0])*(p2[1]-p0[1])==(p2[0]-p0[0])*(p1[1]-p0[1]):
        raise ValueError('the selected port triangles must be noncollinear')

    def move(point):
        x,y = point[0]-s0[0],point[1]-s0[1]
        u,v = (d*x-b*y)/denominator,(a*y-c*x)/denominator
        return tuple(p0[i]+u*(p1[i]-p0[i])+v*(p2[i]-p0[i]) for i in (0,1))

    return move


def line_points(eq):
    a,b,c = eq
    if b:
        return (F(0),-c/b),(F(1),(-a-c)/b)
    return (-c/a,F(0)),(-c/a,F(1))


def points_at(ports, lines, near, rng):
    out = []
    for v in ports:
        if v in near:
            p = near[v]
        else:
            p = line_points(lines[v])[0]
        a,b,_ = lines[v]
        step = F(rng.randint(1,511),2**22)
        out.append((p[0]+step*b,p[1]-step*a))
    return out


def glued(left,right,crossed,arity):
    l,lr,le = piece(left,'ABCDW')
    r,rr,re = piece(right,'EFGHZ')
    lc,rc = verify(l),verify(r)
    lp = ('A','D','I')
    rp = ('H','E','J') if crossed else ('E','H','J')
    l = add_auxiliary(add_auxiliary(l,'I'),'K')
    r = add_auxiliary(add_auxiliary(r,'J'),'L')
    ls = {'A':lc['A']['C'],'D':lc['B']['D']}
    rs = {'E':rc['E']['G'],'H':rc['F']['H']}
    rng = Random(2702)
    for _ in range(256):
        p = points_at(lp,l,ls,rng)
        q = points_at(rp,r,rs,rng)
        try:
            move = affine(q,p)
            combined = l | {v:line(*(move(x) for x in line_points(eq))) for v,eq in r.items()}
            intersections = verify(combined)
        except ValueError:
            continue
        rows = lr|rr
        new = []
        for i,(a,b) in enumerate(zip(lp,rp,strict=True)):
            if intersections[a][b]!=p[i]:
                raise ValueError('the map moved a matched contact')
            if i>=arity:
                del combined[a]
                del combined[b]
                del combined['K']
                del combined['L']
                continue
            new.append(edge(a,b))
            if i<2:
                for v,w in ((a,b),(b,a)):
                    first,second = rows[v]
                    rows[v] = (first,(*second,w))
            else:
                rows[a] = ((b,'K'),)
                rows[b] = ((a,'L'),)
                rows['K'] = ((a,),)
                rows['L'] = ((b,),)
                new.extend((edge(a,'K'),edge(b,'L')))
        marks = le|re|set(new)
        if not orders_valid(combined,marks,rows):
            continue
        return {'contacts':new,'lines':{v:list(map(str,eq)) for v,eq in sorted(combined.items())},
                'literal_pairs':read_back(widen(literal(combined,marks,rows),combined))}
    raise ValueError('the control could not find a rational affine alignment')


if __name__=='__main__':
    checks={f'{l}/{r}/{int(crossed)}/{arity}':glued(l,r,crossed,arity)
            for l,r,crossed,arity in product((0,1),(0,1),(False,True),(2,3))}
    print(json.dumps(checks,sort_keys=True,separators=(',',':')))

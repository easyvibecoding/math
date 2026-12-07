"""Reproduce two independent rational boundary controls for the virtual-corner lemma."""

from fractions import Fraction as F
from itertools import combinations

def pt(x, y):
    return F(x), F(y)

def sub(p, q):
    return p[0] - q[0], p[1] - q[1]

def det(p, q):
    return p[0]*q[1] - p[1]*q[0]

def line(p, q):
    dx, dy = sub(q, p)
    assert (dx, dy) != (0, 0)
    return -dy, dx, dy*p[0] - dx*p[1]

def at(l, p):
    a, b, c = l
    return a*p[0] + b*p[1] + c

def meet(l, m):
    a, b, c = l
    d, e, f = m
    den = a*e - b*d
    assert den, ('parallel', l, m)
    return (b*f-c*e)/den, (c*d-a*f)/den

def slope(m, b):
    return F(m), F(-1), F(b)

def edge(i, j):
    return tuple(sorted((i, j)))

def generic(ls):
    for i, j in combinations(ls, 2):
        p = meet(ls[i], ls[j])
        assert all(at(ls[k], p) for k in ls if k not in (i, j)), ('concurrent', i, j, p)

def between(p, a, b):
    return det(sub(p, a), sub(b, a)) == 0 and all(min(x, y) <= z <= max(x, y) for z,x,y in zip(p,a,b))

B = {4: slope(1,0), 5: slope(5,6), 6: slope(F(1,2), F(-1,2)), 7: slope(F(3,2),1)}
S = (pt(0,0), pt(-1,1), pt(1,0), pt(0,1))
corners = (0, 1)
crosses = [(i,i+4) for i in range(4)]
b_edges = list(combinations(B, 2))
old_b = {e: meet(*(B[i] for i in e)) for e in b_edges}
generic(B)
for i,s in zip(B,S):
    assert at(B[i], s) == 0
    assert all(at(B[j],s) for j in B if i!=j)
assert min(F(1)-p[0]-p[1] for p in [*old_b.values(), *S[:2]]) == 1

def check(q):
    P, C, D = pt(0,0), pt(2,1), pt(-1,1+q)
    eps = F(1,10)
    u = -eps*q/2
    Pu = u, 2*u
    assert det(sub(C,Pu),sub(D,Pu)) > 0
    def denominator(p):
        x,y = p
        return 1-x-y+eps*(x+y)
    def image(p):
        x,y=p
        lam = 1-x-y
        h=denominator(p)
        assert h>0
        return ((lam*Pu[0] + eps*(x*C[0] + y*D[0]))/h,
                (lam*Pu[1] + eps*(x*C[1] + y*D[1]))/h)
    assert min(denominator(p) for p in [*old_b.values(),*S]) == eps
    A = {0:slope(2,0),1:slope(0,0),2:slope(-1,3),3:slope(F(-1,2),F(1,2)+q)}
    generic(A)
    assert meet(A[0], A[1]) == P
    pa = [image(s) for s in S]
    assert pa[0] == Pu and pa[1][1] == 0 and pa[2:] == [C, D]
    assert all(at(A[i],p)==0 for i,p in enumerate(pa))
    Bb = {i: line(pa[i-4],image(next(p for e,p in old_b.items() if i in e))) for i in B}
    generic(Bb)
    assert all(meet(Bb[i],Bb[j]) == image(p) for (i,j),p in old_b.items())
    coincidences = [(i,j) for i,j in crosses if det(A[i][:2],Bb[j][:2]) == 0]
    if q==0:
        assert (0,4) in coincidences and pa[0] == P

    # Explicit rational, independent pivots about the four prescribed contacts.
    slope_perturbations = (F(1,997),F(3,997),F(7,997),F(9,997))
    AA = {}
    for i,p in enumerate(pa):
        a,b,c = A[i]
        m = -a/b + slope_perturbations[i]
        AA[i] = slope(m, p[1] - m*p[0])
    lines = AA | Bb
    generic(lines)
    assert all(meet(AA[i],Bb[j]) == pa[i] for i,j in crosses)
    assert meet(AA[0],AA[1]) not in pa
    a_edges = list(combinations(A,2))
    marks = {e: meet(*(lines[i] for i in e)) for e in [*a_edges,*b_edges,*crosses]}
    blocks = {
        0: [[edge(0,4),corners],[edge(0,2),edge(0,3)]],
        1: [[edge(1,5),corners],[edge(1,2),edge(1,3)]],
        2: [[edge(2,6),edge(2,0)],[edge(2,1),edge(2,3)]],
        3: [[edge(3,7),edge(3,0)],[edge(3,1),edge(3,2)]],
    }
    for i in B:
        internal = sorted((e for e in old_b if i in e), key=lambda e:old_b[e][0])
        assert S[i-4][0] > old_b[internal[-1]][0]
        blocks[i] = [internal[:2], [internal[-1],edge(i,i-4)]]
    segments = []
    points = set(marks.values())
    assert len(points)==16
    for i,l in lines.items():
        groups = [[marks[e] for e in g] for g in blocks[i]]
        axis = 0 if l[1] else 1
        ordered = sorted(groups,key=lambda g: min(p[axis] for p in g))
        left = max(ordered[0], key=lambda p:p[axis])
        right = min(ordered[1], key=lambda p:p[axis])
        assert left[axis] < right[axis], (i,left,right)
        private = []
        for j in range(1,89):
            p = tuple(((89-j)*x+j*y)/89 for x,y in zip(left,right))
            if all(at(lines[k],p) for k in lines if i!=k):
                private.append(p)
                if len(private)==2:
                    break
        assert len(private)==2 and not (set(private) & points)
        points.update(private)
        for group in groups:
            members = set(group + private)
            endpoints = sorted(members,key=lambda p:p[axis])
            segments.append((endpoints[0],endpoints[-1],members))
    assert len(points)==32 and len(segments)==16
    assert all(len(M)==4 for _,_,M in segments)
    assert all(sum(z in M for _,_,M in segments)==2 for z in points)
    for z in points:
        for a,b,M in segments:
            assert between(z,a,b) == (z in M), (z,a,b,M)
    print(f'q={q} u={u} source_min_den={eps} initial_coincidences={coincidences}')
    print(f'ports={pa}; old corner after pivot={meet(AA[0],AA[1])}; {len(points)*len(segments)} incidences checked')

check(F(0))
check(F(1,5))


# Exact control for the isolated-source chart boundary.
def h(p, epsilon):
    return 1 - (1 - epsilon) * sum(p)

line_endpoints = (pt(F(10, 9), 0), pt(0, F(10, 9)))
assert [h(p, F(1, 10)) for p in line_endpoints] == [0, 0]
assert [h(p, F(1, 11)) for p in line_endpoints] == [F(-1, 99)] * 2
print("isolated x + y = 10/9: h = 0 at epsilon 1/10, h = -1/99 at epsilon 1/11")

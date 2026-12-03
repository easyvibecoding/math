"""Find rational unit-triangle witnesses after deleting the inf/point-6 ray."""
from itertools import product
from fractions import Fraction
from math import gcd, isqrt
from verify import cross, check_exact, matches_to_graph

matches = (('1','368'), ('2','456'), ('3','167'), ('4','269'), ('6','1234'))
V, E = matches_to_graph(matches)
E = {e for e in E if '6' not in e}
first = ((1,0,0),(0,1,0),(0,0,1))
external = ('1','159','9','4','478','8')

def rotation(a,b,c,d):
    """Columns of an integer-scaled quaternion rotation."""
    return ((a*a+b*b-c*c-d*d, 2*(b*c+a*d), 2*(b*d-a*c)),
            (2*(b*c-a*d), a*a-b*b+c*c-d*d, 2*(c*d+a*b)),
            (2*(b*d+a*c), 2*(c*d-a*b), a*a-b*b-c*c+d*d))

def eig(M):
    a,b,c,d = M
    disc = (a-d)**2+4*b*c
    if disc<0 or isqrt(disc)**2!=disc: return
    for sign in (1,-1):
        lam=Fraction(a+d+sign*isqrt(disc),2)
        if b:
            yield b, lam-a
        elif c:
            yield lam-d, c
        elif a!=d:
            yield (1,0) if lam==a else (0,1)
        else:
            for j in (0,1,2,3,4,5):
                yield (1,j)

def reduce(v):
    divisor=gcd(*v)
    return tuple(x//divisor for x in v) if divisor else v

def solve(limit):
    for aa in product(range(-limit,limit+1),repeat=4):
        if aa[0]<0 or gcd(*aa)!=1:
            continue
        second=rotation(*aa)
        if any(not any(cross(v,u)) for v in first for u in second):
            continue
        cap={'2':first[0], '5':first[1], '258':first[2],
             '3':second[0],'7':second[1], '379':second[2]}
        # Start at the neighbour of cap 5, then close the cycle in path order.
        order=external[1:]+external[:1]
        caps=tuple(cap[i] for i in ('5','379','2','7','258','3'))
        end=[]
        for v in (first[0],first[2]):
            for c in caps[1:]+caps[:1]:
                v=cross(c,v)
            end.append(v)
        a,_,c=end[0]
        b,_,d=end[1]
        for x,z in eig((a,b,c,d)):
            v=reduce(tuple(int(q) for q in (2*x,0,2*z)))
            vectors=dict(cap)
            for vtx,c in zip(order,caps,strict=True):
                if vtx!=order[0]:
                    v=cross(c,v)
                vectors[vtx]=v
            try: check_exact(vectors,E)
            except AssertionError: continue
            return aa,{k:reduce(v) for k,v in vectors.items()}

if __name__ == '__main__':
    import json, sys
    candidate=solve(int(sys.argv[1]) if len(sys.argv)>1 else 5)
    print(json.dumps({"quaternion":candidate[0], "vectors":candidate[1]} if candidate else None,indent=2))

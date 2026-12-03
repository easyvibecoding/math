"""Exact algebraic searches for rational witnesses of the three core edge orbits."""
from itertools import product
from math import gcd, isqrt
from verify import cross, dot, check_exact, witness_13, primitive

V, EDGES = witness_13()
e1, e2, e3 = (1,0,0),(0,1,0),(0,0,1)


def projection(v,n):
    nn=dot(n,n)
    vn=dot(v,n)
    return tuple(nn*x-vn*y for x,y in zip(v,n,strict=True))


def vectors(r,s,q,rule):
    left_line=cross(r,q)
    nine=cross(s,left_line)
    line159=cross(nine,e2)
    line478=cross(s,q)
    eight=cross(line478,e3)
    one,h=rule(r,s,eight,line159)
    return {'1':one, '2':e1, '3':r, '4':s, '5':e2, '6':h, '7':q, '8':eight,
            '9':nine, '159':line159, '258':e3, '379':left_line, '478':line478}


def valid(vec,name,faithful):
    try: check_exact(vec,EDGES-{name},faithful=faithful)
    except AssertionError: return None
    return {v:primitive(xs) for v,xs in vec.items()}


def ranges(B,length):
    for r in product(range(-B,B+1),repeat=length):
        if gcd(*r) == 1:
            yield r


def delete13(B):
    for a,b,c in ranges(B,3):
        N=a*a+b*b+c*c
        root=isqrt(N)
        if root**2!=N or a*b*c==0:
            continue
        r=(a,b,c)
        s=(0,b,c)
        for sign in (1,-1):
            q=cross(r,(-sign*root*c,-b*c,b*b))
            def rule(r,s,eight,l159):
                h=cross(e1,s)
                return cross(h,eight),h
            ret=valid(vectors(r,s,q,rule),('1','3'),True)
            if ret: return ret


def delete16(B):
    for a,b,c in ranges(B,3):
        if a*b*c==0:
            continue
        N=a*a+b*b+c*c
        disc=a*a*N*N-4*b*b*c*c*N
        if disc<0 or isqrt(disc)**2!=disc:
            continue
        r=(a,b,c)
        s=(0,b,c)
        for sign in (1,-1):
            num=-a*N+sign*isqrt(disc)
            denom=2*b*c
            q=cross(r,(-num,-c*denom,b*denom))
            def rule(r,s,eight,l159):
                return cross(eight,l159),cross(e1,s)
            ret=valid(vectors(r,s,q,rule),('1','6'),True)
            if ret: return ret


def delete26(B):
    for a,b,c in ranges(B,3):
        if a==0:
            continue
        r=(a,b,c)
        L1s=[]
        for d,e in ranges(B,2):
            s=(0,d,e)
            X,Y,Z=projection(s,r)
            L=b*d+c*e
            E=(X*e,Y*e,-Y*d)
            F=(-Z*L,-X*d*c+Z*a*d,X*d*b+Z*a*e)
            Q=cross(r,E)
            if dot(Q,F):
                continue
            def rule(r,s,eight,l159):
                one=projection(s,r)
                return one,cross(one,r)
            ret=valid(vectors(r,s,Q,rule),('2','6'),True)
            if ret: return ret


if __name__=='__main__':
    import json, sys
    B=int(sys.argv[1]) if len(sys.argv)>1 else 7
    print(json.dumps({n:f(B) for n,f in [('1-3',delete13),('1-6',delete16),('2-6',delete26)]},indent=2))

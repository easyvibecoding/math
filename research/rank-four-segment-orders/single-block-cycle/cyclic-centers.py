"""Exact rational centers for a cycle with open four-direction requirements."""

from fractions import Fraction as F
from itertools import combinations, count
from math import prod


def dot(a, b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def cross(a, b):
    x,y,z = a
    u,v,w = b
    return (y*w-z*v,z*u-x*w,x*v-y*u)


def affine(p):
    return (p[0]/p[2],p[1]/p[2])


def ray_ratio(line, pair):
    a,b = pair
    return dot(line,a)/dot(line,b)


def between_ratio(incoming, outgoing, pair):
    return ray_ratio(outgoing,pair)/ray_ratio(incoming,pair)


def packed(p):
    return (*p,F(1))


def generic_points(points):
    return (bool(all(p[2] for p in points)) and len({p[0]/p[2] for p in points})==len(points)
            and all(dot(a,cross(b,c)) for a,b,c in combinations(points,3)))


def line_at_ratio(pair, t):
    return tuple(a-t*b for a,b in zip(*pair,strict=True))


def closed_product_values(bands):
    signs = [1 if target>0 else -1 for _,target,_ in bands]
    if prod(signs)<0:
        raise ValueError("the prescribed ratio intervals have negative product")
    intervals = [tuple(sorted((abs(a),abs(b)))) for a,_,b in bands]
    if not prod(a for a,b in intervals)<1<prod(b for a,b in intervals):
        raise ValueError("the prescribed ratio intervals exclude product one")
    lo,hi = F(0),F(1)
    bound_lo,bound_hi = intervals[-1]
    while True:
        t = (lo+hi)/2
        rest = [a+t*(b-a) for a,b in intervals[:-1]]
        last = 1/prod(rest)
        if bound_lo<last<bound_hi:
            return [sg*z for sg,z in zip(signs,rest+[last],strict=True)]
        if last>=bound_hi:
            lo=t
        else:
            hi=t


def cycle_centers(low_pairs,bands,prior):
    """The first vertex can be free, or its two poles differ from the last pair.

    A band is (strict lower, preferred, strict upper). A free vertex uses None.
    The identical-pair case requires a product-one choice in the bands.
    """
    low = [None if p is None else tuple(map(packed,p)) for p in low_pairs]
    older = list(map(packed,prior))
    n = len(low)
    assert n>=3 and len(bands)==n
    assert all(h is None or h[0]<h[1]<h[2] for h in bands)
    identical = all(p==low[0] for p in low) and low[0] is not None
    if bands[0] is not None and not identical:
        assert set(low[0])!=set(low[-1])
    preferred = (closed_product_values(bands) if identical
                 else [None if h is None else h[1] for h in bands])

    def usable(line, neighbors):
        return (any(line[:2]) and all(dot(line,p) for p in older)
                and all(cross(line,l)[2] for l in neighbors))

    def pencil(pose, neighbors):
        for i in count(1):
            q = (F(i),F(i*i),F(1))
            line = (F(i),F(-1),F(i*i)) if pose is None else cross(pose,q)
            if usable(line,neighbors):
                return line

    guides = [pencil(None,[])]
    for i in range(1,n-1):
        incoming = guides[-1]
        pose = (None if preferred[i] is None
                else line_at_ratio(low[i],preferred[i]*ray_ratio(incoming,low[i])))
        guides.append(pencil(pose,[incoming]))
    if preferred[0] is None or identical:
        if preferred[-1] is None:
            pose = None
        else:
            pose = line_at_ratio(low[-1],preferred[-1]*ray_ratio(guides[-1],low[-1]))
        guides.append(pencil(pose,[guides[-1],guides[0]]))
    else:
        # This branch only occurs when both ends have genuine bands.
        before,after = guides[-1],guides[0]
        for nudge in count(1):
            # A growing exact grid in two genuinely independent open intervals.
            m = nudge+2
            choices = [[a+(b-a)*F(k,m) for k in range(1,m)]
                       for a,_,b in (bands[-1],bands[0])]
            result = None
            for u in choices[0]:
                a = line_at_ratio(low[-1],u*ray_ratio(before,low[-1]))
                for v in choices[1]:
                    b = line_at_ratio(low[0],ray_ratio(after,low[0])/v)
                    candidate = cross(a,b)
                    if usable(candidate,[before,after]):
                        result=candidate
                        break
                if result is not None:
                    break
            if result is not None:
                guides.append(result)
                break

    # A generic pencil of guide arrays is enough: at its other endpoint
    # all center degeneracy polynomials are nonzero.
    alternate = []
    for i in count(1):
        p = (F(i),F(i*i),F(1))
        if generic_points(older+alternate+[p]):
            alternate.append(p)
            if len(alternate)==n:
                break
    alternate_guides = [cross(a,b) for a,b in zip(alternate,alternate[1:]+alternate[:1],strict=True)]
    for k in count(0):
        h = F(0) if not k else F(1,2**k)
        moved = [tuple(a+h*(b-a) for a,b in zip(u,v,strict=True))
                 for u,v in zip(guides,alternate_guides,strict=True)]
        vertices = [cross(moved[i-1],moved[i]) for i in range(n)]
        if not all(p[2] for p in vertices) or not generic_points(older+vertices):
            continue
        if not all(dot(g,p) for p in older for g in moved):
            continue
        realized = [None if b is None else between_ratio(moved[i-1],moved[i],low[i])
                    for i,b in enumerate(bands)]
        if all(b is None or b[0]<realized[i]<b[2] for i,b in enumerate(bands)):
            return list(map(affine,vertices)),realized,k

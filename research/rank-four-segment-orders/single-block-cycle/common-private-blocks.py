"""Keep arbitrary free lines fixed around one-block private paths and cycles."""

from fractions import Fraction as F
from itertools import count


def private_components(profile, is_split):
    constrained = {v for v,row in profile.items() if is_split(row)}
    adjacent = {v:[(i,w) for i,row in enumerate(profile[v]) for w in row if w in constrained]
                for v in constrained}
    if any(len({i for i,_ in marks})>1 for marks in adjacent.values()):
        return None
    unseen = set(constrained)
    result = []
    while unseen:
        v = min(unseen)
        part = {v}
        todo = [v]
        while todo:
            more = {w for _,w in adjacent[todo.pop()]}-part
            part.update(more)
            todo.extend(sorted(more))
        unseen-=part
        result.append(part)
    return result,adjacent


def insert_same_block(profile, fixed, G, dot, meet, through):
    groups,adjacent = private_components(profile,G["is_split"])
    lines = dict(fixed)
    extra,isolated = [],set()
    normal_det = lambda a,b: a[0]*b[1]-a[1]*b[0]

    for part in groups:
        if len(part)==1:
            isolated.update(part)
            continue
        bounds,opposite = [],{}
        for u in sorted(part):
            slot = adjacent[u][0][0]
            co = profile[u][slot]
            opposite[u] = G["distinct_anchor"](profile[u][1-slot],fixed)
            for receiver in (v for v in co if v in fixed):
                value = dot(fixed[receiver],(*opposite[u],1))
                assert value
                bounds.append((receiver,value,1 if value>0 else -1))
        assert len(bounds)<=2
        pivot = G["inside_halfplanes"](bounds,fixed)
        for u in sorted(part):
            old = through(opposite[u],pivot)
            a,b,_ = old
            for precision in count(2):
                h = F(1,2**precision)
                normal = (a-h*b,b+h*a)
                new = (*normal,-dot(normal,pivot))
                if any(not normal_det(f,new) for f in lines.values()):
                    continue
                positions = {v:(pivot if v in part else meet(fixed|{u:new},v,u))
                             for row in profile[u] for v in row}
                if G["separate"](positions,profile[u],G["SIDE"].axis(new)):
                    lines[u] = new
                    break
        extra.append(len(part))

    # Move each parallel pencil by its offset; all true crossings at
    # a common pivot are already transverse before this perturbation.
    targets = dict(fixed)
    for u,line in lines.items():
        if u in fixed:
            continue
        a,b,_ = line
        for k in count(1):
            proposed = (a,b,F(k))
            if G["generic"](targets|{u:proposed}):
                targets[u] = proposed
                break
    for k in count(1):
        t = F(1,2**k)
        perturbed = {u:(a,b,c+t*(targets[u][2]-c)) for u,(a,b,c) in lines.items()}
        if G["generic"](perturbed) and G["orders_valid"](profile,perturbed):
            lines = perturbed
            break
    for u in sorted(isolated):
        a,b = [G["distinct_anchor"](row,fixed) for row in profile[u]]
        lines[u] = G["regular_near"](through(a,b),lines,
            lambda test: G["orders_valid"](profile,lines|{u:test}))
    assert G["generic"](lines) and G["orders_valid"](profile,lines)
    assert all(lines[u]==l for u,l in fixed.items())
    return lines,extra

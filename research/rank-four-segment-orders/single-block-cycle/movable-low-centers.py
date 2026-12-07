"""Recover selected low-interaction centers from independent ray windows."""

from fractions import Fraction as F
from itertools import count, product


def scheduled_centers(raw, profiles, ends, selected, operations):
    align, good, generic_center, ray_center, generic_point, through, meet, dot = operations
    known = set(ends)-selected
    high = {i for i in ends if len(ends[i])>=4}
    assert not selected&high
    via = {i:{j:u for u,j in row.items()} for i,row in ends.items()}
    assert all(len(set(via[i])&known)<=3 for i in high)
    assert all(len(set(via[i])&high)<=2 for i in selected)
    centers = {i:(F(i),F(i*i)) for i in known}
    for i in sorted(high):
        targets = {u:through(centers[i],centers[j]) for j,u in via[i].items() if j in known}
        for j,u in via[i].items():
            if len(targets)==3:
                break
            if j in known:
                continue
            x,y = centers[i]
            for slope in count():
                ray = (F(slope),F(-1),y-slope*x)
                if all(g[0]*ray[1]!=g[1]*ray[0] for g in targets.values()):
                    targets[u] = ray
                    break
        raw[i] = align(raw[i],targets)

    changes = 0
    for j in sorted(selected):
        parents = sorted(set(via[j])&high)
        prior = list(centers.values())
        if not parents:
            centers[j] = generic_center(prior)
            continue
        for depth in count(2):
            steps = [F(i,2**depth*depth) for i in range(depth)]
            found = False
            for ts in product(steps,repeat=len(parents)):
                new, rays = {},{}
                for i,t in zip(parents,ts,strict=True):
                    u = via[i][j]
                    a,b,c = raw[i][u]
                    (a0,b0) = (a-t*b,b+t*a)
                    edited = raw[i]|{u:(a0,b0,c)}
                    if not b0 or not good(profiles[i],edited):
                        break
                    new[i] = edited
                    rays[i] = (a0,b0,-dot((a0,b0),centers[i]))
                if len(rays)!=len(parents):
                    continue
                if len(parents)==2:
                    v,w = parents
                    a,b,c = rays[v]
                    d,e,f = rays[w]
                    if a*e==b*d:
                        continue
                    candidate = meet(rays,v,w)
                else:
                    v, = parents
                    candidate = ray_center(rays[v],centers[v],prior)
                if candidate is not None and generic_point(candidate,prior):
                    raw.update(new)
                    centers[j] = candidate
                    changes += sum(bool(t) for t in ts)
                    found = True
                    break
            if found:
                break
    assert set(centers)==set(ends)
    return centers,changes

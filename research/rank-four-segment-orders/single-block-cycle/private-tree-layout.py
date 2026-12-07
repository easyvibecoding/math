"""Fix all free supports while drawing mixed-block private trees."""

from fractions import Fraction as F
from itertools import count


def strict_interval(rows):
    rows = [tuple(map(F,row)) for row in rows]
    lower,upper = [],[]
    for a,b in rows:
        if a>0:
            upper.append(-b/a)
        elif a<0:
            lower.append(-b/a)
        elif b>=0:
            return None
    lo = max(lower) if lower else (min(upper)-2 if upper else F(0))
    hi = min(upper) if upper else lo+2
    return (lo+hi)/2 if lo<hi else None


def strict_plane_point(rows):
    rows = [tuple(map(F,row)) for row in rows]
    lower = [(-a/b,-c/b) for a,b,c in rows if b<0]
    upper = [(-a/b,-c/b) for a,b,c in rows if b>0]
    one = [(a,c) for a,b,c in rows if not b]
    one.extend((a-b,c-d) for a,c in lower for b,d in upper)
    x = strict_interval(one)
    if x is None:
        return None
    y = strict_interval([(b,a*x+c) for a,b,c in rows])
    assert y is not None
    return (x,y)


def neighbors_as_trees(profile, is_split):
    constrained = {v for v,row in profile.items() if is_split(row)}
    adjacent = {u:[v for block in profile[u] for v in block if v in constrained]
                for u in constrained}
    unseen = set(constrained)
    trees = []
    while unseen:
        start = min(unseen)
        queue = [start]
        seen = {start}
        for u in queue:
            add = set(adjacent[u])-seen
            seen.update(add)
            queue.extend(sorted(add))
        if sum(len(adjacent[u]) for u in seen)!=2*(len(seen)-1):
            return None
        trees.append(seen)
        unseen-=seen
    return trees


def block_tree(part, profile, fixed):
    active = set(part)
    graph,owner = {},{}
    for u in part:
        for j,block in enumerate(profile[u]):
            others = {v for v in block if v in active}
            if others:
                graph[u,j] = others
                owner.update(((u,v),(u,j)) for v in others)
    index = {}
    groups = []
    for start in sorted(graph):
        if start in index:
            continue
        queue = [start]
        index[start] = len(groups)
        for a,j in queue:
            for b in graph[a,j]:
                end = owner[b,a]
                if end not in index:
                    index[end] = len(groups)
                    queue.append(end)
        groups.append(queue)
    links = {i:{} for i in range(len(groups))}
    terminal,bridges = {},{}
    for u in sorted(part):
        sides = [(i,index[u,i]) for i in range(2) if (u,i) in index]
        if len(sides)==1:
            j,b = sides[0]
            active_j = tuple(v for v in profile[u][j] if v in fixed)
            terminal[u] = (b,j,active_j,profile[u][1-j])
        else:
            (_,a),(_,b) = sides
            assert a!=b and b not in links[a]
            links[a][b] = u
            links[b][a] = u
            cols = tuple(tuple(v for v in row if v in fixed) for row in profile[u])
            bridges[u] = (a,b,cols)
    assert sum(len(row) for row in links.values())==2*(len(groups)-1)
    return links,terminal,bridges


def insert_private_trees(profile, fixed, G, dot, meet, through):
    trees = neighbors_as_trees(profile,G["is_split"])
    if trees is None:
        raise ValueError("the constrained private graph is not a forest")
    lines = dict(fixed)
    normal_det = lambda a,b: a[0]*b[1]-a[1]*b[0]
    isolated = []
    summaries = []
    for part in trees:
        if len(part)==1:
            isolated.extend(part)
            continue
        links,terminal,bridges = block_tree(part,profile,fixed)
        anchor,halfplanes = {},[]
        for u,(_,_,companions,opposite) in terminal.items():
            anchor[u] = G["distinct_anchor"](opposite,fixed)
            for v in companions:
                a,b,c = fixed[v]
                level = dot(fixed[v],(*anchor[u],1))
                assert level
                s = 1 if level>0 else -1
                halfplanes.append((s*a,s*b,s*(c-level)))
        base = strict_plane_point(halfplanes)
        if base is None:
            raise ValueError("the endpoint half-planes have no common pivot")
        # Move the common point into a cell of the fixed free arrangement.
        for k in count(1):
            w = F(1,2**k)
            p = (base[0]+w,base[1]+w*w)
            if all(dot(h,(*p,1))<0 for h in halfplanes) and all(dot(l,(*p,1)) for l in fixed.values()):
                break
        normal_sign = {u:1 if dot(l,(*p,1))>0 else -1 for u,l in fixed.items()}
        forbidden = list(lines.values())
        forbidden.extend((p[1]-c[1],c[0]-p[0],0) for c in anchor.values())
        vcoords = {0:(F(0),F(0))}
        order = [0]
        parent = {0:None}
        for a in order:
            for b,u in sorted(links[a].items()):
                if b==parent[a]:
                    continue
                assert b not in parent
                parent[b]=a
                order.append(b)
                left,right,receivers = bridges[u]
                assert {a,b}=={left,right}
                if left!=a:
                    receivers = receivers[::-1]
                constraints = [tuple(-s*normal_sign[v]*n for n in fixed[v][:2])+(F(0),)
                               for s,row in zip((1,-1),receivers,strict=True) for v in row]
                d0 = strict_plane_point(constraints)
                assert d0 is not None
                for k in count(1):
                    q = F(1,2**k)
                    d = (d0[0]+q,d0[1]+q*q)
                    normal = (-d[1],d[0],F(0))
                    position = (vcoords[a][0]+d[0],vcoords[a][1]+d[1])
                    if (all(dot(l,(*d,1))<0 for l in constraints)
                            and position not in vcoords.values()
                            and all(normal_det(normal,g) for g in forbidden)):
                        forbidden.append(normal)
                        vcoords[b] = position
                        break
        for k in count(1):
            η = F(1,2**k)
            centers = {i:(p[0]+η*z[0],p[1]+η*z[1]) for i,z in vcoords.items()}
            if (all(dot(l,(*c,1))*normal_sign[v]>0 for c in centers.values() for v,l in fixed.items())
                    and all(dot(h,(*c,1))<0 for c in centers.values() for h in halfplanes)):
                break
        for u,(a,b,_) in bridges.items():
            lines[u] = through(centers[a],centers[b])
        for u,(b,j,_,_) in terminal.items():
            center = centers[b]
            a0,b0,_ = through(anchor[u],center)
            for k in count(2):
                t = F(1,2**k)
                normal = (a0-t*b0,b0+t*a0)
                new = (*normal,-dot(normal,center))
                if any(not normal_det(new,l) for l in lines.values()):
                    continue
                positions = {v:(center if v in part else meet(fixed|{u:new},v,u))
                             for row in profile[u] for v in row}
                if G["separate"](positions,profile[u],G["SIDE"].axis(new)):
                    lines[u] = new
                    break
        summaries.append({"private_supports":len(part),"block_centers":len(links),
                          "endpoint_inequalities":len(halfplanes)})

    targets = dict(fixed)
    for u,(a,b,c) in lines.items():
        if u in fixed:
            continue
        for k in count(1):
            trial = (a,b,F(k))
            if G["generic"](targets|{u:trial}):
                targets[u] = trial
                break
    for k in count(1):
        t = F(1,2**k)
        moved = {u:(a,b,c+t*(targets[u][2]-c)) for u,(a,b,c) in lines.items()}
        if G["generic"](moved) and G["orders_valid"](profile,moved):
            lines = moved
            break
    for u in isolated:
        a,b = [G["distinct_anchor"](row,fixed) for row in profile[u]]
        lines[u] = G["regular_near"](through(a,b),lines,
            lambda test:G["orders_valid"](profile,lines|{u:test}))
    assert G["generic"](lines) and G["orders_valid"](profile,lines)
    assert all(lines[u]==line for u,line in fixed.items())
    return lines,summaries

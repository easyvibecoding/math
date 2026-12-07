"""Cluster realizations when each block component meets at most three neighbors."""

from fractions import Fraction as F
from itertools import combinations, count
from pathlib import Path
import json
import runpy

TREES = runpy.run_path(str(Path(__file__).with_name("private-tree-layout.py")))
PATHS = runpy.run_path(str(Path(__file__).with_name("common-private-blocks.py")))
SMOOTH = runpy.run_path(str(Path(__file__).with_name("private-smoothing.py")))
SCHEDULE = runpy.run_path(str(Path(__file__).with_name("movable-low-centers.py")))
CY = runpy.run_path(str(Path(__file__).with_name("cyclic-centers.py")))
R = runpy.run_path(str(Path(__file__).with_name("cyclic-interfaces-replay.py")))
I,T,G,C = (R[x] for x in ("I","T","G","C"))
dot,meet,det,through,move,minus,foot,tangent = (
    R[x] for x in ("dot","meet","det","through","move","minus","foot","tangent"))
near,contract,level_grid,radius = (R[x] for x in ("near","contract","level_grid","RADIUS"))


def normalize_directions(layout, guides):
    names = list(guides)
    if not names:
        return layout
    a,A = tangent(layout[names[0]]),tangent(guides[names[0]])
    if len(names)==1:
        b,B = (-a[1],a[0]),(-A[1],A[0])
    else:
        b,B = tangent(layout[names[1]]),tangent(guides[names[1]])
    D = det(a,b)
    if len(names)>=3:
        c,Cv = tangent(layout[names[2]]),tangent(guides[names[2]])
        sx,sy = det(Cv,B)/det(c,b),det(A,Cv)/det(a,c)
        A,B = tuple(sx*z for z in A), tuple(sy*z for z in B)
    def change(p):
        return move(move((F(0),F(0)),A,det(p,b)/D),B,det(a,p)/D)
    result = {u:through(change(foot(l)),change(move(foot(l),tangent(l),1)))
              for u,l in layout.items()}
    for u,(a,b,_) in guides.items():
        scale = b/result[u][1]
        result[u] = tuple(scale*z for z in result[u])
        assert result[u][:2]==(a,b)
    return result


def make_words(graph, kinds):
    bundles = {e:(2*j,2*j+1) for j,e in enumerate(sorted(graph))}
    words = []
    i = 2*len(bundles)
    for v,kind in enumerate(kinds):
        edges = [e for e in bundles if v in e]
        (a,b),(c,d),(f,g) = [bundles[e] for e in edges]
        p,q,r,s,t,u = range(i,i+6)
        if kind=="distinct":
            row = (a,p,c,q,f,r,b,s,d,t,g,u)
        elif kind=="marked":
            row = (a,b,p,c,q,f,r,d,s,g,t)
        elif kind=="three_bundle_return":
            row = (a,p,c,q,f,p,b,r,d,s,g,t)
        elif kind=="two_bundle_return":
            row = (a,p,c,q,f,r,b,p,d,s,g,t)
        elif kind=="smoothed":
            row = (a,p,q,c,r,f,s,p,b,t,d,u,g,i+6)
        else:
            raise ValueError(kind)
        words.append(row)
        i = max(i,max(row)+1)
    assert sum(map(len,words))==len(I["edge_set"](I["multi_profile"](words)))
    return words


def direction_ratio(a,b,c,d):
    return det(a,b)*det(c,d)/(det(a,c)*det(b,d))


def homogeneous_det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])


def viewpoint(neighbors, ratio, existing):
    """The conic of viewpoints realizing one prescribed direction ratio."""
    a,b,c,d = [(*p,F(1)) for p in neighbors]
    D = homogeneous_det(a,b,c)
    weights = (homogeneous_det(d,b,c)/D,homogeneous_det(a,d,c)/D,homogeneous_det(a,b,d)/D)
    assert ratio not in (0,1) and all(weights)
    for j in count(2):
        y = F(j)
        if ratio*y==1:
            continue
        x = y*(1-ratio)/(1-ratio*y)
        w = tuple(x*weights[0]*a[i]+y*weights[1]*b[i]+weights[2]*c[i] for i in range(3))
        if not w[2]:
            continue
        p0 = (w[0]/w[2],w[1]/w[2])
        if any(p0[0]==old[0] for old in existing):
            continue
        if not all(det(minus(a0,p0),minus(b0,p0)) for a0,b0 in combinations(existing,2)):
            continue
        assert direction_ratio(*(minus(q,p0) for q in neighbors))==ratio
        return p0


def point_is_generic(p, prior):
    return (all(p[0]!=q[0] for q in prior)
            and all(det(minus(a,p),minus(b,p)) for a,b in combinations(prior,2)))


def generic_center(prior):
    for i in count(1):
        p = (F(i),F(i*i))
        if point_is_generic(p,prior):
            return p


def ray_center(ray, parent, prior):
    direction = tangent(ray)
    if not direction[0] or any(q!=parent and not dot(ray,(*q,1)) for q in prior):
        return None
    for i in count(1):
        p = move(parent,direction,i)
        if point_is_generic(p,prior):
            return p


def leaf_center(ray, triangle, ratio):
    """The second point of a prescribed conic on a line through its fourth vertex."""
    a,b,c = [(*p,F(1)) for p in triangle]
    u,v,w = [dot(ray,p) for p in (a,b,c)]
    if not (u and v and w):
        return None
    P = tuple((ratio-1)*v*w*a[j]+u*w*b[j]-ratio*u*v*c[j] for j in range(3))
    if not P[2]:
        return None
    return (P[0]/P[2],P[1]/P[2])


def guide_direction_band(local, profile, order):
    label = order[-1]
    a,b,c = local[label]
    def variant(t):
        return local|{label:(a-t*b,b+t*a,c)}
    def value(lines):
        return 1-direction_ratio(*(tangent(lines[u]) for u in order))
    def cell(lines):
        return (tuple(det(x,y)>0 for x,y in combinations(lines.values(),2)),
                tuple(homogeneous_det(x,y,z)>0 for x,y,z in combinations(lines.values(),3)))
    base = cell(local)
    center = value(local)
    for k in count(3):
        radius0 = F(1,2**k)
        one,two = variant(-radius0),variant(radius0)
        if all(G["generic"](p0) and G["orders_valid"](profile,p0) and cell(p0)==base
               for p0 in (one,two)):
            break
    negative,positive = value(one),value(two)
    b0,b1 = (center-negative)/radius0,(positive-center)/radius0
    den = (b0-b1)/(positive-negative)
    num = b1+positive*den
    low,high = sorted((negative,positive))

    def remodel(target):
        t = (target-center)/(num-den*target)
        assert abs(t)<radius0
        changed = variant(t)
        assert G["generic"](changed) and G["orders_valid"](profile,changed)
        assert value(changed)==target
        return changed
    return (low,center,high),remodel


def component_order(using):
    groups = []
    for comp in C["components"](using):
        within = set(comp)
        degrees = {i:len(using[i]) for i in comp}
        stack = [i for i in comp if degrees[i]<=1]
        while stack:
            v = stack.pop()
            within.remove(v)
            for j in using[v]&within:
                degrees[j]-=1
                if degrees[j]==1:
                    stack.append(j)
        cycle = []
        if within:
            assert all(degrees[i]==2 for i in within)
            cycle.append(min(within))
            before = None
            while True:
                nxt = min((using[cycle[-1]]&within)-{before})
                if nxt==cycle[0]:
                    break
                before = cycle[-1]
                cycle.append(nxt)
            assert len(cycle)==len(within)
        roots = cycle or [min(comp)]
        order = list(roots)
        parent = {i:None for i in roots}
        for i in order:
            for j in sorted(using[i]-set(parent)):
                parent[j] = i
                order.append(j)
        groups.append((cycle,order,parent))
    return groups


def interaction_centers(raw, parts, ends):
    high = {i for i in ends if len(ends[i])>=4}
    using = {i:{j for j in ends[i].values() if j in high} for i in high}
    assert all((len(ends[i])==4 if len(using[i])<=1 else len(ends[i])-len(using[i])<=2)
               for i in high)
    guides_to = {i:{j:u for u,j in row.items()} for i,row in ends.items()}
    trees = component_order(using)
    centers = {i:(F(i),F(i*i)) for i in ends if i not in high}
    adjustments, requests, closing = 0,{},[]

    def leaf_inputs(i,parent):
        others = sorted(j for j in ends[i].values() if j!=parent)
        order = tuple(guides_to[i][j] for j in (*others,parent))
        return [centers[j] for j in others], direction_ratio(*(tangent(raw[i][u]) for u in order))

    for cycle,order,parent in trees:
        root = order[0]
        if len(order)==1:
            ratio = direction_ratio(*(tangent(raw[root][u]) for u in ends[root]))
            centers[root] = viewpoint([centers[j] for j in ends[root].values()],ratio,list(centers.values()))
            requests[root] = str(ratio)
            continue
        if not cycle:
            centers[root] = generic_center(list(centers.values()))
        else:
            def outside_neighbors(i):
                return tuple(sorted(j for j in ends[i].values() if j not in high))
            branch = [i for i,v in enumerate(cycle) if len(using[v])>2]
            if branch:
                assert all(len(outside_neighbors(cycle[i]))<=1 for i in branch)
                start = branch[0]
            else:
                start = next((i for i,v in enumerate(cycle)
                              if outside_neighbors(v)!=outside_neighbors(cycle[i-1])),0)
            cycle = cycle[start:]+cycle[:start]
            bands,pairs,editors = [],[],{}
            for k,i in enumerate(cycle):
                if len(using[i])>2:
                    bands.append(None)
                    pairs.append(None)
                else:
                    lows = outside_neighbors(i)
                    guide_labels = tuple(guides_to[i][j] for j in
                                         (cycle[k-1],cycle[(k+1)%len(cycle)],*lows))
                    band,editors[i] = guide_direction_band(raw[i],parts[i],guide_labels)
                    bands.append(band)
                    pairs.append(tuple(centers[v] for v in lows))
            nodes,values,moves = CY["cycle_centers"](pairs,bands,list(centers.values()))
            centers.update(zip(cycle,nodes,strict=True))
            for i,value in zip(cycle,values,strict=True):
                if value is not None:
                    raw[i] = editors[i](value)
            closing.append({"vertices":cycle,"direction_ratios":[None if q is None else str(q) for q in values],
                            "dyadic_adjustment":moves})
        for i in order:
            children = [j for j in sorted(using[i]) if parent[j]==i]
            if not children:
                continue
            placed = [j for j in ends[i].values() if j in centers]
            for j in children:
                if len(placed)==3:
                    break
                if len(using[j])==1:
                    tri,r = leaf_inputs(j,i)
                    centers[j] = viewpoint(tri+[centers[i]],r,list(centers.values()))
                    requests[j] = str(r)
                else:
                    centers[j] = generic_center(list(centers.values()))
                placed.append(j)
            fixed = {guides_to[i][j]:through(centers[i],centers[j]) for j in placed}
            assert len(fixed)==3
            raw[i] = normalize_directions(raw[i],fixed)
            for j in children:
                if j in centers:
                    continue
                u = guides_to[i][j]
                a,b,c = raw[i][u]
                pool = list(centers.values())
                tri_and_ratio = leaf_inputs(j,i) if len(using[j])==1 else None
                for precision in count(0):
                    d = F(0) if precision==0 else F(1,2**precision)
                    normal = (a-d*b,b+d*a)
                    ray = (*normal,-dot(normal,centers[i]))
                    trial = raw[i]|{u:(*normal,c)}
                    if not (G["generic"](trial) and G["orders_valid"](parts[i],trial)):
                        continue
                    if tri_and_ratio is None:
                        candidate = ray_center(ray,centers[i],pool)
                    else:
                        tri,r = tri_and_ratio
                        candidate = leaf_center(ray,tri,r)
                    if candidate is None or not point_is_generic(candidate,pool):
                        continue
                    if tri_and_ratio is not None:
                        assert direction_ratio(*(minus(q,candidate) for q in tri+[centers[i]]))==r
                        requests[j] = str(r)
                    adjustments += bool(precision)
                    centers[j],raw[i] = candidate,trial
                    break
    assert set(centers)==set(ends)
    return centers,requests,adjustments,closing


def safe_words(graph):
    labels = {e:(2*j,2*j+1) for j,e in enumerate(sorted(graph))}
    next_private = count(2*len(labels))
    words = []
    for v in range(max(w for e in graph for w in e)+1):
        rows = [labels[e] for e in labels if v in e]
        sequence = [u for col in zip(*rows,strict=True) for u in col]
        words.append(tuple(w for u in sequence for w in (u,next(next_private))))
    return words


def matching_private_words(graph, smoothing=False):
    labels = {e:(2*j,2*j+1) for j,e in enumerate(sorted(graph))}
    fresh = count(2*len(labels))
    words = []
    for v in range(max(w for e in graph for w in e)+1):
        bundles = [labels[e] for e in labels if v in e]
        (a,A),(b,B),(c,Cv),(d,D),*others = bundles
        p,q,r,s,t,u,w = [next(fresh) for _ in range(7)]
        sequence = [a,p,b,r,c,p,q,d,s,A,q,B,t,Cv,u,D,w]
        if smoothing:
            z = next(fresh)
            if v%2==0:
                sequence = [a,p,b,r,c,z,Cv,t,p,z,q,d,s,A,q,B,u,D,w]
            else:
                sequence = [a,p,b,r,c,p,z,q,d,s,A,q,B,t,Cv,z,u,D,w]
        for x,y in others:
            sequence.extend((x,next(fresh),y,next(fresh)))
        words.append(tuple(sequence))
    return words


def path_private_words(graph, mixed=False):
    labels = {e:(2*j,2*j+1) for j,e in enumerate(sorted(graph))}
    fresh = count(2*len(labels))
    words = []
    for v in range(max(w for e in graph for w in e)+1):
        (a,A),(b,B),(c,Cv),(d,D) = [labels[e] for e in labels if v in e]
        p,q,r,s,t,sep,x,y,z,u,w = [next(fresh) for _ in range(11)]
        word = ((a,p,q,r,b,sep,c,p,d,x,q,y,A,r,s,t,Cv,u,s,D,z,t,w,B,next(fresh))
                if mixed else (a,p,q,r,s,t,b,sep,c,p,d,x,q,y,A,r,B,z,Cv,s,D,u,t,w))
        words.append(word)
    return words


def assigned_guide_layout(profile, directions, private_mode=False):
    criterion = (PATHS["private_components"] if private_mode=="paths" else
                 TREES["neighbors_as_trees"] if private_mode=="trees" else None)
    reduced,trace = SMOOTH["smooth_private"](profile,G["is_split"],criterion)
    fixed = {}
    for u,(a,b,_) in directions.items():
        for c in count(1):
            trial = (a,b,F(c))
            if G["generic"](fixed|{u:trial}):
                fixed[u] = trial
                break
    for u,row in reduced.items():
        if u in fixed or G["is_split"](row):
            continue
        for k in count(1):
            trial = (F(k),F(-1),F(k*k+1))
            if G["generic"](fixed|{u:trial}):
                fixed[u] = trial
                break
    paths,trees = [],[]
    if private_mode=="paths":
        placed,paths = PATHS["insert_same_block"](reduced,fixed,G,dot,meet,through)
        samples = [n for n in paths if n==2]
    elif private_mode=="trees":
        placed,trees = TREES["insert_private_trees"](reduced,fixed,G,dot,meet,through)
        samples = []
    else:
        placed,samples = G["insert_matching"](reduced,fixed)
    operations = (meet,through,foot,T["anchor"],move,dot,G["regular_near"],G["orders_valid"])
    drawn,counts = SMOOTH["undo_private"](placed,trace,operations)
    assert G["generic"](drawn) and G["orders_valid"](profile,drawn)
    assert all(drawn[u]==l for u,l in fixed.items())
    return drawn,len(samples),counts,paths,trees


def construct(words, selected=None, fixed_guides=False):
    p = I["multi_profile"](words)
    pieces = [T["profile_of_word"](word) for word in words]
    edges_to_owner = {e:i for i,part in enumerate(pieces) for e in I["edge_set"](part)}
    assert len(edges_to_owner)==sum(map(len,words))
    members,ends,owner = {},{i:{} for i in range(len(words))},{}
    serial = count(max(p)+1)
    for i,j in combinations(range(len(words)),2):
        common = sorted(set(pieces[i])&set(pieces[j]))
        if not common:
            continue
        u = next(serial)
        assert len(common)<=2 and not (set(common)&owner.keys())
        members[u],ends[i][u],ends[j][u] = common,j,i
        owner.update((v,u) for v in common)
    sign = {v:(2*j-1 if len(row)==2 else 0)
            for row in members.values() for j,v in enumerate(row)}

    collapsed, raw, grid_jobs, thin_jobs = {}, {}, {}, {}
    for i,part in enumerate(pieces):
        aliases = {v:owner[v] for v in part if v in owner}
        quotient,grid,thin = contract(part,aliases,ends[i])
        if fixed_guides:
            quotient = {u:(sum(rows,()),) if u in ends[i] else rows for u,rows in quotient.items()}
        else:
            raw[i],_ = C["circular_layout"](quotient)
        collapsed[i] = quotient
        for v in grid:
            grid_jobs[v] = (i,part[v],{aliases[w] for row in part[v] for w in row})
        for v,(r,ports) in thin.items():
            thin_jobs[v] = (i,r,ports)

    if fixed_guides:
        centers = {i:(F(i),F(i*i)) for i in ends}
        center_requests,changed,closing = {},0,[]
    elif selected is None:
        centers,center_requests,changed,closing = interaction_centers(raw,collapsed,ends)
    else:
        def good0(profile, lines):
            return G["generic"](lines) and G["orders_valid"](profile,lines)
        operations = (normalize_directions,good0,generic_center,ray_center,point_is_generic,through,meet,dot)
        centers,changed = SCHEDULE["scheduled_centers"](raw,collapsed,ends,selected,operations)
        center_requests,closing = {},[]
    if len(centers)>1:
        gap = min(max(abs(x) for x in minus(a,b)) for a,b in combinations(centers.values(),2))
        if gap<1:
            centers = {i:tuple(z/gap for z in p0) for i,p0 in centers.items()}
    refs = {u:through(centers[i],centers[j]) for i,row in ends.items() for u,j in row.items() if i<j}
    matching_returns,private_paths,private_trees = 0,[],[]
    private_smoothing = {"cubic":0,"quartic":0}
    if fixed_guides:
        shapes = {}
        for i,part in collapsed.items():
            shapes[i],n,counts,paths,trees = assigned_guide_layout(part,{u:refs[u] for u in ends[i]},
                                                                    fixed_guides)
            matching_returns += n
            private_paths.extend(paths)
            private_trees.extend(trees)
            for key,value in counts.items():
                private_smoothing[key] += value
    else:
        shapes = {i:normalize_directions(local,{u:refs[u] for u in ends[i]})
                  for i,local in raw.items()}

    adjustments = {}
    for i,targets in ends.items():
        for u,j in targets.items():
            if j<i:
                continue
            a,b = shapes[i][u][2],shapes[j][u][2]
            slope = (b-a)/(centers[j][0]-centers[i][0])
            adjustments[u] = (slope,F(0),a-slope*centers[i][0])
            assert all(dot(adjustments[u],(*centers[v],1))==shapes[v][u][2] for v in (i,j))

    for k in count(3):
        δ = F(1,2**k)
        guides = {u:tuple(a+δ*b for a,b in zip(l,adjustments[u],strict=True)) for u,l in refs.items()}
        safe = {}
        works = True
        for i,base in shapes.items():
            local = {u:(a,b,δ*c-dot((a,b),centers[i])) for u,(a,b,c) in base.items() if u not in guides}
            local.update((u,guides[u]) for u in ends[i])
            if (not G["generic"](local) or not G["orders_valid"](collapsed[i],local) or
                not all(near(meet(local,*e),centers[i],radius/4)
                        for e in I["edge_set"](collapsed[i])|set(combinations(ends[i],2))) or
                not all(abs(dot(guides[u],(*centers[i],1))/guides[u][1])<radius/4 for u in ends[i])):
                works = False
                break
            safe.update((u,l) for u,l in local.items() if u not in guides)
        if works:
            break

    near_guide = {(i,u):(centers[i][0],-(g[0]*centers[i][0]+g[2])/g[1])
                  for i,row in ends.items() for u in row for g in (guides[u],)}
    forbids = {u:{p0[0] for (i,g),p0 in near_guide.items() if u==g} for u in guides}
    for row in ends.values():
        for a,b in combinations(row,2):
            x = meet(guides,a,b)[0]
            forbids[a].add(x)
            forbids[b].add(x)
    thin = {}
    for v,(i,u,ports) in thin_jobs.items():
        a,b = [meet(safe|guides,u,r) for _,r in ports]
        thin[v] = (u,[w for w,_ in ports],(a,b))
        forbids[u].update((a[0],b[0]))
    alias_form, kept_mark = {}, {}
    for u,row in members.items():
        edge = tuple(row)
        if len(row)==2 and edge in edges_to_owner:
            i = edges_to_owner[edge]
            point = near_guide[i,u]
            d = tangent(guides[u])
            for e in count(4):
                pin = move(point,d,F(1,2**e))
                if near(pin,centers[i],radius/2) and pin[0] not in forbids[u]:
                    break
            alias_form[u] = (F(1),F(0),-pin[0])
            kept_mark[edge] = pin
        else:
            alias_form[u] = (F(0),F(0),F(1))

    isolated,three = {},0
    for v,(i,rows,families) in grid_jobs.items():
        if len(families)==3:
            g, = {owner[w] for w in rows[0]}&{owner[w] for w in rows[1]}
            ports = [(next(u for u in row if owner[u]==g),next(u for u in row if owner[u]!=g))
                     for row in rows]
            marks = [meet(guides,g,owner[w]) for _,w in ports]
            thin[v] = (g,[pole for pole,_ in ports],marks)
            three += 1
        elif len(families)==2:
            e,f = sorted(families)
            center = meet(guides,e,f)
            limit = {u:(*guides[w][:2],sign[u]*dot(alias_form[w],(*center,1)))
                     for w in (e,f) for u in members[w]}
            partition = {u:int(w==f) for w in (e,f) for u in members[w]}
            isolated[v] = (*level_grid(limit,partition,rows),center)
        else:
            e, = families
            isolated[v] = (*tangent(guides[e]),F(0),near_guide[i,e])
    adapted = {}
    for v,(u,labels,(a,b)) in thin.items():
        y,z = [sign[w]*dot(alias_form[u],(*q,1)) for w,q in zip(labels,(a,b),strict=True)]
        assert y and z and a[0]!=b[0]
        slope = (z-y)/(b[0]-a[0])
        adapted[v] = (u,(slope,F(0),y-slope*a[0]))

    def good(lines):
        return (all(det(lines[a],lines[b]) and near(meet(lines,a,b),centers[i])
                    for (a,b),i in edges_to_owner.items())
                and G["orders_valid"](p,lines))

    for e in count(5):
        ε = F(1,2**e)
        lines = safe|{v:tuple(a+ε*sign[v]*b for a,b in zip(guides[u],alias_form[u],strict=True))
                      for v,u in owner.items()}
        lines |= {v:(a,b,ε*c-dot((a,b),center)) for v,(a,b,c,center) in isolated.items()}
        lines |= {v:tuple(a+ε*b for a,b in zip(guides[u],h,strict=True))
                  for v,(u,h) in adapted.items()}
        if good(lines):
            break
    assert all(meet(lines,*e0)==q for e0,q in kept_mark.items())
    targets = G["parabola_lines"](sorted(lines))
    for precision in count(3):
        t = F(1,2**precision)
        generic = {u:tuple(a+t*(b-a) for a,b in zip(line,targets[u],strict=True))
                   for u,line in lines.items()}
        if good(generic) and G["generic"](generic):
            break
    active_counts = sorted(len(a) for _,_,a in I["pieces"](p)[2])
    return C["literal"](p,generic)|{"active_shared":active_counts,"three_directions":sum(len(g)==3 for g in ends.values()),"four_direction_requests":center_requests,"open_adjustments":changed,
        "closed_high_cycles":closing,"movable_low_centers":sorted(selected or ()),
        "matched_private_returns":matching_returns,"private_smoothing":private_smoothing,
        "common_private_blocks":sorted(private_paths),"private_trees":private_trees,
        "same_bundle_marks":len(kept_mark),"two_guide_returns":len(isolated),
        "three_guide_returns":three,"smoothed_returns":len(thin_jobs),
        "dyadic_exponents":[k,e,precision]}


def cross_ratios(points):
    result = []
    for i in range(5):
        a,b,c,d = [minus(points[(i+j)%5],points[i]) for j in (1,2,3,4)]
        result.append(direction_ratio(a,b,c,d))
    return result


def predicted(r,s):
    return (r,s,(1-r-s)/(1-r),r*s/((1-r)*(1-s)),(1-r-s)/(1-s))


def four_direction_control():
    from math import prod
    checks = []
    choices = (
        ((0,0),(2,0),(3,2),(1,4),(-1,2)),
        ((0,0),(4,1),(-1,2),(2,0),(1,1)),
    )
    for points in choices:
        values = cross_ratios([tuple(map(F,p)) for p in points])
        assert prod(values)==prod((1-v)**2 for v in values)
        assert tuple(values)==predicted(*values[:2])
        checks.append([str(q) for q in values])
    frames = []
    for x,y in ((F(-2),F(3)),(F(2),F(5)),(F(3,4),F(9,7))):
        normalized = [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(x,y,1)]
        chart = [(F(a,a+2*b+3*c),F(b,a+2*b+3*c)) for a,b,c in normalized]
        values = cross_ratios(chart)
        assert tuple(values)==predicted(1-1/y,1/x)
        frames.append({"normalized_fifth":[str(x),str(y)],
                       "cross_ratios":[str(q) for q in values]})
    requested = (F(1,2),)*5
    assert prod(requested)!=prod((1-v)**2 for v in requested)
    a,b,c = [(1,0,0),(0,1,0),(0,0,1)]
    r,s = F(2,5),F(3,5)
    first = (1/r-1,-1/r,F(1))
    second = (1/s-1,-1/s,F(1))
    simple_ratio = lambda p,q: (homogeneous_det(p,a,b)*homogeneous_det(p,c,q)
                                 /(homogeneous_det(p,a,c)*homogeneous_det(p,b,q)))
    assert simple_ratio(first,second)==r and simple_ratio(second,first)==s
    assert all(homogeneous_det(*q) for q in combinations([a,b,c,first,second],3))
    return {"center_layouts":checks,"projective_frame_controls":frames,
            "incompatible_requested":[str(q) for q in requested],
            "adjacent_common_triple_ratios":[str(r),str(s)]}


def common_neighbor_cycle_control():
    pair = ((F(0),F(0)),(F(1),F(1)))
    ranges = [(F(1,3),F(1,2),F(2,3)),(F(1,3),F(1,2),F(2,3)),(F(3),F(4),F(6))]
    points,actual,_ = CY["cycle_centers"]([pair]*3,ranges,list(pair))
    assert actual[0]*actual[1]*actual[2]==1
    try:
        CY["cycle_centers"]([pair]*3,[(F(2),F(3),F(4))]*3,list(pair))
    except ValueError as error:
        assert str(error)=="the prescribed ratio intervals exclude product one"
    else:
        raise AssertionError("three factors above two cannot have product one")
    return {"centers":[list(map(str,p)) for p in points],
            "realized_ratios":list(map(str,actual)),"excluded_interval":["2","4"]}


def three_ray_control():
    a,b,c = [(F(0),F(0)),(F(0),F(1)),(F(3),F(0))]
    bands = ((F(-1,10),F(1,10)),(F(-11,10),F(-9,10)),(F(9,10),F(11,10)))
    left = 1/(bands[0][1]-bands[1][0])
    right = 1/(bands[0][0]-bands[1][1])
    lower = bands[0][0]*right
    upper_at_c = bands[2][0]*(right-c[0])
    assert left==F(5,6) and right==F(5,4) and upper_at_c<lower
    return {"centers":[list(map(str,p)) for p in (a,b,c)],
            "two_ray_abscissa":[str(left),str(right)],
            "upper_height_from_third":str(upper_at_c),
            "lower_height_from_first":str(lower)}


def fixed_private_controls():
    cycle = {u:(((u-1)%12,(u+1)%12),(12+2*(u//4),13+2*(u//4))) for u in range(12)}
    for i in range(3):
        row = (tuple(range(4*i,4*i+4)),)
        cycle[12+2*i] = cycle[13+2*i] = row
    fixed = G["parabola_lines"](range(12,18))
    earlier,blocked = G["insert_transverse"](cycle,fixed)
    assert earlier is None and blocked.startswith("active-parallel:")
    lines,components = PATHS["insert_same_block"](cycle,fixed,G,dot,meet,through)
    assert components==[12]
    cyclic = C["literal"](cycle,lines)|{"earlier_transverse_test":blocked}
    star = {0:((1,2),(3,4)),4:((0,),)}
    for i in range(1,4):
        a = 3+2*i
        star[i] = ((0,),(a,a+1))
        star[a] = star[a+1] = ((i,),)
    free = G["parabola_lines"](range(4,11))
    lines,groups = TREES["insert_private_trees"](star,free,G,dot,meet,through)
    assert groups==[{"private_supports":4,"block_centers":2,"endpoint_inequalities":0}]
    excluded = [(1,0,1),(0,1,1),(-1,-1,0)]
    assert TREES["strict_plane_point"](excluded) is None
    return {"private_cycle":cyclic,
            "branched_private_tree":C["literal"](star,lines)|{"inner_components":groups},
            "incompatible_common_pivot":excluded}


if __name__=="__main__":
    K4 = set(combinations(range(4),2))
    K33 = {(a,b) for a in range(3) for b in range(3,6)}
    two_high = {(a,b) for a in range(2) for b in range(2,6)}|{(2,3),(4,5)}
    tree = {(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),
            (2,4),(2,6),(2,7),(3,5),(3,6),(3,7)}
    cycle_graph = {(0,1),(1,2),(2,3),(0,3)}|{(i,4+i) for i in range(4)}|{(i,4+(i+1)%4) for i in range(4)}
    branch_cycle = {(0,1),(1,2),(0,2),(0,3),(0,4),(1,4),(1,5),(2,5),(2,6),(3,4),(3,6),(3,7)}
    controls = {
        "four_closed_high_components":safe_words(cycle_graph),
        "high_triangle_with_branch":safe_words(branch_cycle),
        "branching_high_direction_tree":safe_words(tree),
        "adjacent_four_direction_centers":safe_words({(0,1)}|{(a,b) for a in (0,1) for b in (2,3,4)}),
        "independent_four_direction_centers":safe_words(two_high),
        "K4":make_words(K4,("marked","three_bundle_return","two_bundle_return","smoothed")),
        "K33":make_words(K33,("marked","distinct","three_bundle_return",
                              "smoothed","two_bundle_return","three_bundle_return")),
    }
    results = {name:construct(words) for name,words in controls.items()}
    multi_cycle = K4|{(0,4),(1,4),(2,5),(3,5)}
    results["many_cycles_movable_neighbors"] = construct(safe_words(multi_cycle),{4,5})
    closed = set(combinations(range(5),2))
    results["closed_high_core"] = construct(matching_private_words(closed),fixed_guides=True)
    results["closed_high_core_smoothed"] = construct(matching_private_words(closed,smoothing=True),fixed_guides=True)
    results["closed_high_core_private_paths"] = construct(path_private_words(closed),fixed_guides="paths")
    results["closed_high_core_mixed_paths"] = construct(path_private_words(closed,mixed=True),fixed_guides="trees")
    print(json.dumps({"networks":results,"four_directions":four_direction_control(),
                      "same_low_pair":common_neighbor_cycle_control(),
                      "three_ray_failure":three_ray_control(),
                      "fixed_private_controls":fixed_private_controls()},indent=2,sort_keys=True))

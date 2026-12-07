"""Rational block separation on private cycles with fixed free supports."""

from fractions import Fraction as F
from itertools import combinations, count


def sign(a):
    return 1 if a>0 else -1


def parameter_test(p, q, pair, lines, dot):
    a,b,c,d = (dot(lines[v],(*z,1)) for v in pair for z in (p,q))
    if b==a or c==d:
        return False
    left,right = -a/(b-a),-c/(d-c)
    return max(F(0),left)<min(F(1),right)


def prescribed_evaluations(c, left, right):
    a,b,h = left
    d,e,k = right
    x,y = c
    D = a*e-b*d
    return (((x-h)*e-b*(y-k))/D,(a*(y-k)-(x-h)*d)/D)


def side_schedule(pairs, lines, meet, dot):
    n = len(pairs)
    common = set.intersection(*(set(pair) for pair in pairs))
    assert len(common)<=1
    change = None
    if common and n%2:
        shared, = common
        change = next((i for i,p in enumerate(pairs) if p[0]==shared),None)
        assert change is not None
    corner = [meet(lines,*p) for p in pairs]
    signs = {}
    for v in sorted({u for pair in pairs for u in pair}):
        active = [i for i,p in enumerate(pairs) if v in p]
        if len(active)==n:
            signs[v,0] = 1
            for i in range(1,n):
                signs[v,i] = signs[v,i-1]*(1 if i==change else -1)
            assert signs[v,0]==signs[v,n-1]*(1 if change==0 else -1)
        else:
            for start in active:
                prev = (start-1)%n
                if v in pairs[prev]:
                    continue
                assert dot(lines[v],(*corner[prev],1))
                s = -sign(dot(lines[v],(*corner[prev],1)))
                i = start
                while v in pairs[i]:
                    signs[v,i] = s
                    s = -s
                    i = (i+1)%n
    return signs,change


def near_corner_vertices(pairs, lines, meet, dot):
    n = len(pairs)
    signs,change = side_schedule(pairs,lines,meet,dot)
    if all(p[1]==pairs[0][1] for p in pairs):
        raise ValueError("reverse the cyclic orientation before the corner construction")
    degrees = []
    for i,p in enumerate(pairs):
        run = 0
        while pairs[(i-run-1)%n][1]==p[1]:
            run+=1
        degrees.append((1 if change==i else 2,5+3*run))
    for k in count(2):
        eps = F(1,2**k)
        vertices = []
        for i,(a,b) in enumerate(pairs):
            D,E = degrees[i]
            q = prescribed_evaluations((signs[a,i]*eps**D,signs[b,i]*eps**(D+E)),
                                       lines[a],lines[b])
            vertices.append(q)
        if all(parameter_test(vertices[i-1],vertices[i],pair,lines,dot)
               for i,pair in enumerate(pairs)):
            return vertices,k


def two_receiver_vertices(pairs, lines, dot):
    x,y = pairs[0]
    n = len(pairs)
    ordinary = [p==(x,y) for p in pairs]
    if all(ordinary):
        run = [(F(3,2)-F(j,2*max(1,n-3)),F(1,2)+F(j,2*max(1,n-3)))
               for j in range(n-2)]
        plane = run+[(F(-1),F(2)),(F(2),F(-5))]
    else:
        up = sum(ordinary)
        down = n-up
        a = 0
        plane = []
        for ordinary_edge in ordinary:
            a += -down if ordinary_edge else up
            t = F(2)**a
            plane.append((t,1/t))
        assert a==0
    # In plane coordinates, x is the right line evaluation and y
    # is the left line evaluation for an ordinary block choice.
    vertices = [prescribed_evaluations((b,a),lines[x],lines[y]) for a,b in plane]
    assert all(parameter_test(vertices[i-1],vertices[i],pair,lines,dot)
               for i,pair in enumerate(pairs))
    return vertices


def generic_cycle(predicted, pairs, fixed, T, base_labels):
    dot,meet,through,G = (T[x] for x in ("dot","meet","through","G"))
    existing = dict(fixed)
    for u in base_labels:
        for k in count(1):
            proposed = (F(k),F(-1),F(k*k+3))
            if G["generic"](existing|{u:proposed}):
                existing[u]=proposed
                break
    n = len(predicted)
    # Vertex i is the crossing of support i and support i+1.
    canonical = [meet(existing,base_labels[i],base_labels[(i+1)%n]) for i in range(n)]
    for k in count(2):
        w = F(1,2**k)
        points = [tuple(x+w*(y-x) for x,y in zip(p,q,strict=True))
                  for p,q in zip(predicted,canonical,strict=True)]
        if not all(parameter_test(points[i-1],points[i],pair,fixed,dot)
                   for i,pair in enumerate(pairs)):
            continue
        lines = fixed|{u:through(points[i-1],points[i]) for i,u in enumerate(base_labels)}
        if G["generic"](lines):
            return lines,points,k


def switched_cycle(pairs, fixed, T, base_labels):
    dot,meet = T["dot"],T["meet"]
    n = len(pairs)
    labels = {u for pair in pairs for u in pair}
    if len(labels)==2:
        predicted = two_receiver_vertices(pairs,fixed,dot)
        return (*generic_cycle(predicted,pairs,fixed,T,base_labels),"two_fixed_receivers",0)
    if len(set.intersection(*(set(p) for p in pairs)))==1 and all(p[1]==pairs[0][1] for p in pairs):
        # Reversing traversal swaps the blocks on every connector.
        order = list(reversed(range(n)))
        rev = [pairs[i][::-1] for i in order]
        pts,k = near_corner_vertices(rev,fixed,meet,dot)
        predicted = [pts[n-2-i] for i in range(n)]
        method = "reverse_corner_schedule"
    else:
        predicted,k = near_corner_vertices(pairs,fixed,meet,dot)
        method = "corner_schedule"
    return (*generic_cycle(predicted,pairs,fixed,T,base_labels),method,k)


def free_extensions(lines, profile, companions, T):
    fixed = dict(lines)
    serial = count(max(profile)+1)
    pairs = []
    for row in companions:
        pair = []
        for u in row:
            if u is None:
                u = next(serial)
                for k in count(1):
                    line = (F(k),F(-1),F(k*k+5))
                    if T["G"]["generic"](fixed|{u:line}):
                        fixed[u] = line
                        break
            pair.append(u)
        pairs.append(tuple(pair))
    return fixed,pairs


def pair_cluster_plans(fixed, pairs, labels, marked_group, T):
    """Candidates for two connector supports sharing the same two centers."""
    dot,meet,through = (T[x] for x in ("dot","meet","through"))
    G = T["G"]
    x,y = labels
    receivers = [set((pairs[i][1],pairs[(i+1)%2][0])) for i in range(2)]
    joint = receivers[0]&receivers[1]
    pivot = marked_group if marked_group is not None else 0
    if not joint:
        bases = [G["distinct_anchor"](sorted(r),fixed) for r in receivers]
        # Move the virtual anchors off every free line at a scale larger
        # than the subsequent rotation of the two aliased supports.
        for k in count(5):
            h = F(1,2**k)
            trial = [(p[0]+(j+1)*h,p[1]+(j+1)*h*h) for j,p in enumerate(bases)]
            if trial[0]!=trial[1] and all(dot(l,(*p,1)) for p in trial for l in fixed.values()):
                base = through(*trial)
                if all(parameter_test(trial[i-1],trial[i],pair,fixed,dot)
                       for i,pair in enumerate(pairs)):
                    centers = trial
                    break
        for k in count(2):
            eps = F(1,2**k)
            p = centers[pivot]
            n = base[:2]
            lines = {}
            for u,s in zip(labels,(-1,1),strict=True):
                a,b = (n[0]-s*eps*n[1],n[1]+s*eps*n[0])
                lines[u] = (a,b,-dot((a,b),p))
            yield lines,centers
    else:
        u,v = sorted(joint)
        origin = meet(fixed,u,v)
        for k in count(1):
            point = (F(k),F(k*k))
            reflected = (2*origin[0]-point[0],2*origin[1]-point[1])
            if all(dot(l,(*z,1)) for l in fixed.values() for z in (point,reflected)):
                break
        centers = [None,None]
        centers[1-pivot] = point
        centers[pivot] = (2*origin[0]-point[0],2*origin[1]-point[1])
        p = centers[pivot]
        base = through(*centers)
        for k in count(2):
            eps = F(1,2**k)
            lines = {}
            for i,w in enumerate(labels):
                for s in (-1,1):
                    a,b = (base[0]-s*eps*base[1],base[1]+s*eps*base[0])
                    row = (a,b,-dot((a,b),p))
                    if all(T["determinant"](row,fixed[z]) for z in pairs[i]):
                        coords = [dot((-b,a),q) for q in (centers[i-1],centers[i])]
                        contacts = [dot((-b,a),meet(fixed|{w:row},w,z)) for z in pairs[i]]
                        if ((max(coords[0],contacts[0])<min(coords[1],contacts[1])) or
                            (max(coords[1],contacts[1])<min(coords[0],contacts[0]))):
                            lines[w] = row
                            break
            if len(lines)==2 and T["determinant"](lines[x],lines[y]):
                yield lines,centers


def one_shared_receiver(profile, fixed, augmented, pairs, label, labels,
                        pivot, group_of, extras, T):
    """Place two near-parallel long supports across a shared horizontal receiver."""
    dot,meet,through,det = (T[z] for z in ("dot","meet","through","determinant"))
    owners = {(i-1)%2 if pair[0]==label else i : labels[i] for i,pair in enumerate(pairs)}
    other = [next(v for v in (pairs[i][1],pairs[(i+1)%2][0]) if v!=label)
             for i in range(2)]
    start,end = [meet(augmented,label,v) for v in other]
    right = tuple(b-a for a,b in zip(start,end,strict=True))
    up = augmented[label][:2]
    def point(x,y):
        return tuple(a+x*b+y*c for a,b,c in zip(start,right,up,strict=True))
    crossings = {v:det(tuple(b-a for a,b in zip(start,meet(augmented,label,v),strict=True)),up)
                   /det(right,up) for v in augmented if v!=label}
    alpha = (next(lo+(hi-lo)/j for j in count(2) if lo+(hi-lo)/j not in crossings.values())
             for lo,hi in ((F(1,4),F(1,3)),(F(2,3),F(3,4))))
    a = tuple(alpha)
    u,v = F(1,8),F(2)
    k = (a[pivot]-u)/(v-a[pivot])
    slope_sign = {}
    for w,(_,row) in extras.items():
        if label in row:
            second = next((z for z in row if z!=label),None)
            slope_sign[w] = -sign(crossings[second]-a[group_of[w]]) if second is not None else 1
    for precision in count(4):
        t = F(1,2**precision)
        h = t*t
        centers = [point(z,h*(z-u)) for z in a]
        if any(centers[group_of[w]]==anchor for w,(anchor,_) in extras.items()
               if w not in slope_sign):
            continue
        chosen = {
            owners[0]:through(point(0,-h*u),point(1,h*(1-u))),
            owners[1]:through(point(0,h*k*v),point(1,h*k*(v-1))),
        }
        for j,(w,(anchor,_)) in enumerate(sorted(extras.items()),1):
            i = group_of[w]
            slope = slope_sign.get(w)
            if slope is not None:
                other_point = point(a[i]+1,h*(a[i]-u)+slope*j*t)
                chosen[w] = through(centers[i],other_point)
            else:
                x,y,_ = through(centers[i],anchor)
                normal = (x-j*t*y,y+j*t*x)
                chosen[w] = (*normal,-dot(normal,centers[i]))
        if T["G"]["orders_valid"](profile,fixed|chosen):
            return fixed|chosen


def put_other_supports(profile, fixed, anchors, start, group_of, T, extras):
    dot,meet,through,G = (T[x] for x in ("dot","meet","through","G"))
    lines = fixed|start
    for u,j in sorted(group_of.items()):
        p = anchors[j]
        a,b,_ = through(extras[u][0],p)
        for k in count(2):
            t = F(1,2**k)
            v = (a-t*b,b+t*a)
            proposed = (*v,-dot(v,p))
            if not all(T["determinant"](proposed,l) for l in lines.values()):
                continue
            positions = {z:(p if z not in fixed else meet(fixed|{u:proposed},z,u))
                         for row in profile[u] for z in row}
            if G["separate"](positions,profile[u],G["SIDE"].axis(proposed)):
                lines[u]=proposed
                break
    return lines


def cycle_layout(profile, part, fixed, T, same_block_insert):
    dot,meet,through,move = (T[x] for x in ("dot","meet","through","move"))
    G = T["G"]
    seq = [min(part)]
    adjacent = {u:[v for row in profile[u] for v in row if v in part] for u in part}
    seq.append(min(adjacent[seq[0]]))
    while len(seq)<len(part):
        seq.append(next(v for v in adjacent[seq[-1]] if v!=seq[-2]))
    crosses = {u for u in seq if all(any(v in part for v in row) for row in profile[u])}
    m = len(crosses)
    if not m:
        lines,counts = same_block_insert(profile,fixed,G,dot,meet,through)
        assert counts==[len(part)]
        return lines,{"switched":0,"construction":"one_block_pivot"}
    start = next(i for i,u in enumerate(seq) if u in crosses)
    seq = seq[start:]+seq[:start]
    labels = []
    group_of = {}
    extras = {}
    receivers = []
    previous,following = {},{}
    for i,u in enumerate(seq):
        prev,nxt = seq[i-1],seq[(i+1)%len(seq)]
        if u in crosses:
            labels.append(u)
            previous[u],following[u] = prev,nxt
            rows = (next(r for r in profile[u] if v in r) for v in (prev,nxt))
            receivers.append(tuple(next((v for v in r if v in fixed),None) for r in rows))
        else:
            group_of[u] = len(labels)-1
            rest = next(r for r in profile[u] if prev not in r)
            extras[u] = (G["distinct_anchor"](rest,fixed),rest)
    augmented,pairs = free_extensions(fixed,profile,receivers,T)
    if m>=3:
        scaffold,points,_,mode,_ = switched_cycle(pairs,augmented,T,labels)
        lines = put_other_supports(profile,fixed,points,{u:scaffold[u] for u in labels},
                                   group_of,T,extras)
        assert G["orders_valid"](profile,lines)
        return lines,{"switched":m,"construction":mode}

    if m==2:
        u,v = labels
        marked_group = 0 if following[u]==v else 1 if following[v]==u else None
        groups = [set((pairs[i][1],pairs[(i+1)%2][0])) for i in range(2)]
        common = groups[0]&groups[1]
        if len(common)==1:
            shared, = common
            pivot = marked_group if marked_group is not None else 0
            lines = one_shared_receiver(profile,fixed,augmented,pairs,shared,labels,
                                        pivot,group_of,extras,T)
            return lines,{"switched":m,"construction":"two_connector_shared_receiver"}
        for scaffold,centers in pair_cluster_plans(augmented,pairs,labels,marked_group,T):
            if not all(T["determinant"](scaffold[u0],l)
                       for u0 in scaffold for l in fixed.values()):
                continue
            lines = put_other_supports(profile,fixed,centers,scaffold,group_of,T,extras)
            if G["orders_valid"](profile,lines):
                return lines,{"switched":m,"construction":"two_connector_pivots"}

    u, = labels
    for k in count(1):
        trial = (F(k),F(-1),F(k*k+3))
        if G["generic"](augmented|{u:trial}):
            break
    local = augmented|{u:trial}
    a,b = [meet(local,u,v) for v in pairs[0]]
    for k in count(1):
        p = move(a,(b[0]-a[0],b[1]-a[1]),F(1,2**k))
        if all(dot(l,(*p,1)) for l in fixed.values()):
            break
    first = put_other_supports(profile,fixed,[p],{u:trial},group_of,T,extras)
    step = (b[0]-a[0],b[1]-a[1])
    for k in count(2):
        delta = F(1,2**k)
        lines = dict(first)
        for q,side in ((previous[u],-1),(following[u],1)):
            normal = first[q][:2]
            lines[q] = (*normal,-dot(normal,move(p,step,side*delta)))
        if G["orders_valid"](profile,lines):
            return lines,{"switched":m,"construction":"one_connector_pivot"}


def private_max_two(profile, fixed, T, tree_insert, same_block_insert):
    G = T["G"]
    constrained = {u for u,row in profile.items() if G["is_split"](row)}
    graph = {u:{v for row in profile[u] for v in row if v in constrained}
             for u in sorted(constrained)}
    if any(len(x)>2 for x in graph.values()):
        raise ValueError("the constrained private graph exceeds degree two")
    placed = dict(fixed)
    counts = []
    groups = list(T["CIRCLE"]["components"](graph))
    for part in groups:
        keep = fixed.keys()|part
        rows = {u:tuple(tuple(v for v in row if v in keep) for row in blocks)
                for u,blocks in profile.items() if u in keep}
        if len(part)>=3 and all(len(graph[u])==2 for u in part):
            lines,info = cycle_layout(rows,part,fixed,T,same_block_insert)
        else:
            lines,records = tree_insert(rows,fixed,G,T["dot"],T["meet"],T["through"])
            info = {"forest_records":records}
        placed.update((u,lines[u]) for u in part)
        counts.append(info)

    ideal = dict(fixed)
    for u in sorted(constrained):
        for k in count(1):
            limit = (F(k),F(-1),F(k*k+11))
            if G["generic"](ideal|{u:limit}):
                ideal[u] = limit
                break
    assert G["orders_valid"](profile,placed)
    for k in count(2):
        t = F(1,2**k)
        drawn = fixed|{u:tuple(a+t*(b-a) for a,b in zip(placed[u],ideal[u],strict=True))
                       for u in constrained}
        if G["orders_valid"](profile,drawn) and G["generic"](drawn):
            return drawn,counts

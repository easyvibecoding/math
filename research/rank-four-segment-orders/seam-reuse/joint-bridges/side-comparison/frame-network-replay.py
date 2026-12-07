"""Construct rational layouts for networks of three-ear frames."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, count
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
EAR = runpy.run_path(str(HERE / "ear-frame-replay.py"))
G = EAR["G"]
det = EAR["det"]


def scale(t, z):
    return tuple(t*a for a in z)


def sub(a, b):
    return tuple(x-y for x,y in zip(a,b,strict=True))


def incidence(rows):
    ends = defaultdict(list)
    for v, row in rows.items():
        for edge, sign in row:
            ends[edge].append((v,sign))
    assert all(len(pair) in (1,2) for pair in ends.values())
    return dict(ends)


def parts(rows, omitted=()):
    edges = incidence(rows)
    graph = {v:[] for v in rows}
    for edge,pair in edges.items():
        if edge not in omitted and len(pair)==2:
            (u,_),(v,_) = pair
            graph[u].append(v)
            graph[v].append(u)
    unseen = set(rows)
    while unseen:
        root = min(unseen)
        seen, queue = {root},[root]
        for v in queue:
            for u in graph[v]:
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
        unseen -= seen
        yield {v:rows[v] for v in sorted(seen)}


def bridges(rows):
    return {e for e,pair in incidence(rows).items()
            if len(pair)==2 and len(list(parts(rows,(e,))))>1}


def coordinate_forms(rows, internal_only=False):
    ends = incidence(rows)
    edges = sorted(e for e,pair in ends.items() if len(pair)==2 or not internal_only)
    matrix = [[Q(dict(row).get(e,0)) for e in edges] for row in rows.values()]
    r,pivots = 0,[]
    for i in range(len(edges)):
        pivot = next((k for k in range(r,len(matrix)) if matrix[k][i]),None)
        if pivot is None:
            continue
        matrix[r],matrix[pivot] = matrix[pivot],matrix[r]
        matrix[r] = [x/matrix[r][i] for x in matrix[r]]
        for j in range(len(matrix)):
            a = matrix[j][i]
            if j!=r and a:
                matrix[j] = [x-a*y for x,y in zip(matrix[j],matrix[r],strict=True)]
        pivots.append(i)
        r+=1
    free = [j for j in range(len(edges)) if j not in pivots]
    basis = {j:[Q(j==k) for k in free] for j in free}
    for r,j in enumerate(pivots):
        basis[j] = [-matrix[r][k] for k in free]
    return {edge:tuple(basis[i]) for i,edge in enumerate(edges)}


def choose_free(forms):
    if not forms:
        return ()
    n = len(forms[0])
    assert all(any(row) for row in forms)
    for t in count(1):
        z = tuple(t**i for i in range(n))
        if all(sum(a*b for a,b in zip(row,z,strict=True)) for row in forms):
            return z


def kernel_vectors(rows, cores, internal_only=False):
    forms = coordinate_forms(rows,internal_only)
    pairs = [(e,f) for v in cores for (e,_),(f,_) in combinations(rows[v],2)]
    ends = incidence(rows)
    x = choose_free([u for e,u in forms.items() if len(ends[e])==2 or any(e in p for p in pairs)])
    assert x
    X = {e:sum(a*b for a,b in zip(u,x,strict=True)) for e,u in forms.items()}
    y = choose_free([tuple(X[e]*b-X[f]*a for a,b in zip(forms[e],forms[f],strict=True))
                     for e,f in pairs])
    assert y
    return {e:(X[e],sum(a*b for a,b in zip(u,y,strict=True))) for e,u in forms.items()}


def local(rows, vectors, v):
    return [scale(s,vectors[e]) for e,s in rows[v]]


def balanced(vectors):
    signs = [det(vectors[i-1],vectors[i]) for i in range(3)]
    return all(x>0 for x in signs) or all(x<0 for x in signs)


def twisted_gauge(rows, exceptional=None):
    adjacency = {v:[] for v in rows}
    for e,pair in incidence(rows).items():
        (u,a),(v,b) = pair
        value = a*b*(1 if e==exceptional else -1)
        adjacency[u].append((v,value))
        adjacency[v].append((u,value))
    start = min(rows)
    signs, queue = {start:1},[start]
    for v in queue:
        for w,ratio in adjacency[v]:
            s = signs[v]*ratio
            if w in signs:
                if signs[w]!=s:
                    return None
            else:
                signs[w]=s
                queue.append(w)
    assert set(signs)==set(rows)
    return {v:tuple((e,signs[v]*s) for e,s in row) for v,row in rows.items()}


def bounded_piece(rows, boundary):
    ends = incidence(rows)
    (e,pair),(f,other) = sorted((e,p) for e,p in ends.items() if len(p)==1)
    (u,a),(v,b) = pair[0],other[0]
    assert u!=v
    interior = set(rows)-{u,v}
    p,q = scale(a,boundary[e]),scale(b,boundary[f])
    if not interior:
        one,two = sorted(g for g,z in ends.items() if len(z)==2)
        P,Q2 = scale(-1,p),q
        assert det(P,Q2)
        return {e:boundary[e],f:boundary[f],
                one:scale(dict(rows[u])[one],sub(P,scale(Q(1,2),Q2))),
                two:scale(dict(rows[u])[two],sub(Q2,scale(Q(1,2),P)))}
    values = kernel_vectors(rows,interior,internal_only=True)

    def far_edge(x, y):
        return next((e,s) for e,s in rows[x] if len(ends[e])==2
                    and all(z!=y for z,_ in ends[e]))

    (g,c),(h,d) = far_edge(u,v),far_edge(v,u)
    for t in count():
        turned = {edge:(x-t*y,t*x+y) for edge,(x,y) in values.items()}
        if det(turned[g],p) and det(turned[h],q):
            break
    for k in count(2):
        delta = Q(1,2**k)
        test = turned | {g:sub(turned[g],scale(c*delta,p)),
                         h:sub(turned[h],scale(d*delta,q)),
                         e:boundary[e], f:boundary[f]}
        if all(balanced(local(rows,test,v)) for v in rows):
            return test


def directions_for_block(rows):
    ends = incidence(rows)
    stubs = [e for e,pair in ends.items() if len(pair)==1]
    if len(stubs)>=2:
        return kernel_vectors(rows,rows),"two_or_more_free_ears"
    if stubs:
        edge, = stubs
        v,s = ends[edge][0]
        values = kernel_vectors(rows,set(rows)-{v})
        (e,a),(f,b) = [(g,t) for g,t in rows[v] if g!=edge]
        for k in count():
            delta = Q(0) if k==0 else Q(1,2**k)
            x,y = values[f]
            test = values | {f:(x-delta*y,y+delta*x)}
            p,q = scale(a,test[e]),scale(b,test[f])
            if det(p,q) and all(balanced(local(rows,test,w)) for w in rows if w!=v):
                test[edge] = scale(s,(-p[0]-q[0],-p[1]-q[1]))
                return test,"one_free_ear"
    if twisted_gauge(rows) is not None:
        return kernel_vectors(rows,rows),"ordinary_circulations"
    defect = next(((e,gauge) for e in sorted(ends)
                   if (gauge:=twisted_gauge(rows,e)) is not None),None)
    if defect is None:
        return kernel_vectors(rows,rows),"independent_signed_coordinates"
    if len(rows)==2:
        assert len(ends)==3
        return None,"mixed_three_shared_ears"
    exceptional, switched = defect
    cut = bridges_for_deleted_edge(switched,exceptional) | {exceptional}
    pins = {e:(Q(1),Q(i)) for i,e in enumerate(sorted(cut))}
    values = dict(pins)
    for part in parts(switched,cut):
        # The exceptional ear may have both of its ends in one component.
        stubs = {(v,e):max(ends)+1+i for i,(v,e) in
                 enumerate((v,e) for v,row in part.items() for e,_ in row if e in cut)}
        separated = {v:tuple((stubs.get((v,e),e),s) for e,s in row)
                     for v,row in part.items()}
        boundary = {stub:pins[e] for (_,e),stub in stubs.items()}
        values.update({e:w for e,w in bounded_piece(separated,boundary).items()
                       if e not in boundary})
    return values,"single_defect_blocks"


def bridges_for_deleted_edge(rows, removed):
    assert len(list(parts(rows,(removed,))))==1
    return {e for e in incidence(rows) if e!=removed and len(list(parts(rows,(e,removed))))>1}


def geometry_directions(rows):
    assert len(list(parts(rows)))==1
    cut = bridges(rows)
    pieces = [directions_for_block(p) for p in parts(rows,cut)]
    assert all(v is not None for v,_ in pieces) or len(pieces)==1
    if any(v is None for v,_ in pieces):
        return None,[case for _,case in pieces]
    merged = dict(pieces[0][0])
    todo = [v for v,_ in pieces[1:]]
    while todo:
        i,e = next((i,e) for i,part in enumerate(todo) for e in part.keys() & merged.keys())
        child = todo.pop(i)
        (x,y),(u,v) = child[e],merged[e]
        norm = x*x+y*y
        a,b = (x*u+y*v)/norm,(x*v-y*u)/norm
        moved = {edge:(a*x-b*y,b*x+a*y) for edge,(x,y) in child.items()}
        assert moved[e]==merged[e]
        merged.update(moved)
    assert all(balanced(local(rows,merged,v)) for v in rows)
    return merged,[case for _,case in pieces]


def distinct_directions(rows, directions):
    ears = {e:i for i,e in enumerate(sorted(directions))}
    for k in count():
        h = Q(0) if k==0 else Q(1,2**k)
        vectors = {e:(x+h,y+h*ears[e]) for e,(x,y) in directions.items()}
        if (all(x for x,_ in vectors.values())
                and all(det(*pair) for pair in combinations(vectors.values(),2))
                and all(balanced(local(rows,vectors,v)) for v in rows)):
            return vectors


def flip_certificate(rows, vectors):
    initial = {e:1 if x>0 else -1 for e,(x,_) in vectors.items()}
    status = dict(initial)
    sequence = sorted(vectors,key=lambda e:vectors[e][1]/vectors[e][0])
    for edge in sequence:
        assert all(len({s*status[e] for e,s in row})==2 for row in rows.values())
        status[edge] *= -1
    assert status=={e:-s for e,s in initial.items()}
    assert all(len({s*status[e] for e,s in row})==2 for row in rows.values())
    return len(sequence)


def make_layout(rows, vectors):
    ears = {e:i for i,e in enumerate(sorted(vectors))}
    n = len(ears)
    fixed = {ears[e]:(y,-x,Q(0)) for e,(x,y) in vectors.items()}
    profile = {i:[(),()] for i in fixed}
    initial = dict(fixed)
    for k,v in enumerate(rows):
        cue = local(rows,vectors,v)
        w = [scale(abs(det(cue[i-1],cue[(i+1)%3])),cue[i]) for i in range(3)]
        start = n+3*k
        for i,(edge,sign) in enumerate(rows[v]):
            a,b = start+i,start+(i+1)%3
            ear = ears[edge]
            prev_ear = ears[rows[v][i-1][0]]
            initial[a] = EAR["line"](scale(-1,w[i]),w[i-1])
            profile[a] = ((start+(i-1)%3,ear),(b,prev_ear))
            target = (a,b) if sign==1 else (b,a)
            for j in range(2):
                profile[ear][j] += (target[j],)
    return regular_layout(initial,profile,fixed)


def regular_layout(initial, profile, fixed, extra_check=lambda _:True):
    target = dict(fixed)
    for v in sorted(initial.keys()-fixed.keys()):
        forbidden = {Q(-a,b) for a,b,_ in target.values() if b}
        m = next(Q(i) for i in count() if i not in forbidden)
        intersections = {G["meeting"](target,a,b) for a,b in combinations(target,2)
                         if det(target[a][:2],target[b][:2])}
        bad = {y-m*x for x,y in intersections} | {0}
        b = next(Q(i) for i in count(1) if i not in bad)
        target[v] = (m,Q(-1),b)
    for k in count(1):
        h=Q(1,2**k)
        lines={v:tuple((1-h)*a+h*b for a,b in zip(initial[v],target[v],strict=True)) for v in profile}
        if (all(det(lines[a][:2],lines[b][:2]) for a,b in combinations(lines,2))
                and all(G["determinant"](*map(lines.__getitem__,triple))
                        for triple in combinations(lines,3) if any(v not in fixed for v in triple))
                and G["orders_valid"](profile,lines) and extra_check(lines)):
            return G["literal"](profile,lines)


def network(edges, defects=()):
    rows=defaultdict(list)
    for i,(a,b) in enumerate(edges):
        rows[a].append((i,1))
        rows[b].append((i,1 if i in defects else -1))
    assert all(len(r)==3 for r in rows.values())
    return {v:tuple(rows[v]) for v in sorted(rows)}


def replay():
    K4 = tuple(combinations(range(4),2))
    petersen = ([(i,(i+1)%5) for i in range(5)]
                +[(i+5,(i+2)%5+5) for i in range(5)]+[(i,i+5) for i in range(5)])
    digons = ((0,1),(0,1),(1,2),(2,3),(2,3),(3,0))
    leaf = tuple((a,b) for a,b in K4 if (a,b)!=(0,1))+((0,4),(1,4))
    three_blocks = (leaf+tuple((a+5,b+5) for a,b in K4 if (a,b)!=(0,1))
                    +tuple((a+9,b+9) for a,b in leaf)+((4,5),(6,13)))
    graphs = {
        "petersen":network(petersen),
        "balanced_signed":network(K4,(0,1,2)),
        "no_single_defect":network(K4,(0,5)),
        "single_defect":network(K4,(0,)),
        "two_digons":network(digons,(2,)),
        "bridge_blocks":network(three_blocks,(0,3,9,17)),
        "three_parallel_mixed":network(((0,1),(0,1),(0,1)),(0,)),
    }
    out={}
    for key,rows in graphs.items():
        directions,cases = geometry_directions(rows)
        if directions is None:
            exact = EAR["replay"]()
            assert all((0,1,s) in exact["paired_outcomes"] for s in (-1,1))
            detail = {"verified_by_paired_frames":True}
        else:
            vectors = distinct_directions(rows,directions)
            detail = make_layout(rows,vectors) | {"single_flips":flip_certificate(rows,vectors)}
        out[key] = {"frames":len(rows),"cases":cases,**detail}
    return out


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True))

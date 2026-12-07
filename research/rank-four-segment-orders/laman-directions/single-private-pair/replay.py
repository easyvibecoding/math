"""Construct terminal cases for two block trails with one private support each."""
from fractions import Fraction as Q
from itertools import count, product
import json
from pathlib import Path
import runpy

INC = runpy.run_path(str(Path(__file__).with_name("base.py")))
BASE, MANY = INC["BASE"], INC["MANY"]
edge = BASE["edge"]


def path_edges(rows):
    return {edge(a,b) for p in rows for a,b in zip(p,p[1:])}


def qsigns(rows):
    return {p[i]:sign for p in rows for i,sign in ((0,-1),(-1,1))}


def begins(paths):
    return tuple(next((u for u in paths[c] if len(u)==2),()) for c in range(2))


def find_tiles(paths, other):
    tiles,triangles = [],[]
    for path in paths:
        flags = [False]+[edge(a,c) in other for a,c in zip(path,path[2:])]+[False]
        for i in range(1,len(path)-1):
            if not flags[i] or flags[i-1]:
                continue
            if flags[i+1]:
                assert not flags[i+2]
                tiles.append(tuple(path[i-1:i+3]))
            else:
                triangles.append(tuple(path[i-1:i+2]))
    assert len(triangles) <= 1
    return tiles,(triangles[0] if triangles else ())


def shape(paths):
    red,blue = map(path_edges,paths)
    short = begins(paths)
    r_tiles,r_tri = find_tiles(paths[0],blue)
    b_tiles,b_tri = find_tiles(paths[1],red)
    red_sets,blue_sets = ({frozenset(tile) for tile in row}
                          for row in (r_tiles,b_tiles))
    assert red_sets == blue_sets
    assert sum(map(len,r_tiles)) == len(set().union(*red_sets))
    extras = set().union(*short,r_tri,b_tri)
    shared = {u for p in paths[0] for u in p}
    assert extras.isdisjoint(set().union(*red_sets))
    assert extras | set().union(*red_sets) == shared
    return r_tiles,r_tri,b_tri,short


def small_frames(paths):
    w = words_from_labels(paths)
    pri = w[0][0],w[1][0]
    profile,shared = BASE["input_profile"](*w)
    red,blue = map(path_edges,paths)
    options = []
    for color in range(2):
        valid = []
        nodes = sorted(shared)
        for ranks in INC["permutations"](range(len(nodes))):
            saved = dict(zip(nodes,map(Q,ranks),strict=True))
            if BASE["color_rows_valid"](profile,{pri[color]},saved,{}):
                valid.append(saved)
        options.append(valid)
    for p,q in product(*options):
        if not (all(abs(p[u]-p[v])<=abs(q[u]-q[v]) for u,v in red) and
                all(abs(p[u]-p[v])>=abs(q[u]-q[v]) for u,v in blue)):
            continue
        found = BASE["shared_coefficients"](w,p,q)
        if found is not None:
            (d,m),orders,tested,_ = found
            for exp in count(10):
                d1,m1 = [{u:axis[u]+Q(i,2**exp) for i,u in enumerate(order)}
                          for axis,order in zip((d,m),orders,strict=True)]
                left = {u:(d1[u]-m1[u])/2 for u in p}
                right = {u:(d1[u]+m1[u])/2 for u in p}
                if all(sign*(d1[v]-d1[u])*(m1[v]-m1[u])>0 for u,v,sign in tested) and (
                        BASE["color_rows_valid"](profile,{pri[0]},left,{}) and
                        BASE["color_rows_valid"](profile,{pri[1]},right,{})):
                    return normalize(left,paths[0]),normalize(right,paths[1])
    raise AssertionError("small comparison frame missing")


def words_from_labels(paths):
    n = max(u for p in paths[0] for u in p)+1
    return tuple((u,*row[0],u,*row[1][::-1]) for u,row in zip((n,n+1),paths,strict=True))


def normalize(data, paths):
    lo = max(data[p[0]] for p in paths)
    hi = min(data[p[-1]] for p in paths)
    if lo >= hi:
        data = {v:-t for v,t in data.items()}
        lo = max(data[p[0]] for p in paths)
        hi = min(data[p[-1]] for p in paths)
    assert lo < hi
    return {v:t-(lo+hi)/2 for v,t in data.items()}


def has_tile_gap(paths, first, second):
    path = next(p for p in paths if first in p)
    assert second in path
    return abs(path.index(first)-path.index(second))>1


def parts(paths):
    tiles,rt,bt,(rs,bs) = shape(paths)
    swap = (not rs and bool(bs)) or (bool(bt) and not rt and bool(bs) and bool(rs))
    if rt and bt and rt[1] != bt[1] and not swap:
        w,z = bt[1],rt[1]
        red = next(p for p in paths[0] if w in p)
        a = min((rt[0],rt[2]),key=lambda u:abs(red.index(u)-red.index(w)))
        blue = next(p for p in paths[1] if z in p)
        b = min((bt[0],bt[2]),key=lambda u:abs(blue.index(u)-blue.index(z)))
        swap = not has_tile_gap(paths[0],w,a) and has_tile_gap(paths[1],z,b)
    if swap:
        paths = paths[::-1]
        tiles,rt,bt,(rs,bs) = shape(paths)
    pure = [p for p in paths[1] if any(set(p)==set(t) for t in tiles)]
    if len(pure)==1:
        p, = pure
        _,a,_,_ = next(t for t in tiles if set(t)==set(p))
        if p[0]!=a:
            paths = (paths[0],tuple(row[::-1] for row in paths[1]))
            tiles,rt,bt,(rs,bs) = shape(paths)
    return paths,tiles,rt,bt,rs,bs,pure


def nontiles(paths,rt,bt,rs,bs):
    if not rs:
        assert not bs
        return {},{}
    rs_sign,bs_sign = map(qsigns,paths)
    sx = lambda v: rs_sign.get(v,1)
    sy = lambda v: bs_sign.get(v,1)
    x,y = rs
    p,q = {x:Q(-1),y:Q(1)},{x:Q(10*sy(x)),y:Q(20*sy(y))}
    if not bs:
        if bt:
            z = bt[1]
            p[z],q[z] = Q(60*sx(z)),Q(0)
        return p,q
    if set(rs)&set(bs):
        s, = set(rs)&set(bs)
        x, = set(rs)-{s}
        b, = set(bs)-{s}
        p[b] = Q(10*sx(b))
        q[s],q[b],q[x] = Q(sy(s)),Q(sy(b)),Q(10*sy(x))
        return p,q
    if rt and bt:
        z,w = rt[1],bt[1]
        red_long = next(path for path in paths[0] if z in path)
        near = min((rt[0],rt[2]),key=lambda u:abs(red_long.index(u)-red_long.index(w)))
        if z == w or not has_tile_gap(paths[0],w,near):
            extras = set(rs+bs+rt+bt)
            inner = tuple(tuple(tuple(u for u in path if u in extras) for path in rows) for rows in paths)
            assert all(edge(u,v) in path_edges(paths[c]) for c,rows in enumerate(inner)
                       for path in rows for u,v in zip(path,path[1:]))
            return small_frames(inner)
    if not rt:
        assert not bt
        red_long = next(path for path in paths[0] if bs[0] in path)
        a,b = sorted(bs,key=red_long.index)
        p[a],p[b],q[a],q[b] = Q(-100),Q(100),Q(sy(a)),Q(sy(b))
        return p,q
    red_long = next(path for path in paths[0] if rt[1] in path)
    a,z,b = sorted(rt,key=red_long.index)
    q[a],q[b] = Q(sy(a)),Q(sy(b))
    p[a],p[z],p[b] = Q(-10),Q(0),Q(10)
    blue = path_edges(paths[1])
    neighbors = [v for v in rs if edge(v,z) in blue]
    assert len(neighbors) <= 1
    if neighbors:
        v, = neighbors
        assert v not in bs_sign or z not in bs_sign
        q[z] = Q(100*bs_sign.get(v,sy(z)))
        q[v] = q[z]
    else:
        q[z] = Q(100*sy(z))
    if bt:
        w = bt[1]
        p[w],q[w] = Q(-1000 if red_long.index(w)<red_long.index(a) else 1000),Q(0)
    return p,q


def choose_centers(paths,tiles,p,q):
    if not tiles:
        return {}
    at_tile = {u:tile for tile in tiles for u in tile}
    redunits = [tuple(at_tile[u] if u in at_tile else u
                      for u in path if u not in at_tile or u == at_tile[u][0])
                for path in paths[0]]
    blue = path_edges(paths[1])
    X = {u:p[u]+q[u] for u in p}
    negY = {u:p[u]-q[u] for u in p}
    limit = 20+max(map(abs,(*X.values(),*negY.values())),default=Q(0))
    at = {}
    for units in redunits:
        j = 0
        while j < len(units):
            if units[j] not in tiles:
                j += 1
                continue
            i = j
            while j < len(units) and units[j] in tiles:
                j += 1
            lo = X[units[i-1]] if i else -limit
            hi = X[units[j]] if j<len(units) else limit
            scope = {u for tile in units[i:j] for u in tile}
            intervals = [tuple(sorted((X[u],negY[u]))) for u in p
                         if any(edge(u,v) in blue for v in scope)]
            breaks = sorted({lo,hi,*[x for pair in intervals for x in pair if lo<x<hi]})
            def allowed(l,r):
                return l<r and all(r<=a or b<=l for a,b in intervals)
            a,b = next((l,r) for l,r in zip(breaks,breaks[1:]) if allowed(l,r))
            for divisor in count(j-i+1):
                ordered = [a+(b-a)*Q(k,divisor) for k in range(1,j-i+1)]
                if set(ordered).isdisjoint(at.values()):
                    break
            at.update(zip(units[i:j],ordered,strict=True))
    return at


def place_tiles(paths,tiles,p,q,pure):
    if len(pure)==2:
        assert not p and len(tiles)==2
        q_sign = qsigns(paths[1])
        for u,a,b,j in tiles:
            axis_b = (1,21,9,29) if q_sign[a]>0 else (11,0,29,18)
            scale = Q(1,10)
            center = (axis_b[1]+axis_b[2])*scale/2
            p.update({z:Q(i)-Q(3,2) for i,z in enumerate((u,a,b,j))})
            q.update({z:scale*t-center for z,t in zip((u,a,b,j),axis_b,strict=True)})
        return
    at = choose_centers(paths,tiles,p,q)
    values = sorted(set(at.values()) | {p[u]+q[u] for u in p} | {p[u]-q[u] for u in p})
    eps = min([Q(1),*[b-a for a,b in zip(values,values[1:])]])/100
    height = max(map(abs,values),default=0)+10
    needs = qsigns(paths[1])
    for u,a,b,j in tiles:
        t = at[u,a,b,j]
        A = (t-2*eps,-t-2*eps) if needs.get(a,-1)<0 else (t-Q(3,2)*eps,-t+Q(7,4)*eps)
        B = (t+2*eps,-t+2*eps) if needs.get(b,1)>0 else (t+Q(3,2)*eps,-t-Q(7,4)*eps)
        coordinates = ((t-eps,height),A,B,(t+eps,-height))
        for v,(X,Y) in zip((u,a,b,j),coordinates,strict=True):
            p[v],q[v] = (X-Y)/2,(X+Y)/2


def terminal(paths):
    paths,tiles,rt,bt,rs,bs,pure = parts(paths)
    p,q = nontiles(paths,rt,bt,rs,bs)
    place_tiles(paths,tiles,p,q,pure)
    assert all(qsigns(paths[0])[u]*p[u]>0 for u in qsigns(paths[0]))
    assert all(qsigns(paths[1])[u]*q[u]>0 for u in qsigns(paths[1]))
    for c,rows in enumerate(paths):
        a,b = (p,q) if c==0 else (q,p)
        assert all(abs(a[u]-a[v]) < abs(b[u]-b[v]) for u,v in path_edges(rows))
    return paths,p,q


def oriented_paths(word,u):
    labels = [i for i,a in enumerate(word) if a == u]
    i,j = labels
    assert i == 0
    return word[1:j],word[j+1:][::-1]


def draw_frames(groups, p, q):
    profile,shared = BASE["group_profile"](groups)
    data = ((p,{},{"route":"p"}),(q,{},{"route":"q"}))
    return BASE["construct_two_sides"](profile,groups,shared,data)[0]


def draw_terminal(paths, groups):
    placed,p,q = terminal(paths)
    if path_edges(placed[0]) != path_edges(paths[0]):
        groups = groups[::-1]
    return draw_frames(groups,p,q)


def solve(words):
    groups = ((words[0],),(words[1],))
    original,_ = BASE["group_profile"](groups)
    steps = []
    while True:
        profile,shared = BASE["group_profile"](groups)
        paths = tuple(oriented_paths(w,w[0]) for (w,) in groups)
        if len(shared)==5:
            p,q = small_frames(paths)
            lines = draw_frames(groups,p,q)
            break
        candidates = [u for u in sorted(shared) if MANY["smoothable"](profile,u)]
        if not candidates:
            lines = draw_terminal(paths,groups)
            break
        groups,undo = MANY["shorten"](groups,profile,candidates[0])
        steps.append(undo)
    for profile,edges,u,pairs in reversed(steps):
        lines = MANY["RETURN"]["lift_fixed"](profile,edges,u,lines,pairs)
    return BASE["CORE"]["compact_record"](original,lines,{"smoothed":[s[2] for s in steps]})


def small_controls():
    records = {}
    parity_file = Path(__file__).resolve().parents[2]/"projective-chart"/"parity-replay.py"
    parity = runpy.run_path(str(parity_file))
    catalogue = json.loads(parity_file.with_name("octahedral-witnesses.json").read_text())
    for size in (4,5):
        accepted,negative = [],[]
        for profile,w in INC["profiles"](size):
            if size==4:
                check = parity["classify"](profile)
                if check["status"] == "nonrealizable":
                    negative.append({"profile":profile,"certificate":check})
                    continue
            if size == 4:
                data = dict(enumerate(profile))
                edges = set(BASE["CORE"]["contacts"](data))
                for order in INC["permutations"](range(6)):
                    if any(edge(order[i],order[i^1]) in edges for i in (0,2,4)):
                        continue
                    for candidate in catalogue:
                        layout = {u:(Q(a),Q(-1),Q(b)) for u,a,b in
                                  zip(order,candidate["slopes"],candidate["intercepts"],strict=True)}
                        if BASE["GEO"]["orders_valid"](data,layout):
                            break
                    else:
                        continue
                    break
                else:
                    raise AssertionError("positive octahedron missing from the exact catalogue")
                checked = BASE["CORE"]["compact_record"](data,layout,{})
            else:
                control = INC["static"](size,w,profile[size],profile[size+1])
                assert control is not None
                checked = control["literal"]
            accepted.append({"profile":profile,"words":w,"checked":checked})
        records[size] = {"positive":accepted,"negative":negative}
    assert len(records[4]["positive"])==1 and len(records[4]["negative"])==3
    assert len(records[5]["positive"])==22 and not records[5]["negative"]
    return records


def terminal_controls():
    report = {}
    for m in range(5,10):
        terminal_count = literal_pairs = 0
        for profile,seq in INC["profiles"](m):
            data = dict(enumerate(profile))
            if any(MANY["smoothable"](data,u) for u in range(m)):
                continue
            paths = tuple(oriented_paths(w,u) for w,u in zip(seq,(m,m+1),strict=True))
            chosen,p,q = terminal(paths)
            if terminal_count<6:
                groups = ((seq[0],),(seq[1],))
                if path_edges(chosen[0]) != path_edges(paths[0]):
                    groups = groups[::-1]
                lines = draw_frames(groups,p,q)
                literal_pairs += BASE["CORE"]["compact_record"](data,lines,{})["literal_pairs"]
            terminal_count += 1
        report[m] = {"terminal_profiles":terminal_count,"literal_pairs":literal_pairs}
    return report


def tiled_words(n):
    red = [tuple(range(4*i,4*i+4)) for i in range(n)]
    blue = [(b,u,j,a) for u,a,b,j in red]
    two = tuple(tuple(v for tile in red[i:j] for v in tile)
                for i,j in ((0,n//2),(n//2,n)))
    other = tuple(tuple(v for tile in blue[i::2] for v in tile) for i in (0,1))
    return words_from_labels((two,other))


def elongate(words, loops):
    seq = list(words)
    for _ in range(loops):
        u = max(max(row) for row in seq)+1
        red = BASE["edge_list"](seq[0])
        blue = BASE["edge_list"](seq[1])
        old = {w[0] for w in seq}
        a,b = next((a,b) for a,b in product(red,blue)
                   if set(a).isdisjoint(b) and not (set(a+b)&old))
        for k,pair in enumerate((a,b)):
            i = BASE["edge_list"](seq[k]).index(pair)+1
            seq[k] = seq[k][:i]+(u,)+seq[k][i:]
    return seq


def growth():
    records = {}
    for n in (2,3,5,9):
        w = tiled_words(n)
        records[f"tiles_{n}"] = solve(w)
    source = tiled_words(3)
    records["inverse_shortcuts"] = solve(elongate(source,5))
    return records


def tight_triangle_pairs():
    frames = {}
    for red_flip,blue_flip in product((False,True),repeat=2):
        red_long,blue_long = (2,3,4,5),(4,0,2,1)
        paths = (((0,1),red_long[::-1] if red_flip else red_long),
                 ((3,5),blue_long[::-1] if blue_flip else blue_long))
        p,q = small_frames(paths)
        frames[f"{int(red_flip)}{int(blue_flip)}"] = {"paths":paths,
            "p":{u:str(t) for u,t in sorted(p.items())},
            "q":{u:str(t) for u,t in sorted(q.items())}}
    return frames


if __name__ == "__main__":
    print(json.dumps({"bases":small_controls(),"terminal":terminal_controls(),
                      "growth":growth(),"tight_triangle_pairs":tight_triangle_pairs()},
                     indent=2,sort_keys=True))

"""Exact constructions for three or more closed block trails."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE / "replay.py"))
RETURN = runpy.run_path(str(HERE.parents[1] / "shared-subdivision" / "replay.py"))
CORE, PARALLEL = BASE["CORE"], BASE["PARALLEL"]
edge, edge_list = BASE["edge"], BASE["edge_list"]
profile_of = BASE["group_profile"]


def support_sets(groups):
    red, blue = ({u for word in words for u in word} for words in groups)
    return red-blue, blue-red, red & blue


def group_edges(words):
    return {edge(u,v) for word in words for u,v in edge_list(word)}


def interaction(words):
    visits = defaultdict(list)
    for i,word in enumerate(words):
        for u in word:
            visits[u].append(i)
    assert all(len(pair) == 2 for pair in visits.values())
    return {edge(a,b) for a,b in visits.values() if a != b}


def cover_by_pairs(words):
    links = interaction(words)
    for e,f in combinations(sorted(links),2):
        if set(e).isdisjoint(f):
            sides = [set(e),set(f)]
            break
    else:
        return None
    left = set(range(len(words)))-set.union(*sides)
    while left:
        u, side = next((u,i) for u in sorted(left) for i,group in enumerate(sides)
                       if any(edge(u,w) in links for w in group))
        sides[side].add(u)
        left.remove(u)
    return tuple(tuple(words[i] for i in sorted(side)) for side in sides)


def linear_interpolate(old, new, value):
    if value <= old[0]:
        return new[0]+value-old[0]
    if value >= old[-1]:
        return new[-1]+value-old[-1]
    i = next(i for i,q in enumerate(old[1:],1) if value <= q)
    fraction = (value-old[i-1])/(old[i]-old[i-1])
    return new[i-1]+fraction*(new[i]-new[i-1])


def weighted_bands(red_edges, blue_edges, rank, slots, p):
    """Compress each blue run as much as its red chords allow."""
    order = sorted(rank,key=rank.get)
    old = [rank[u] for u in order]
    gaps, corrections = [Q(0)], [0]
    diameter = max(p.values())-min(p.values())
    minimum = Q(1)
    seen = 0
    for u,v in zip(order,order[1:]):
        if edge(u,v) not in blue_edges:
            gap = diameter+1
        else:
            gap = abs(p[u]-p[v])
            if gap == 0:
                return None
            seen += 1
            minimum = min(minimum,gap)
        gaps.append(gaps[-1]+gap)
        corrections.append(seen)
    assert seen == len(blue_edges)
    index = {u:i for i,u in enumerate(order)}
    for u,v in red_edges:
        i,j = sorted((index[u],index[v]))
        slack = gaps[j]-gaps[i]-abs(p[u]-p[v])
        if slack <= 0:
            return None
        minimum = min(minimum,slack/len(order))
    new = [gaps[i]-corrections[i]*minimum/2 for i in range(len(order))]
    q = dict(zip(order,new,strict=True))
    return q,{e:linear_interpolate(old,new,t) for e,t in slots.items()}


def circular_fold(word, blue_edges):
    indices = {u:i for i,u in enumerate(word)}
    n = len(indices)
    assert n == len(word)
    forbidden = {(indices[u]+indices[v])%n for u,v in blue_edges}
    a = next(i for i in range(n) if i not in forbidden)
    positions = {u:(2*i-a)%(2*n) for u,i in indices.items()}
    return {u:Q(min(s,2*n-s),2) for u,s in positions.items()}


def shared_edges(words, shared):
    return {e for e in group_edges(words) if set(e) <= shared}


def ordered_paths(paths, profile, pair, parity):
    def name(path, at_start):
        u,v = path[:2] if at_start else path[::-1][:2]
        return int(v in profile[u][1]) ^ parity[u]

    mixed = tuple(path if name(path,True) == 0 else path[::-1] for path in pair)
    low, high = [],[]
    for path in paths:
        if path in pair:
            continue
        choice = name(path,True)
        assert choice == name(path,False)
        (low if choice == 0 else high).append(path)
    return low,mixed,high


def exceptional_paths(profile, paths, chosen):
    private = {p[0] for p in paths}
    roles = PARALLEL["named_roles"](paths,profile,private)
    long = paths.index(chosen)
    a,b = chosen[0],chosen[-1]
    bundle = [i for i,path in enumerate(paths) if edge(path[0],path[-1]) == edge(a,b)]
    if len(bundle) == 4:
        parity = {a:roles[a][long],b:1^roles[b][long]}
    else:
        other = [path for i,path in enumerate(paths) if i not in bundle]
        other_roles = PARALLEL["named_roles"](other,profile,private)
        parity, bad = PARALLEL["parallel_naming"](other,other_roles)
        assert bad is None and parity is not None
    mate, = (paths[i] for i in bundle if roles[a][i] != roles[a][long]
             and roles[b][i] != roles[b][long])
    return ordered_paths(paths,profile,(chosen,mate),parity)


def overlapping_values(low, middle, high):
    a,b = middle
    if len(a) < len(b):
        a,b = b,a
    assert len(a) >= 2
    if len(b) == 1:
        starts = [Q(i,2) for i in range(1,2*len(a)-2,2)]
    else:
        starts = [Q(2*i+1,2) for i in range(1-len(b),len(a)-1)]
    for start in starts:
        merged = (list(zip(a,map(Q,range(len(a))),strict=True))+
                  [(tag,start+i) for i,tag in enumerate(b)])
        left = min(t for _,t in merged)
        right = max(t for _,t in merged)
        items = ([(tag,left-len(low)+i) for i,tag in enumerate(low)]+merged+
                 [(tag,right+i) for i,tag in enumerate(high,1)])
        yield ({u:t for (kind,u),t in items if kind == "shared"},
               {u:t for (kind,u),t in items if kind == "edge"})


def red_band_options(profile, word, shared):
    private = set(word)-shared
    paths, cancelled = BASE["expand_cycles"](word,private)
    assert cancelled == 0
    if len(private) == 1:
        assert len(paths) == 2
        middle = tuple([tag for _,tag in BASE["tokens"](
            BASE["orient_chain"](profile,p,0),private)] for p in paths)
        return ([],middle,[])
    chosen = next((path for path in paths if len(path) >= 4),None)
    if chosen is None:
        return None
    low,mixed,high = exceptional_paths(profile,paths,chosen)
    low_slots = [tag for p in low for _,tag in BASE["tokens"](p,private)]
    high_slots = [tag for p in high for _,tag in BASE["tokens"](p,private)]
    middle = tuple([tag for _,tag in BASE["tokens"](p,private)] for p in mixed)
    return low_slots,middle,high_slots


def runs_of(groups):
    _,_,shared = support_sets(groups)
    return len(shared)-len(shared_edges(groups[1],shared))


def smoothable(profile, u):
    return not {edge(*row) for row in profile[u]} & set(CORE["contacts"](profile))


def shorten(groups, profile, u):
    rows, marks, pairs = RETURN["smooth"](profile,set(CORE["contacts"](profile)),u)
    after = tuple(tuple(tuple(v for v in w if u != v) for w in group) for group in groups)
    actual, _ = profile_of(after)
    normalize = lambda data: {v:{frozenset(row) for row in sets} for v,sets in data.items()}
    assert normalize(actual) == normalize(rows)
    assert set(CORE["contacts"](actual)) == marks
    assert runs_of(after) == runs_of(groups)
    return after,(profile,set(CORE["contacts"](profile)),u,pairs)


def star_short_step(groups, profile):
    red_private, blue_private, shared = support_sets(groups)
    if len(red_private) >= 3:
        for u in sorted(red_private):
            if smoothable(profile,u):
                return (u,)
    paths, cancelled = BASE["expand_cycles"](groups[0][0],red_private)
    assert cancelled == 0 and all(len(path) <= 3 for path in paths)
    bundles = defaultdict(list)
    for path in paths:
        bundles[edge(path[0],path[-1])].append(path)
    blue_edges = shared_edges(groups[1],shared)
    double_taps = {path[1] for bundle in bundles.values()
                   if all(len(path)==3 for path in bundle) for path in bundle}
    for u in sorted(double_taps):
        if any(u in pair for pair in blue_edges) and smoothable(profile,u):
            return (u,)
    for word in groups[1]:
        repeated = word+word[:3]
        for w,a,b,v in zip(repeated,repeated[1:],repeated[2:],repeated[3:]):
            if w != v or w not in blue_private or a not in double_taps or b not in shared:
                continue
            if smoothable(profile,w):
                reduced,_ = shorten(groups,profile,w)
                lower,_ = profile_of(reduced)
                if smoothable(lower,a):
                    return w,a
    raise AssertionError("short ring reduction should supply a move")


def saturated_end(groups, middle, profile):
    a,b = tuple([u for kind,u in band if kind == "shared"] for band in middle)
    labels = set(a+b)
    edges = shared_edges(groups[1],labels)
    degree = Counter(u for e in edges for u in e)
    assert len(edges) == len(labels)-1
    options = [u for path in (a,b) if len(path) >= 2 for u in path if degree[u] == 1]
    u = next(v for v in options if smoothable(profile,v))
    return u


def bridge_pair(groups, profile, blue_data):
    red_private, blue_private, shared = support_sets(groups)
    u,v = sorted(red_private)
    q,slots,_ = blue_data
    direct = any(v in row for row in profile[u])
    if direct:
        a, = (w for row in profile[u] if v in row for w in row if w != v)
        b, = (w for row in profile[v] if u in row for w in row if w != u)
        c, = shared-{a,b}
        assert a != b and not shared_edges(groups[1],shared)
        p = {a:Q(0),b:Q(0),c:Q(1)}
    else:
        blue_edges = shared_edges(groups[1],shared)
        assert len(blue_edges) <= 1
        row = lambda x,y: next(i for i,r in enumerate(profile[x]) if y in r)
        b,c = next((x,y) for x,y in combinations(sorted(shared),2)
                   if edge(x,y) not in blue_edges and row(u,x)!=row(u,y) and row(v,x)!=row(v,y))
        a, = (x for x in shared-{b} if row(u,x) == row(u,b))
        d, = shared-{a,b,c}
        assert row(u,a) == row(u,b) and row(v,a) == row(v,c)
        p = {a:Q(-1),b:Q(0),c:Q(0),d:Q(1)}
        a,b = b,c
    q = {x:t/100 for x,t in q.items()}
    slots = {x:t/100 for x,t in slots.items()}
    coeff = {x:(q[x]-p[x],Q(-2),q[x]+p[x]) for x in shared}
    sign = 1 if q[a] < q[b] else -1
    coeff[u] = (Q(1),Q(-sign,100),Q(1)-Q(sign,50))
    coeff[v] = (Q(1),Q(sign,100),Q(1)+Q(sign,50))
    gap = BASE["color_rows_valid"](profile,blue_private,q,slots)
    assert gap is not None
    blue_lines = BASE["private_layout"](profile,blue_private,slots,gap)
    return BASE["finish_two_sides"](profile,groups,coeff,[(1,blue_lines)])[0]


def solve_separating(groups):
    changes = []
    routes = []
    while True:
        profile, shared = profile_of(groups)
        red, blue, _ = support_sets(groups)
        if len(groups[1]) == 1:
            blue_data = BASE["color_order"](profile,groups[1][0],shared)
        else:
            blue_data = BASE["joined_order"](profile,groups[1],shared)
        assert blue_data is not None
        q,slots,blue_meta = blue_data
        overlap = False
        if not red:
            p = circular_fold(groups[0][0],shared_edges(groups[1],shared))
            data = (p,{},{"route":"fold"})
        else:
            data = BASE["color_order"](profile,groups[0][0],shared)
            if data is None:
                bands = red_band_options(profile,groups[0][0],shared)
                if bands is None:
                    if len(red) == 2:
                        lines = bridge_pair(groups,profile,blue_data)
                        routes.append("two_private_bridge")
                        break
                    moves = star_short_step(groups,profile)
                    routes.append("short_ring_step")
                else:
                    red_edges = shared_edges(groups[0],shared)
                    blue_edges = shared_edges(groups[1],shared)
                    for p,p_slots in overlapping_values(*bands):
                        assert BASE["color_rows_valid"](profile,red,p,p_slots)
                        blue_adjusted = weighted_bands(red_edges,blue_edges,q,slots,p)
                        if blue_adjusted is not None:
                            data = p,p_slots,{"route":"weighted_bands"}
                            blue_data = (*blue_adjusted,blue_meta)
                            overlap = True
                            break
                    if data is None:
                        assert len(red) > 1
                        moves = (saturated_end(groups,bands[1],profile),)
                        routes.append("shorten_alternating_run")
                if data is None:
                    for u in moves:
                        groups,undo = shorten(groups,profile,u)
                        changes.append(undo)
                        profile,shared = profile_of(groups)
                    continue
        lines,info = BASE["construct_two_sides"](profile,groups,shared,(data,blue_data))
        routes.append("weighted_bands" if overlap else data[2]["route"])
        break
    for old,marks,u,pairs in reversed(changes):
        lines = RETURN["lift_fixed"](old,marks,u,lines,pairs)
    return lines,routes,[item[2] for item in changes]


def independent_triangle(words):
    times = {}
    for i,word in enumerate(words):
        counts = Counter(word)
        private = {u for u,c in counts.items() if c == 2}
        paths,cancelled = BASE["expand_cycles"](word,private)
        assert cancelled == 0 and all(path[0] != path[-1] for path in paths)
        labels,repair = PARALLEL["compatible_values"](paths,profile_of(((word,),tuple(w for w in words if w is not word)))[0])
        assert repair is not None
        times.update({e:3*i+t for e,t in labels.items()})
    profile,_ = profile_of(((words[0],),tuple(words[1:])))
    assert CORE["separates"](profile,times)
    lines,info = CORE["close_layout"](profile,times,Q(1,128))
    assert lines is not None and info["pinned_ranks"][0] <= 2*len(profile)-3
    return lines


def cut_check(profile):
    names = {u:i for i,u in enumerate(sorted(profile))}
    edges = {edge(names[u],names[v]) for u,v in CORE["contacts"](profile)}
    PARALLEL["check_cuts"](len(profile),edges)


def certify(words, layout, meta, *, high_cut=True):
    profile,_ = profile_of(((words[0],),tuple(words[1:])))
    if high_cut:
        cut_check(profile)
    original = CORE["compact_record"](profile,layout,meta)
    return original | {"words":words,"high_cut_checked":high_cut}


def fixture(text):
    return tuple(tuple(line.split()) for line in text)


def positive_controls():
    star = {
        "fold": ("A B C D E","A C f B E g D h i","f h g i"),
        "one_private": ("u A B u C D","A e B f C g D h","e g f h"),
        "three_taps": ("u v B u C v A","A e B f C g h","e g f h"),
        "four_taps": ("u A v C u D v B","A B e C f D g h","e g f h"),
        "alternating": ("u A0 A1 v C u B0 B1 v D","A0 B0 A1 B1 e C f D g h","e g f h"),
        "short_triangle": ("u A v C z E u B v D z F",
                           "w A F w e x B D x f y C E y g","e f g"),
    }
    result = {}
    for name,words in star.items():
        words = fixture(words)
        groups = ((words[0],),tuple(words[1:]))
        lines,routes,removed = solve_separating(groups)
        result[name] = certify(words,lines,{"routes":routes,"smoothed":removed,
                                         "initial_blue_runs":runs_of(groups)})
    return result


def matching_and_triangle_controls():
    words = fixture(("r a b c d","r e f g h","s a e b f","s c g d h"))
    groups = cover_by_pairs(words)
    assert groups is not None
    profile,shared = profile_of(groups)
    data = tuple(BASE["joined_order"](profile,side,shared) for side in groups)
    lines,_ = BASE["construct_two_sides"](profile,groups,shared,data)
    matching = certify(words,lines,{"side_sizes":list(map(len,groups)),
                                    "color_modes":[x[2] for x in data]})
    a,b = words[0][:2]
    near = {u:tuple(tuple(v for v in row if edge(u,v) != edge(a,b))
                    for row in blocks) for u,blocks in profile.items()}
    neighbors = {u:{v for row in blocks for v in row} for u,blocks in near.items()}
    assert {u for u,ns in neighbors.items() if len(ns)==3} == {a,b}
    supports = set(near)
    cuts = [(sum(len(neighbors[u]-set(part)) for u in part),part)
            for k in range(2,len(supports)-1) for part in combinations(sorted(supports),k)]
    assert min(cut for cut,_ in cuts) == 5
    assert all((a in part)!=(b in part) for cut,part in cuts if cut==5)
    near_control = CORE["compact_record"](near,lines,{"removed_contact":[a,b],
                                          "minimum_essential_cut":5,"closed_trails":3})
    words = fixture(("r A s B r C s D","t A u B t E u F","v C w D v E w F"))
    assert cover_by_pairs(words) is None
    triangle = certify(words,independent_triangle(words),{"stress_rows":3})
    return {"matching":matching,"nearquartic":near_control,"stress_triangle":triangle}


def low_cut_control():
    words = fixture(("u v B u C v A","A B C d e f g h","d f h e g"))
    profile,_ = profile_of(((words[0],),tuple(words[1:])))
    old = set(words[0])
    marks = set(CORE["contacts"](profile))
    assert len(old) == 5
    cut = sorted(e for e in marks if len(set(e) & old) == 1)
    assert cut == [("A","h"),("C","d")]
    restricted = {u:{frozenset(set(row) & old) for row in profile[u]} for u in old}
    assert restricted == {"u":{frozenset("vA"),frozenset("BC")},
                          "v":{frozenset("uB"),frozenset("AC")},
                          "A":{frozenset("uv"),frozenset("B")},
                          "B":{frozenset("uv"),frozenset("AC")},
                          "C":{frozenset("uv"),frozenset("B")}}
    return {"words":words,"cut":cut,"obstruction":"five_support_side_argument"}


if __name__ == "__main__":
    print(json.dumps(positive_controls() | matching_and_triangle_controls() |
                     {"low_cut_negative":low_cut_control()},indent=2,sort_keys=True))

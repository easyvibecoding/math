"""Exact two-color line layouts with expanded private chains."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, count
import json
from pathlib import Path
from random import Random
import runpy


HERE = Path(__file__).resolve().parent
CORE = runpy.run_path(str(HERE.parent / "replay.py"))
PARALLEL = runpy.run_path(str(HERE.parent / "high-connectivity-stress" / "replay.py"))
GEO = CORE["GEOMETRY"]
edge = CORE["contact"]


def edge_list(word):
    return list(zip(word, word[1:] + word[:1], strict=True))


def input_profile(P, Qword):
    return group_profile(((P,), (Qword,)))


def group_profile(groups):
    red, blue = ({u for word in group for u in word} for group in groups)
    rows = defaultdict(list)
    edges = set()
    for word in (word for group in groups for word in group):
        contacts = {edge(u, v) for u, v in edge_list(word)}
        if len(contacts) != len(word) or any(u == v for u, v in contacts) or edges & contacts:
            return None
        edges |= contacts
        for j, u in enumerate(word):
            rows[u].append((word[j-1], word[(j+1) % len(word)]))
    assert all(len(row) == 2 for row in rows.values())
    return {u: tuple(rows[u]) for u in sorted(rows)}, red & blue


def expand_cycles(word, private):
    starts = [i for i, label in enumerate(word) if label in private]
    doubled = word + word
    paths = [doubled[i:j+1] for i, j in
             zip(starts, starts[1:] + [starts[0]+len(word)], strict=True)]
    removed = 0
    while len(paths) > 2:
        target = next((i for i, path in enumerate(paths) if path[0] == path[-1]), None)
        if target is None:
            break
        pivot = (target-1) % len(paths)
        arranged = paths[pivot:] + paths[:pivot]
        lead, loop, follow = arranged[:3]
        paths = [lead+loop[1:]+follow[1:]] + arranged[3:]
        removed += 1
    return paths, removed


def tokens(chain, private):
    values = [(2*i, ("shared", u)) for i, u in enumerate(chain) if u not in private]
    values += [(2*i+1, ("edge", edge(u, v))) for i, (u, v) in
               enumerate(zip(chain, chain[1:])) if u in private and v in private]
    return sorted(values)


def begin_role(profile, chain):
    return int(chain[1] in profile[chain[0]][1])


def orient_chain(profile, path, starts_low):
    return path if begin_role(profile, path) == starts_low else path[::-1]


def nested_order(paths, transition, mate, low, high, private):
    through = paths[transition]
    position = next(j for j in range(1,len(through)-1) if through[j] in private)
    outer = tokens(through, private)
    inner = tokens(paths[mate], private)
    first = [tag for i, tag in outer if i < 2*position]
    last = [tag for i, tag in outer if i > 2*position]
    assert first and last and inner
    return ([tag for k in low for _,tag in tokens(paths[k],private)] +
            first + [tag for _,tag in inner] + last +
            [tag for k in high for _,tag in tokens(paths[k],private)])


def exceptional_order(profile, paths, private, retained, roles, changed):
    index = next(i for i, path in enumerate(paths)
                 if any(u in private for u in path[1:-1]))
    paths = list(paths)
    a,b = paths[index][0], paths[index][-1]
    bundle = [i for i, path in enumerate(paths) if set((path[0],path[-1])) == {a,b}]
    if len(retained) == 1:
        mate, = set(range(2))-{index}
        paths[index] = orient_chain(profile, paths[index], 0)
        paths[mate] = orient_chain(profile, paths[mate], 0)
        tag = "one_retained_support"
        low, high = [], []
    else:
        if len(bundle) == 4:
            parity = {a:roles[a][index], b:1 ^ roles[b][index]}
            tag = "four_parallel"
        else:
            assert len(bundle) == 2
            kept = [path for i,path in enumerate(paths) if i not in bundle]
            kept_roles = PARALLEL["named_roles"](kept, profile, retained)
            parity, failure = PARALLEL["parallel_naming"](kept, kept_roles)
            assert parity is not None and failure is None
            tag = "inconsistent_doubled_cycle"
        classes = defaultdict(list)
        for i,path in enumerate(paths):
            u,v = path[0], path[-1]
            if u == a or v == a:
                u,v = (a, v if u == a else u)
            labels = roles[u][i] ^ parity[u], roles[v][i] ^ parity[v]
            classes[labels].append(i)
        forward = roles[a][index] ^ parity[a]
        assert (roles[b][index] ^ parity[b]) == 1-forward
        mate, = classes[(1-forward,forward)]
        if forward:
            paths[index] = paths[index][::-1]
        low, high = classes[0,0], classes[1,1]
    return nested_order(paths,index,mate,low,high,private), {"route":tag,"cancelled":changed}


def assign_tokens(ordered, words, shared, private):
    ranks, contacts = {}, {}
    last = 0
    for k,(tag,name) in enumerate(ordered,1):
        if tag == "shared":
            last += 1
            ranks[name] = Q(last)
        else:
            contacts[name] = last+Q(k,len(ordered)+1)
    assert set(ranks) == shared and len(ordered) == len(ranks)+len(contacts)
    assert set(contacts) == {edge(u,v) for w in words for u,v in edge_list(w)
                             if u in private and v in private}
    assert all(abs(ranks[u]-ranks[v])==1 for w in words for u,v in edge_list(w)
               if u in shared and v in shared)
    return ranks, contacts


def color_order(profile, word, shared):
    private = set(word)-shared
    assert private
    paths, changed = expand_cycles(word,private)
    retained = {path[0] for path in paths}
    loopless = all(path[0]!=path[-1] for path in paths)
    roles = PARALLEL["named_roles"](paths,profile,retained) if loopless else None
    parity, _ = PARALLEL["parallel_naming"](paths,roles) if loopless else (None,None)
    if parity is not None:
        values, repair = PARALLEL["compatible_values"](paths,profile)
        assert repair is None
        bands = sorted(paths, key=lambda p: (values[edge(p[0],p[1])],p))
        ordered = [tag for band in bands for _,tag in tokens(band,private)]
        meta = {"route":"compatible_bands","cancelled":changed}
    elif not changed:
        return None
    else:
        ordered, meta = exceptional_order(profile, paths, private, retained, roles, changed)
    ranks, contacts = assign_tokens(ordered, (word,), shared, private)
    return ranks, contacts, meta


def joined_order(profile, words, shared):
    private = {u for word in words for u in word}-shared
    links, lower, upper = [], [], []
    loop_ends = set()
    cancellations = loops = 0
    for word in words:
        counts = Counter(word)
        assert any(counts[u] == 1 and u in private for u in counts)
        paths, changed = expand_cycles(word,private)
        cancellations += changed
        if len(paths) == 1:
            path, = paths
            u = path[0]
            assert u == path[-1] and counts[u] == 1
            (upper if u in loop_ends else lower).append(path)
            loop_ends.add(u)
            loops += 1
        else:
            assert all(path[0] != path[-1] for path in paths)
            links.extend(paths)
    if links:
        retained = {v for path in links for v in (path[0],path[-1])}
        roles = PARALLEL["named_roles"](links,profile,retained)
        parity, bad = PARALLEL["parallel_naming"](links,roles)
        assert parity is not None and bad is None
        values, repair = PARALLEL["compatible_values"](links,profile)
        assert repair is None
        links.sort(key=lambda p: (values[edge(p[0],p[1])],p))
    ordered = [tag for band in lower+links+upper for _,tag in tokens(band,private)]
    ranks, contacts = assign_tokens(ordered,words,shared,private)
    assert color_rows_valid(profile,private,ranks,contacts) is not None
    return ranks, contacts, {"route":"joined_cycles","cancelled":cancellations,"one_visit_loops":loops}


def color_rows_valid(profile, private, rank, slots):
    gaps = []
    for v in sorted(private):
        a,b = [[(rank[w] if w in rank else slots[edge(v,w)]) for w in row]
               for row in profile[v]]
        gap = max(min(a)-max(b),min(b)-max(a))
        if gap <= 0:
            return None
        gaps.append(gap)
    return min(gaps, default=Q(1))


def shared_coefficients(words, p, q):
    return group_coefficients(((words[0],),(words[1],)),p,q)


def group_coefficients(groups, p, q):
    d = {u:p[u]+q[u] for u in p}
    m = {u:q[u]-p[u] for u in p}
    constraints = ([],[])
    tested = []
    for words, sign in zip(groups,(1,-1),strict=True):
        for u,v in (pair for word in words for pair in edge_list(word)):
            if u not in p or v not in p:
                continue
            dx, mx = d[v]-d[u],m[v]-m[u]
            assert sign*dx*mx >= 0
            if dx == 0:
                constraints[0].append((u,v) if sign*mx>0 else (v,u))
            if mx == 0:
                constraints[1].append((u,v) if sign*dx>0 else (v,u))
            tested.append((u,v,sign))
    orders = [CORE["topological"](p,arcs) for arcs in constraints]
    if any(order is None for order in orders):
        return None
    return (d,m),orders,tested,sum(map(len,constraints))


def draw(profile, words, shared, choices):
    return draw_groups(profile,((words[0],),(words[1],)),shared,choices)


def draw_groups(profile, groups, shared, choices):
    lines, meta = construct_two_sides(profile,groups,shared,choices)
    return CORE["compact_record"](profile,lines,meta)


def separate(profile, groups, lines):
    edges_by_side = ({edge(u,v) for w in words for u,v in edge_list(w)} for words in groups)
    red, blue = edges_by_side
    x = CORE["coordinates"](lines,sorted(red | blue))
    return x is not None and all(x[e]<0 for e in red) and all(
        x[e]>0 for e in blue) and GEO["orders_valid"](profile,lines)


def finish_two_sides(profile, groups, shared_lines, compress):
    for exponent in count(8):
        eps = Q(1,2**exponent)
        lines = shared_lines | {u:(Q(-1),eps*a,Q(side)+eps*b)
                                for side, local in compress for u,(a,_,b) in local.items()}
        if separate(profile,groups,lines):
            break
    target = {u:(Q(i),Q(-1),Q(i*i)) for i,u in enumerate(sorted(profile),1)}
    for attempt in count(0):
        t = Q(0) if attempt == 0 else Q(1,2**attempt)
        final = {u:tuple(a+(b-a)*t for a,b in zip(lines[u],target[u],strict=True))
                 for u in lines}
        if GEO["generic"](final) and separate(profile,groups,final):
            return final, exponent, attempt


def private_layout(profile, private, slots, gap):
    if not private:
        return {}
    sub = {u:tuple(kept for row in profile[u] if
                   (kept := tuple(v for v in row if v in private)))
           for u in sorted(private)}
    lines, info = CORE["close_layout"](sub,slots,gap/8)
    assert lines is not None, info
    return lines


def construct_two_sides(profile, groups, shared, choices):
    p,p_slots,_ = choices[0]
    q,q_slots,_ = choices[1]
    records = group_coefficients(groups,p,q)
    assert records is not None
    (d,m),orders,tested,tie_count = records
    red, blue = ({u for w in words for u in w}-shared for words in groups)
    assert color_rows_valid(profile,red,p,p_slots)
    assert color_rows_valid(profile,blue,q,q_slots)
    for k in count(12):
        shifted = [{u: value[u]+Q(i,2**k) for i,u in enumerate(order)}
                   for order,value in zip(orders,(d,m),strict=True)]
        d1,m1 = shifted
        if not all(sign*(d1[v]-d1[u])*(m1[v]-m1[u])>0 for u,v,sign in tested):
            continue
        p1 = {u:(d1[u]-m1[u])/2 for u in p}
        q1 = {u:(d1[u]+m1[u])/2 for u in p}
        r_gap = color_rows_valid(profile,red,p1,p_slots)
        b_gap = color_rows_valid(profile,blue,q1,q_slots)
        if r_gap and b_gap:
            break
    shared_lines = {u:(m1[u],Q(-2),d1[u]) for u in p}
    compress = [(-1,private_layout(profile,red,p_slots,r_gap)),
                (1,private_layout(profile,blue,q_slots,b_gap))]
    final, exponent, attempt = finish_two_sides(profile,groups,shared_lines,compress)
    return final, {"tie_constraints_checked":tie_count,"compression_halvings":exponent,
                   "generic_halvings":attempt,"color_modes":[choices[0][2],choices[1][2]]}


def fill(pattern, shared, rng):
    sizes = [2 if u==v else 0 for u,v in edge_list(pattern)]
    for _ in range(len(shared)-sum(sizes)):
        sizes[rng.randrange(len(sizes))] += 1
    labels = list(shared)
    rng.shuffle(labels)
    word = tuple(x for u,k in zip(pattern,sizes,strict=True)
                 for x in (u,*[labels.pop() for _ in range(k)]))
    assert not labels
    return word


def sparse(private, profile):
    return all(sum(u in group and v in group for u,v in CORE["contacts"](profile))
               <= 2*len(group)-3 for k in range(2,len(private)+1)
               for group in combinations(sorted(private),k))


def matched_controls():
    rng = Random(7206954)
    result = {}
    for prefix, expected in (
            ("uvuwvw", "compatible_bands"),
            ("uvvu", "one_retained_support"),
            ("uvttuv", "four_parallel"),
            ("uvttwuvw", "inconsistent_doubled_cycle"),
            ("uvttwwxuvx", "inconsistent_doubled_cycle")):
        private = set(prefix)
        for i in range(2000):
            shared_labels = tuple(f"s{j:02}" for j in range(12))
            P = fill(tuple(prefix), shared_labels, rng)
            Qword = fill(tuple("hihjij"), shared_labels, rng)
            checked = input_profile(P,Qword)
            if checked is None:
                continue
            profile, shared = checked
            if not sparse(private,profile) or not sparse(set(Qword)-shared,profile):
                continue
            choices = tuple(color_order(profile,w,shared) for w in (P,Qword))
            if any(c is None for c in choices) or choices[0][2]["route"] != expected:
                continue
            report = draw(profile,(P,Qword),shared,choices)
            result[prefix] = report | {"red_trail":P,"blue_trail":Qword}
            break
        else:
            raise AssertionError(f"could not build {prefix}")
    return result


def overlap_example():
    P,Qword = tuple("UABUCDEFGH"),tuple("XYACEGXBDFYH")
    profile,shared = input_profile(P,Qword)
    p = {k:Q(i) for i,k in enumerate("AHBGFEDC",1)}
    q = {k:Q(i) for k,i in zip("ACEGBDFH",(1,2,3,4,7,8,9,12),strict=True)}
    assert color_order(profile,P,shared) is None
    for i in range(2,len(profile)-1):
        assert all(sum((a in S)!=(b in S) for a,b in CORE["contacts"](profile))>=6
                   for S in combinations(sorted(profile),i))
    data = ((p,{},{"route":"overlapping_ranks"}),(q,{("X","Y"):Q(25,3)},{"route":"gaps"}))
    return draw(profile,(P,Qword),shared,data)


def grid_family():
    out = {}
    for n in (5,8,12):
        cycle = list(range(n))
        edges = {edge(u,(u+i)%n) for u in cycle for i in (1,2)}
        graph = {u:{b if a==u else a for a,b in edges if u in (a,b)} for u in cycle}
        stack, rev = [0], []
        while stack:
            u = stack[-1]
            if graph[u]:
                v = min(graph[u])
                graph[u].remove(v)
                graph[v].remove(u)
                stack.append(v)
            else:
                rev.append(stack.pop())
        order = rev[::-1][:-1]
        assert len(order) == 2*n
        labels = [f"s{i:02}" for i in range(2*n)]
        P = tuple(v for u,s in zip(order,labels,strict=True) for v in (f"r{u:02}",s))
        Qword = tuple(v for u,s in zip(order,labels[::-1],strict=True) for v in (f"b{u:02}",s))
        profile,shared = input_profile(P,Qword)
        data = tuple(color_order(profile,w,shared) for w in (P,Qword))
        assert all(c[2]["route"] == "compatible_bands" for c in data)
        out[n] = draw(profile,(P,Qword),shared,data)
    return out


def limits():
    P,Qword = tuple("UABUCD"),tuple("ACBD")
    profile,shared = input_profile(P,Qword)
    ranks = dict(zip("ADBC",map(Q,range(4)),strict=True))
    assert shared_coefficients((P,Qword),ranks,ranks) is None
    assert color_order(profile,P,shared) is None
    return {"red_order":P,"blue_order":Qword,"fixed_ranks":"ADBC",
            "shared_tie_graph_has_cycle":True}


if __name__ == "__main__":
    print(json.dumps({"constructive_modes":matched_controls(),
                      "bipartite_families":grid_family(),
                      "overlap_control":overlap_example(),
                      "rank_test_failure":limits()}, indent=2, sort_keys=True))

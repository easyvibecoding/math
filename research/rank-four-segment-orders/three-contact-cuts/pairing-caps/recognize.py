"""Recognize non-strict rank-four, point-degree-two segment representations."""

import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def pair(a, b):
    return (a,b) if a<b else (b,a)


def ordered_blocks(blocks):
    return tuple(sorted(tuple(sorted(group)) for group in blocks if group))


def edges_of(profile):
    return tuple((v,w) for v,row in enumerate(profile) for group in row for w in group if v<w)


def graph_components(n, edges, omitted=()):
    adjacent = [[] for _ in range(n)]
    for a,b in edges:
        if (a,b) not in omitted:
            adjacent[a].append(b)
            adjacent[b].append(a)
    seen = set()
    result = []
    for v in range(n):
        if v in seen:
            continue
        visited = {v}
        pending = [v]
        while pending:
            u = pending.pop()
            for w in adjacent[u]:
                if w not in visited:
                    visited.add(w)
                    pending.append(w)
        seen.update(visited)
        result.append(tuple(sorted(visited)))
    return result


def read_hypergraph(data):
    if not isinstance(data,dict):
        raise ValueError("provide a JSON object with vertex_count and edges")
    n, rows = data.get("vertex_count"), data.get("edges")
    if type(n) is not int or n<0 or not isinstance(rows,list):
        raise ValueError("vertex_count is a nonnegative integer and edges is an array")
    edges = []
    seen = set()
    memberships = defaultdict(list)
    for points in rows:
        if not isinstance(points,list) or len(points)>4:
            raise ValueError("each hyperedge is an array of at most four points")
        if any(type(p) is not int or not 0<=p<n for p in points) or len(set(points))!=len(points):
            raise ValueError("points in a hyperedge must be distinct valid integer labels")
        key = tuple(sorted(points))
        if key in seen:
            raise ValueError("hyperedges must be distinct")
        seen.add(key)
        if key:
            v = len(edges)
            edges.append(key)
            for p in key:
                memberships[p].append(v)
                if len(memberships[p])>2:
                    raise ValueError("each point may be in at most two hyperedges")
    return edges, memberships


def reduce_hypergraph(data):
    edges, memberships = read_hypergraph(data)
    shared = defaultdict(int)
    for use in memberships.values():
        if len(use)==2:
            shared[tuple(use)] += 1
    overlap = tuple(e for e,k in shared.items() if k>=2)
    parts = graph_components(len(edges),overlap)
    owner = {v:i for i,part in enumerate(parts) for v in part}
    overlap_count = [0]*len(parts)
    for u,v in overlap:
        overlap_count[owner[u]] += 1
    if any(k>=len(part) for k,part in zip(overlap_count,parts,strict=True)):
        return None,"overlap_cycle"
    outside = [[] for _ in edges]
    seen_contacts = set()
    for (u,v),k in shared.items():
        a,b = owner[u],owner[v]
        if a==b:
            if k==1:
                return None,"additional_contact_in_overlap_path"
            continue
        between = pair(a,b)
        if between in seen_contacts:
            return None,"multiple_contacts_between_overlap_paths"
        seen_contacts.add(between)
        outside[u].append(b)
        outside[v].append(a)
    profile = tuple(ordered_blocks(outside[u] for u in part) for part in parts)
    assert all(len(row)<=2 and sum(map(len,row))<=4 for row in profile)
    assert all(len(row)!=2 or all(len(block)<=2 for block in row) for row in profile)
    return profile,None


def read_carrier(profile):
    if not isinstance(profile,list):
        raise ValueError("the carrier is an array of support block arrays")
    for u,row in enumerate(profile):
        if not isinstance(row,list) or len(row)>2 or any(not isinstance(b,list) for b in row):
            raise ValueError("a support has at most two blocks")
        contacts = [v for block in row for v in block]
        if (len(contacts)>4 or any(type(v) is not int or not 0<=v<len(profile) or v==u
                                  for v in contacts) or len(set(contacts))!=len(contacts)):
            raise ValueError("every support accepts at most four distinct other neighbors")
        if len(row)==2 and any(not 1<=len(b)<=2 for b in row):
            raise ValueError("a prescribed split has two nonempty blocks of size at most two")
    result = tuple(ordered_blocks(row) for row in profile)
    for u,row in enumerate(result):
        if any(not any(u in group for group in result[v]) for block in row for v in block):
            raise ValueError("a contact must be listed at both endpoint supports")
    return result


def restrict(profile, labels):
    rename = {old:i for i,old in enumerate(labels)}
    return tuple(ordered_blocks(tuple(rename[w] for w in b if w in rename)
                                for b in profile[v]) for v in labels)


def essential_cut(n, edges):
    """Return a shore of a minimum essential cut if its size is at most four."""
    for k in range(1,min(4,len(edges))+1):
        for deletion in combinations(edges,k):
            parts = graph_components(n,edges,set(deletion))
            if len(parts)==1:
                continue
            for count in range(len(parts)):
                for selected in combinations(parts[1:],count):
                    labels = tuple(sorted(v for part in (parts[0],*selected) for v in part))
                    if 2<=len(labels)<=n-2:
                        # At the first successful k every such cut has size k.
                        return k,labels
    return None


def cyclic_order(neighbors):
    if not all(len(row)==2 for row in neighbors):
        return None
    cycle = [0]
    u = min(neighbors[0])
    while u!=0:
        v, = set(neighbors[u])-{cycle[-1]}
        cycle.append(u)
        u = v
    return tuple(cycle) if len(cycle)==len(neighbors) else None


def square_decision(profile, neighbors, edges):
    near = [tuple(w for w in row if len(neighbors[v]&neighbors[w])==2)
            for v,row in enumerate(neighbors)]
    cycle = cyclic_order(near)
    if cycle is None:
        return None
    n = len(cycle)
    if {pair(cycle[i],cycle[(i+d)%n]) for i in range(n) for d in (1,2)}!=set(edges):
        return None
    near_count = 0
    for i,v in enumerate(cycle):
        row = profile[v]
        if tuple(sorted((cycle[(i-2)%n],cycle[(i-1)%n]))) in row:
            return True
        if tuple(sorted((cycle[(i-1)%n],cycle[(i+1)%n]))) in row:
            near_count += 1
    return near_count%2==0


def labeled(profile, permutation):
    rows = [None]*len(profile)
    for v,row in enumerate(profile):
        rows[permutation[v]] = ordered_blocks(tuple(permutation[w] for w in block) for block in row)
    return tuple(rows)


@cache
def small_quartic_tables(n):
    if n==5:
        orders = runpy.run_path(str(ROOT/"five_lines.py"))
        array = orders["labelled_catalogue"](orders["rational_catalogue"](5))
        return {tuple(ordered_blocks((row[:2],row[2:])) for row in order) for order in array}
    parity = runpy.run_path(str(ROOT/"projective-chart/parity-replay.py"))
    return parity["six_rational_profiles"]()


def octahedral_labeling(neighbors):
    unseen = set(range(6))
    matching = []
    while unseen:
        v = min(unseen)
        w, = unseen-{v}-neighbors[v]
        matching.extend((v,w))
        unseen.difference_update((v,w))
    return tuple(matching.index(w) for w in range(6))


@cache
def seven_exception():
    name = ROOT/"laman-directions/low-private-trail/results.json"
    raw = json.loads(name.read_text())["one_private_negative"]["profile"]
    return {labeled(raw,p) for p in permutations(range(7))}


@cache
def nearquartic_negative(n):
    data = json.loads((HERE/"small-results.json").read_text())["nearquartic"]
    name = "K5-minus-edge-plus-isolate" if n==5 else "octahedron-minus-edge"
    return {labeled(item["profile"],p) for item in data[name]["negatives"].values()
            for p in permutations(range(n))}


def high_cut(profile, edges):
    n = len(profile)
    if any(len(row)<2 for row in profile):
        return True,"high_cut_free_support"
    if len(edges)==2*n-1:
        return n>=7 or profile not in nearquartic_negative(n),"high_cut_nearquartic"
    neighbors = [set(w for block in row for w in block) for row in profile]
    if n<=6:
        key = labeled(profile,octahedral_labeling(neighbors)) if n==6 else profile
        return key in small_quartic_tables(n),"small_quartic"
    square = square_decision(profile,neighbors,edges)
    if square is not None:
        return square,"cycle_square"
    if n==7 and profile in seven_exception():
        return False,"seven_support_obstruction"
    return True,"high_cut_quartic"


def decide(profile):
    pending = [profile]
    assembly = None
    reason = "tiny_carrier"
    while pending:
        current = pending.pop()
        n = len(current)
        if n<=2:
            reason = "tiny_carrier"
            continue
        edges = edges_of(current)
        parts = graph_components(n,edges)
        if len(parts)>1:
            assembly = assembly or "disjoint_components"
            pending.extend(restrict(current,part) for part in reversed(parts))
            continue
        kept = tuple(v for v,row in enumerate(current) if sum(map(len,row))>=3)
        if len(kept)<n:
            # Degrees can only decrease as vertices in this batch are peeled.
            pending.append(restrict(current,kept))
            continue
        cut = essential_cut(n,edges)
        if cut is not None and cut[0]<=2:
            assembly = assembly or "small_cut_factorization"
            _,side = cut
            other = tuple(sorted(set(range(n))-set(side)))
            pending.extend(restrict(current,labels) for labels in (other,side))
        elif len(edges)<=2*n-2:
            reason = "sparse_after_cut_check"
        elif cut is not None:
            reason = f"dense_essential_{cut[0]}_cut"
        else:
            valid,reason = high_cut(current,edges)
            if not valid:
                return False,reason
    return True,assembly or reason


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("json_file",type=Path)
    parser.add_argument("--carrier",action="store_true",help="read an explicit array of carrier blocks")
    args = parser.parse_args()
    try:
        data = json.loads(args.json_file.read_text())
        profile,reason = (read_carrier(data),None) if args.carrier else reduce_hypergraph(data)
    except (ValueError,OSError) as e:
        parser.error(str(e))
    valid,reason = (False,reason) if profile is None else decide(profile)
    print(json.dumps({"realizable":valid,"branch":reason},sort_keys=True))


if __name__ == "__main__":
    main()

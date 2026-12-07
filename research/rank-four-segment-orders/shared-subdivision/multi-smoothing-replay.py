"""Exact controls for restoring several deleted block paths at once."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
import json
import runpy

HERE = Path(__file__).resolve().parent
geometry = runpy.run_path(str(HERE.parent /
    "seam-reuse/joint-bridges/reference-transfer/replay.py"))
side, line, pin_pair, record, require = (geometry[key] for key in
    ("side", "line", "pin_pair", "record_geometry", "require"))


def pair(a, b):
    return tuple(sorted((a,b)))


def components(vertices, connections):
    neighbors = {v: set() for v in vertices}
    for a,b in connections:
        if a in neighbors and b in neighbors:
            neighbors[a].add(b)
            neighbors[b].add(a)
    remaining = set(vertices)
    groups = []
    while remaining:
        work = [min(remaining)]
        group = set()
        remaining.remove(work[0])
        while work:
            item = work.pop()
            group.add(item)
            fresh = neighbors[item] & remaining
            remaining -= fresh
            work.extend(sorted(fresh))
        groups.append(group)
    return groups


def find_paths(rows, deleted):
    membership = {(v,w):(v,i) for v,blocks in rows.items()
                  for i,block in enumerate(blocks) for w in block}
    edge_set = {pair(a,b) for a,b in membership}
    require(sum(len(block) for row in rows.values() for block in row)==len(membership)
            and all((b,a) in membership and a != b for a,b in membership),
            "incidences must be reciprocal and simple")
    require(all(tuple(map(len, rows[v])) == (2,2) for v in deleted),
            "a deleted support must have two full blocks")
    inner = {v for v in membership.values() if v[0] in deleted}
    edges = [(membership[a,b], membership[b,a]) for a,b in sorted(edge_set)]
    paths = components(inner, edges)
    retained = {e for e in edge_set if not set(e) & deleted}
    virtual, boundary, slot = {}, {}, {}
    for index,path in enumerate(paths):
        ends = []
        for a,b in edges:
            if a in path and b not in inner:
                ends.append((a,b))
            if b in path and a not in inner:
                ends.append((b,a))
        require(len(ends) == 2, "a deleted block component lacks two ends")
        names = pair(*(outside[0] for _,outside in ends))
        require(names[0] != names[1] and names not in retained and names not in virtual,
                "invalid repeated or already marked virtual edge")
        virtual[names] = index
        boundary[index] = ends
        for occurrence in path:
            slot[occurrence] = index
    old_rows = {}
    for v, blocks in rows.items():
        if v in deleted:
            continue
        old_rows[v] = []
        for i,block in enumerate(blocks):
            new = []
            for w in block:
                if w in deleted:
                    p = slot[membership[w,v]]
                    w = next(outside[0] for _,outside in boundary[p] if outside[0] != v)
                new.append(w)
            old_rows[v].append(tuple(new))
    by_support = {v: pair(slot[(v,0)], slot[(v,1)]) for v in sorted(deleted)}
    require(all(a != b for a,b in by_support.values()), "both blocks of one support share a path")
    contacts = {pair(a[0],b[0]):slot[a if a in inner else b] for a,b in edges
                if a in inner or b in inner}
    return old_rows, retained, virtual, boundary, by_support, contacts


def canonical(eq):
    scalar = next(a for a in eq[:2] if a)
    return tuple(a/scalar for a in eq)


def marked_rows(rows):
    return {v: [tuple("".join(pair(v,w)) for w in block) for block in blocks]
            for v,blocks in rows.items()}


def complete_literal(rows, lines, points):
    literal = marked_rows(rows)
    for v,blocks in literal.items():
        if len(blocks)==2:
            pin_pair(literal,lines,points,v)
    expected = (len(points),sum(map(len,literal.values())),
                max(len(k)+2*(len(blocks)==2) for blocks in literal.values() for k in blocks),0)
    return record(literal,points,lines,expected)


def digit_refinement(bundles, contact_paths):
    digits = {}
    n = sum(map(len, bundles.values()))
    for (p,q), members in bundles.items():
        def refine(group):
            if len(group) == 1:
                return
            red = components(group,[e for e,path in contact_paths.items() if path==p])
            blue = components(group,[e for e,path in contact_paths.items() if path==q])
            mid = [a&b for a in red for b in blue if a&b]
            require(len(mid)>1, "two path colors remain connected on a bundle")
            for i,a in enumerate(red):
                for j,b in enumerate(blue):
                    for v in sorted(a&b):
                        digits[v].append((i,(n+1)*j))
            for part in mid:
                refine(part)
        digits.update({v:[] for v in members})
        refine(set(members))
    return digits


def line_assignment(old, paths_of, boundary, anchors, digits):
    classes = defaultdict(list)
    for v,(p,q) in paths_of.items():
        classes[canonical(line(anchors[p],anchors[q]))].append(v)
    pinned_total, alternatives = 0, {}
    seed = Random(9906)
    for coeff, supports in classes.items():
        axis = int(coeff[1] == 0)
        x = {p:anchors[p][axis] for v in supports for p in paths_of[v]}
        retained_line = next((v for v, eq in old.items() if canonical(eq)==coeff), None)
        if retained_line is None:
            pinned = set()
        else:
            pinned = {p for p,ends in boundary.items() for inner,outer in ends
                      if inner[0] in supports and outer[0]==retained_line}
        pinned_total += len(pinned)
        require(all(not set(paths_of[v]) <= pinned for v in supports),
                "a deleted support has two pinned anchors")
        unique = sorted({paths_of[v] for v in supports})
        free = sorted(set(x)-pinned)
        for _ in range(48):
            heights = {p:F(seed.randint(1, 15*len(x)**2)) for p in free} | {
                p:F(0) for p in pinned}
            leading = {(p,q):(heights[q]-heights[p])/(x[q]-x[p]) for p,q in unique}
            if all(leading.values()) and len(set(leading.values())) == len(leading):
                break
        else:
            raise ValueError("failed to assign distinct first-order slopes")
        for v in supports:
            p,q = paths_of[v]
            alternatives[v] = (coeff,axis,x[p],x[q],heights[p],heights[q],digits[v])
    return alternatives, len(classes), pinned_total


def insert_prepare(rows, deleted, old):
    old_rows, retained, virtual, boundary, paths_of, contacts = find_paths(rows, deleted)
    require(set(old_rows)==set(old), "retained support table does not match")
    old_cuts = {p:side.crossing(old,*p) for p in combinations(old,2)}
    require(len(set(old_cuts.values()))==len(old_cuts), "nongeneric retained layout")
    anchors = {index:side.crossing(old,*p) for p,index in virtual.items()}
    bundle = defaultdict(list)
    for v,path_pair in paths_of.items():
        bundle[path_pair].append(v)
    digits = digit_refinement(bundle,contacts)
    alternatives, count, pinned = line_assignment(old, paths_of, boundary, anchors, digits)
    old_edges = retained|virtual.keys()
    smoothed = complete_literal(old_rows,old,{"".join(p):side.crossing(old,*p) for p in old_edges})
    shape = {"removed": sorted(deleted), "paths": len(anchors), "coincident_limit_classes": count,
             "same_path_pairs": sum(len(g)>1 for g in bundle.values()),
             "refinement_depth": max(map(len,digits.values())), "pinned_anchors": pinned}
    return shape, alternatives, contacts, retained, anchors, smoothed


def add_line(coeffs, eta):
    coeff,axis,p,q,h_p,h_q,digits = coeffs
    left = eta*h_p + sum((eta**j)*a for j,(a,_) in enumerate(digits,2))
    right = eta*h_q + sum((eta**j)*b for j,(_,b) in enumerate(digits,2))
    deriv = (right-left)/(q-p)
    free = left-deriv*p
    result = list(coeff)
    result[axis] -= deriv
    result[2] -= free
    return result


def gap_radius(smoothed):
    # All old marks are distinct. Preserve their relative slots by returning
    # each contact strictly within a third of the old minimum infinity distance.
    point = [tuple(map(F,p)) for p in smoothed["points"].values()]
    return min(max(abs(x-y) for x,y in zip(a,b,strict=True))
               for a,b in combinations(point,2))/3


def restore(rows, deleted, old, seed):
    shape, coeffs, contacts, retained, anchors, smoothed = insert_prepare(rows, deleted, old)
    gap = gap_radius(smoothed)
    rng = Random(seed)
    for height in range(3, 24):
        eta = F(1, 2**height)
        raw = {v:add_line(c,eta) for v,c in coeffs.items()}
        for _ in range(16):
            # Make the generic perturbation higher order than every digit.
            scale = eta**(3 + shape["refinement_depth"])
            full = old | {v:tuple(x+scale*rng.randint(-11,11) for x in l) for v,l in raw.items()}
            try:
                all_cuts = {p:side.crossing(full,*p) for p in combinations(full,2)}
                require(len(set(all_cuts.values()))==len(all_cuts), "coinciding crossings")
                cuts = {"".join(e):side.crossing(full,*e) for e in retained | contacts.keys()}
                jump = max(max(abs(x-y) for x,y in
                               zip(cuts["".join(e)],anchors[p],strict=True)) for e,p in contacts.items())
                require(jump < gap, "a virtual mark did not retain its slot")
                require(all(cuts["".join(e)]==side.crossing(old,*e) for e in retained),
                        "a true retained mark moved")
                witness = complete_literal(rows,full,cuts)
            except ValueError:
                continue
            return {**shape, "old_real_marks": len(retained), "eta":str(eta),
                    "max_anchor_displacement":str(jump), "initial_slot_radius":str(gap),
                    "rebuild": {v:list(map(str,eq)) for v,eq in full.items()},
                    "literal_pairs_checked":witness["point_count"]*witness["segment_count"]}
    raise ValueError("the exact rational lift did not find a small enough neighborhood")


def path_rows(walks, extra=()):
    groups = defaultdict(list)
    for path in walks:
        for i,v in enumerate(path):
            adjacent = tuple(path[j] for j in (i-1,i+1) if 0<=j<len(path))
            groups[v].append(adjacent)
    for a,b in extra:
        groups[a].append((b,))
        groups[b].append((a,))
    return dict(groups)


def axis_lines(points, seed):
    rng = Random(seed)
    for _ in range(100):
        slopes = rng.sample(range(-4*len(points), 4*len(points)+1),2*len(points))
        layout = {}
        for i,(a,b,x,y) in enumerate(points):
            for v,m in zip((a,b),slopes[2*i:2*i+2],strict=True):
                layout[v] = (F(m),F(-1),F(y-m*x))
        cuts = {side.crossing(layout,a,b) for a,b in combinations(layout,2)}
        if len(cuts) == len(layout)*(len(layout)-1)//2:
            return layout
    raise ValueError("could not create generic fixed lines for anchors")


def joined_retained(walks):
    # Join the two boundary slots at each retained support into its one block.
    ends = [(p[0],p[-1]) for p in walks]
    neighbors = defaultdict(list)
    for i, (_,b) in enumerate(ends):
        a = ends[(i+1)%len(ends)][0]
        neighbors[a].append(b)
        neighbors[b].append(a)
    rows = path_rows(walks)
    for v,targets in neighbors.items():
        require(len(rows[v])==1, "the cycle control should use disjoint endpoint pairs")
        rows[v][0] += tuple(targets)
    return rows


def repeat_count(rows, deleted):
    occurrences = {(v,w):(v,i) for v,blocks in rows.items()
                   for i,block in enumerate(blocks) for w in block}
    groups = components(set(occurrences.values()),
                        [(occurrences[v,w], occurrences[w,v]) for v,w in occurrences])
    return sum(any((v,0) in group and (v,1) in group for group in groups)
               for v in deleted)


def three_connected(rows):
    edges = {pair(v,w) for v,blocks in rows.items() for block in blocks for w in block}
    return all(len(components(set(rows)-set(cut),edges))==1
               for n in range(3) for cut in combinations(rows,n))



def four_port_return(rows, outside, receivers, centers, seed, first_bits=4):
    stage = runpy.run_path(str(HERE.parent / "clustered-blocks/six_cycle_replay.py"))
    lift = stage["four_port_lines"]
    renamed = dict(zip("WXYZ","ABCD",strict=True))
    outer_edges = {pair(v,w) for v,row in rows.items() for block in row for w in block
                   if v in outside and w in outside}
    all_edges = {pair(v,w) for v,row in rows.items() for block in row for w in block}
    rng = Random(seed)
    for depth in range(first_bits, first_bits + 14):
        for _ in range(20):
            fronts = {}
            for inner,outer in receivers.items():
                center = centers[inner]
                a,b,_ = outside[outer]
                eps = F(rng.randint(-36,36),2**depth)
                fronts[renamed[inner]] = (center[0]+eps*b,center[1]-eps*a)
            try:
                method, new = lift(fronts)
                full = outside | {v:new[renamed[v]] for v in renamed}
                all_cuts = {p:side.crossing(full,*p) for p in combinations(full,2)}
                require(len(set(all_cuts.values()))==len(all_cuts), "nongeneric four-port lift")
                marks = {"".join(e):side.crossing(full,*e) for e in all_edges}
                for inner,outer in receivers.items():
                    require(marks["".join(pair(inner,outer))] == fronts[renamed[inner]],
                            "the lifted mark missed its prescribed port")
                require(all(marks["".join(e)]==side.crossing(outside,*e) for e in outer_edges),
                        "the four-port return moved an outside mark")
                checked = complete_literal(rows,full,marks)
                return {"method":method, "old_real_marks":len(outer_edges),
                        "rebuild": {v:list(map(str,eq)) for v,eq in full.items()},
                        "literal_pairs_checked": checked["point_count"]*checked["segment_count"]}
            except ValueError:
                continue
    raise ValueError("no rational four-port splice control")


def splice_control(rows, old):
    _, _, virtual, boundary, _, contacts = find_paths(rows,set("WXYZ"))
    receivers = {inner[0]:outer[0] for ends in boundary.values() for inner,outer in ends}
    require(set(receivers)==set("WXYZ"), "the four-path template needs four different ends")
    anchors = {index:side.crossing(old,*p) for p,index in virtual.items()}
    centers = {inner:anchors[contacts[pair(inner,outer)]] for inner,outer in receivers.items()}
    return four_port_return(rows,old,receivers,centers,81984)


def marked_splice_control(old):
    # The edge JK is on the third path and blocks splicing the first.
    # Removing WXYZ instead leaves one-ended fragments on A and B.
    rows = joined_retained(("AJWXYZKB","CYWZXD","EJKF"))
    p,q,r = (side.crossing(old,*e) for e in ("AB","CD","EF"))
    for height in range(3,18):
        eta = F(1,2**height)
        open_anchors = [geometry["mix"](p, (p[0]+old[v][1],p[1]-old[v][0]), eta)
                        for v in "AB"]
        aim = [(r[0],r[1]+s*eta**2) for s in (-1,1)]
        middle = old|{v:line(a,b) for v,a,b in zip("JK",open_anchors,aim,strict=True)}
        staged = [side.crossing(middle,*edge) for edge in ("JA","KB","JE","KF","JK")]
        moved = max(max(abs(x-y) for x,y in zip(point,anchor,strict=True))
                    for point,anchor in zip(staged,(p,p,r,r,r),strict=True))
        if moved >= F(1,5):
            continue
        cuts = {side.crossing(middle,a,b) for a,b in combinations(middle,2)}
        if len(cuts)!=len(middle)*(len(middle)-1)//2:
            continue
        receivers = {"W":"J","X":"D","Y":"C","Z":"K"}
        centers = {"W":staged[0],"X":q,"Y":q,"Z":staged[1]}
        out = four_port_return(rows,middle,receivers,centers,762)
        out["marked_shortcut"] = "JK"
        out["JK_fixed"] = list(map(str,staged[4]))
        out["half_anchors"] = [list(map(str,point)) for point in open_anchors]
        out["max_first_stage_displacement"] = str(moved)
        return out
    raise ValueError("no exact lift for the blocked marked shortcut")


def main():
    data = {}
    control = axis_lines((("A","B",0,0),("C","D",2,0),("E","F",4,0)),15326)
    two = joined_retained(("AWZB","CWD","EZF"))
    data["coincident_limit_two_adjacent_repeats"] = restore(two,{"W","Z"},control,22)
    refined = joined_retained(("AWZB","CWVZD","EVF"))
    data["coincident_path_pair"] = restore(refined,{"W","V","Z"},control,26)
    mixed = {v:list(row) for v,row in refined.items()}
    for a,b in ("AD","BF","CE"):
        mixed[a].append((b,))
        mixed[b].append((a,))
    require(three_connected(mixed) and repeat_count(mixed,set("WVZ"))==3,
            "invalid three-connected, three-repeat control")
    mixed_lines = axis_lines((("A","B",0,0),("C","D",2,0),("E","F",4,0)),1)
    data["three_connected_three_repeats"] = restore(mixed,set("WVZ"),mixed_lines,1702)
    many = "WXYZUV"
    borders = ("CD","EF","GH","IJ","KL","MN")
    fixed = axis_lines((("A","B",0,0),*((a,b,2*i,0) for i,(a,b) in
                                         enumerate(borders,1))),125)
    long = joined_retained(("A"+many+"B",*(a+v+b for v,(a,b) in zip(many,borders,strict=True))))
    data["six_adjacent_repeats"] = restore(long,set(many),fixed,434)

    # Two virtual pairs share A. The W chord equals A, and only one of
    # W's two anchors is pinned because T handles the other contact to A.
    for slopes in ((1,2,-2,3,-1,4),(2,4,1,-3,3,-1),(2,3,-1,-2,4,5)):
        pinned_old = {"A":(F(0),F(1),F(0))}
        for v,m,x,y in zip("BCDEFG",slopes,(0,2,4,4,6,6),(0,0,1,1,2,2),strict=True):
            pinned_old[v] = (F(m),F(-1),F(y-m*x))
        cuts = {side.crossing(pinned_old,a,b) for a,b in combinations(pinned_old,2)}
        if len(cuts)==21:
            break
    else:
        raise ValueError("fixed pinned layout has a triple intersection")
    pinned = path_rows(("AWZB","ATWC","DTE","FZG"),("BD","CF","EG"))
    for v in "ABCDEFG":
        pinned[v] = [tuple(w for block in pinned[v] for w in block)]
    data["one_pinned_anchor"] = restore(pinned,{"W","Z","T"},pinned_old,7)
    require(data["one_pinned_anchor"]["pinned_anchors"] == 1, "expected a pinned anchor")
    small = path_rows(("AWB","AVWC","BVC"))
    for v in "ABC":
        small[v] = [tuple(w for block in small[v] for w in block)]
    triangle = {"A":(F(0),F(1),F(0)), "B":(F(1),F(0),F(0)), "C":(F(1),F(1),F(-1))}
    data["two_pinned_limit_classes"] = restore(small,{"W","V"},triangle,2541)
    require(data["two_pinned_limit_classes"]["pinned_anchors"] == 2,
            "expected a pinned anchor in each limit class")
    blocked = joined_retained(("AWXYZB","CYWZXD"))
    try:
        blocked_old = axis_lines((("A","B",0,0),("C","D",2,0)),912)
        insert_prepare(blocked,set("WXYZ"),blocked_old)
    except ValueError as exc:
        require(str(exc) == "two path colors remain connected on a bundle",
                "failure of the wrong eligibility condition")
        paths = ("WXYZ", "YWZX")
        farthest = max(sum(abs(path.index(a)-path.index(b)) for path in paths)
                       for a,b in combinations("WXYZ",2))
        require(farthest == 4, "wrong two-path normalized radius bound")
        data["refinement_blocked_control"] = {
            "failed_condition":str(exc), "projected_radius_lower_bound":str(F(1,farthest)),
            "original_feasibility":"yes by four-port return"}
    else:
        raise ValueError("a doubly connected bundle was accepted by the refinement test")
    data["splice_bypasses_localization_bound"] = splice_control(blocked,blocked_old)
    shared_receiver = path_rows(("AWXYZB","AYWZXD"),("BD",))
    for v in "BD":
        shared_receiver[v] = [tuple(w for block in shared_receiver[v] for w in block)]
    three_old = {"A":(F(0),F(1),F(0)), "B":(F(1),F(-1),F(0)), "D":(F(-1),F(-1),F(2))}
    data["splice_two_blocks_one_receiver"] = splice_control(shared_receiver,three_old)
    data["already_marked_shortcut_without_splicing"] = marked_splice_control(control)
    print(json.dumps(data, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

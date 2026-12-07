"""Recognize arbitrarily tight block components and lift exact certificates."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, count, permutations, product
import json
from pathlib import Path
import runpy
import string

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE.parent / "adjacent-cubic-pairs" / "replay.py"))
edge, line, literal, read_back = (prior[name] for name in ("edge", "line", "literal", "read_back"))
verify_intersections, plus_scaled = prior["verify_intersections"], prior["plus_scaled"]


def components(allowed, graph):
    unseen = set(allowed)
    while unseen:
        seen = set()
        pending = [min(unseen)]
        while pending:
            a = pending.pop()
            if a not in seen:
                seen.add(a)
                pending.extend((graph[a] & unseen)-seen)
        unseen -= seen
        yield seen


def contact_carrier(routes):
    out = defaultdict(list)
    declared = set()
    for row in routes:
        if len(row) < 3 or len(set(row)) != len(row):
            raise ValueError("expected a simple cycle of support labels")
        for a,b,c in zip(row[-1:]+row[:-1],row,row[1:]+row[:1],strict=True):
            out[b].append((a,c))
            pair = edge(b,c)
            if pair in declared:
                raise ValueError("the two blocks cannot reuse an edge")
            declared.add(pair)
    if any(len(rows)!=2 for rows in out.values()):
        raise ValueError("each support must have two blocks")
    return dict(out), declared


def bundles(blocks, edges):
    if any(len(rows)!=2 for rows in blocks.values()):
        raise ValueError("each support needs two block occurrences")
    where = {(i,j):(i,k) for i,rows in blocks.items() for k,row in enumerate(rows) for j in row}
    adjacent = {(i,k):set() for i,rows in blocks.items() for k,_ in enumerate(rows)}
    directed={(u,v) for a,b in edges for u,v in ((a,b),(b,a))}
    listed=sum(len(row) for rows in blocks.values() for row in rows)
    if set(where)!=directed or listed!=len(where) or len(directed)!=2*len(edges):
        raise ValueError("occurrences do not match the simple marked carrier")
    for a,b in edges:
        x,y=where[a,b],where[b,a]
        adjacent[x].add(y)
        adjacent[y].add(x)
    routes = list(components(adjacent, adjacent))
    index = {v:i for i,row in enumerate(routes) for v in row}
    by_pair = defaultdict(set)
    belongs = {}
    for v, rows in blocks.items():
        i,j=index[v,0],index[v,1]
        if i==j:
            raise ValueError(f"the two blocks of {v} belong to the same component")
        belongs[v] = min(i,j), max(i,j)
        by_pair[belongs[v]].add(v)
    marks = {(a,b):index[where[a,b]] for a,b in edges}
    colored = {ij: ({v:set() for v in subset}, {v:set() for v in subset})
               for ij,subset in by_pair.items()}
    for (a,b),i in marks.items():
        if belongs[a] == belongs[b]:
            pair=belongs[a]
            side=colored[pair][pair.index(i)]
            side[a].add(b)
            side[b].add(a)
    return routes, belongs, marks, by_pair, colored


def refine(labels, red, blue):
    """Find connected two-color obstruction or produce a hierarchy of endpoint perturbations."""
    values = {i: {} for i in labels}
    width = len(labels)+1

    def visit(subset, level):
        if len(subset) < 2:
            return None
        left = list(components(subset,red))
        right = list(components(subset,blue))
        if len(left)==len(right)==1:
            return sorted(subset)
        a = {i:n for n,component in enumerate(left) for i in component}
        b = {i:width*n for n,component in enumerate(right) for i in component}
        cells = defaultdict(set)
        for i in sorted(subset):
            xy = a[i],b[i]
            values[i][level]=xy
            cells[xy].add(i)
        for kids in cells.values():
            failure = visit(kids, level+1)
            if failure is not None:
                return failure

    return visit(set(labels),1),values


def pair_distances(subset, graph):
    rows={}
    for start in sorted(subset):
        distances = {start: 0}
        pending = [start]
        for v in pending:
            for w in sorted((graph[v] & subset)-set(distances)):
                pending.append(w)
                distances[w]=distances[v]+1
        if set(distances)!=subset:
            raise ValueError("the obstruction graph is not connected")
        rows[start]=distances
    return rows


def close_marks(lines, marks, centers, radius):
    for a,b in marks:
        A,B,C=lines[a]
        D,E,G=lines[b]
        denominator=A*E-B*D
        if not denominator:
            return False
        x,y=F(B*G-C*E,denominator),F(C*D-A*G,denominator)
        p,q=centers[marks[a,b]]
        if max(abs(x-p),abs(y-q))>=radius:
            return False
    return True


def make_generic(lines, stays_valid, fixed=()):
    chosen = set(fixed)
    for name in sorted(set(lines)-chosen):
        a,b,c=lines[name]
        if not b:
            raise ValueError("an unsuitable vertical line in the intermediate chart")
        fixed = {v:lines[v] for v in sorted(chosen)}
        crossings = verify_intersections(fixed)
        bad_slopes = {-x/y for x,y,_ in fixed.values()}
        for step in count(3):
            delta = F(1, 2**step)
            slope = next(-a/b+delta*k for k in range(len(fixed)+1)
                         if -a/b+delta*k not in bad_slopes)
            bad_intercepts = {p[1]-slope*p[0] for v,w in combinations(fixed,2)
                              for p in (crossings[v][w],)}
            intercept = next(-c/b+delta*k for k in range(len(bad_intercepts)+1)
                             if -c/b+delta*k not in bad_intercepts)
            moved = (-slope,F(1),-intercept)
            if stays_valid(lines | {name:moved}):
                lines[name] = moved
                chosen.add(name)
                break
    verify_intersections(lines)
    return lines


def clustered(blocks, edges, radius):
    routes, belongs, marks, by_pair, colored = bundles(blocks, edges)
    centers = [(F(i),F(i*i)) for i in range(len(routes))]
    depth = 0
    codes = {}
    for pair, subset in sorted(by_pair.items()):
        failure, values = refine(subset, *colored[pair])
        if failure is not None:
            left,right=(pair_distances(set(failure),g) for g in colored[pair])
            total=max(left[i][j]+right[i][j] for i,j in combinations(failure,2))
            return {"obstruction": failure, "centers": list(pair), "projection_radius": str(F(1,total)),
                    "largest_total_distance": total, "two_distance_tables": [left,right]}
        codes.update(values)
        depth=max(depth, *(max(table,default=0) for table in values.values()))
    for exp in count(2):
        epsilon=F(1,2**exp)
        trial = {}
        for v, (i,j) in belongs.items():
            table=codes[v]
            a=sum(epsilon**k*rows[0] for k,rows in table.items())
            b=sum(epsilon**k*rows[1] for k,rows in table.items())
            u,vv=centers[i],centers[j]
            normal=(u[1]-vv[1],vv[0]-u[0])
            trial[v]=line(plus_scaled(u,a,normal), plus_scaled(vv,b,normal))
        if all(row[1] for row in trial.values()) and close_marks(trial, marks, centers, radius/2):
            break
    generic=make_generic(trial,lambda data: close_marks(data,marks,centers,radius))
    literal_blocks={v: tuple(row for row in rows if row) for v,rows in blocks.items()}
    full=literal(generic,edges,literal_blocks)
    return {"support_lines": {v:list(map(str,row)) for v,row in generic.items()}, "bundles": {str(p): sorted(s) for p,s in by_pair.items()},
            "centers": [list(map(str,p)) for p in centers], "requested_radius": str(radius),
            "epsilon": str(epsilon), "refinement_depth": depth,
            "drawing": full, "point_segment_pairs": read_back(full)}


def separated_seed(n):
    labels=iter(string.ascii_uppercase)
    endpoints={pair:next(labels) for pair in combinations(range(n),2)}
    return contact_carrier([tuple(v for pair,v in endpoints.items() if i in pair) for i in range(n)])



def separated_orders(blocks, edges):
    """Use one order and an exact DAG test for a compatible second order."""
    routes,_,marks,_,_=bundles(blocks,edges)
    if len(routes)!=2:
        raise ValueError("comparison uses exactly two colored block components")
    attempts=0
    for first in permutations(sorted(blocks)):
        attempts+=1
        second=compatible_second_order(first,marks)
        if second:
            full=realize_separated_orders(first,second,marks,edges,blocks)
            return {"orders": [first,second], "attempts": attempts, "point_segment_pairs": read_back(full),
                    "full": full}
    return {"orders": None, "attempts": attempts}


def compatible_second_order(first, marks):
    rank={v:i for i,v in enumerate(first)}
    predecessors={v:set() for v in first}
    for (a,b),color in marks.items():
        if (rank[a]<rank[b]) == (color==0):
            predecessors[b].add(a)
        else:
            predecessors[a].add(b)
    order=[]
    while predecessors:
        ready=min((v for v,row in predecessors.items() if not row),default=None)
        if ready is None:
            return None
        order.append(ready)
        del predecessors[ready]
        for row in predecessors.values():
            row.discard(ready)
    return tuple(order)


def realize_separated_orders(first, second, marks, edges, blocks):
    slopes={v:F(i) for i,v in enumerate(first)}
    offsets={v:F(i) for i,v in enumerate(second)}
    lines={v:(-slopes[v],F(1),-offsets[v]) for v in first}

    def sides(co):
        for (a,b),side in marks.items():
            x,y,z=co[a]
            q,r,s=co[b]
            denom=x*r-y*q
            if not denom or (F(y*s-z*r,denom) >= 0 if side==0 else F(y*s-z*r,denom) <= 0):
                return False
        return True

    if not sides(lines):
        raise ValueError("the two orders failed their line sign constraints")
    return literal(make_generic(lines,sides),edges,blocks)


def six_control():
    blocks = {"A": ("CE","DF"), "B": ("CF","DE"), "C": ("AF","BE"),
              "D": ("FB","EA"), "E": ("AB","DC"), "F": ("CD","BA")}
    edges = {edge(i,j) for i,row in blocks.items() for group in row for j in group}
    lines = {"A": (-7,1,79), "B": (30,1,3), "C": (-12,1,-79),
             "D": (12,1,-1), "E": (-19,1,35), "F": (-5,1,-22)}
    bad = clustered(blocks,edges,F(1,128))
    if len(bad.get("obstruction", [])) != 6:
        raise ValueError("the named genuine drawing should fail the tight-center test")
    drawing = literal(lines,edges,blocks)
    separator=separated_orders(blocks,edges)
    if not separator["orders"]:
        raise ValueError("the six-support control should permit a global separator")
    return {"tight_center_obstruction": bad, "full": drawing, "point_segment_pairs": read_back(drawing),
            "separator_witness": separator}


def four_controls():
    labels="ABCD"
    pairs=list(combinations(labels,2))
    for color in product(range(3),repeat=len(pairs)):
        red={j:set() for j in labels}
        blue={j:set() for j in labels}
        for (a,b),code in zip(pairs,color,strict=True):
            if code:
                graph=red if code==1 else blue
                graph[a].add(b)
                graph[b].add(a)
        outright=any(len(list(components(a,red)))==len(list(components(a,blue)))==1
                     for size in range(2,5) for a in combinations(labels,size))
        detected,_=refine(labels,red,blue)
        if bool(detected)!=outright:
            raise ValueError("the recursion disagreed with subset enumeration")
    return 3**len(pairs)



TEMPLATE = {"A": (7,1,-4), "B": (10,1,-9), "C": (-4,1,-2), "D": (2,1,-10),
            "U": (0,1,0), "V": (1,0,0)}


def short_cycle_decision(blocks, edges, max_length=5):
    """Recognize distinct block components, using no length bound with None."""
    if max_length is not None:
        if not 5<=max_length<=13:
            raise ValueError("the certified cycle bounds are from five through thirteen")
        if any(len(rows)!=2 or any(len(row)!=2 for row in rows) for rows in blocks.values()):
            raise ValueError("each pure split quartic needs two blocks of two contacts")
    elif any(len(rows)!=2 or any(len(row)>2 for row in rows) for rows in blocks.values()):
        raise ValueError("each support needs two prescribed blocks of at most two contacts")
    cycles,*_=bundles(blocks,edges)
    if max_length is not None and any(len(c)>max_length for c in cycles):
        raise ValueError("a block cycle exceeds the requested bound")
    initial = blocks
    active = set(initial)
    history = []
    while active:
        blocks={v: tuple(tuple(j for j in group if j in active) for group in initial[v]) for v in sorted(active)}
        if simple := next((v for v,rows in blocks.items() if sum(map(len,rows))<=2), None):
            active.remove(simple)
            history.append(("degree at most two", [simple]))
            continue
        kept = {e for e in edges if set(e)<=active}
        _,_,_,parts,colors=bundles(blocks,kept)
        obstruction = next(((ij,s) for ij,part in sorted(parts.items())
                            if (s:=refine(part,*colors[ij])[0])), None)
        if not obstruction:
            return {"realizable": True, "deletions": history, "clustered_core": sorted(active)}
        ij,failure=obstruction
        size=len(failure)
        full_cycles=all(all(len(graph[v].intersection(failure))==2 for v in failure)
                        for graph in colors[ij])
        if size==5:
            if full_cycles:
                return {"realizable": False, "obstruction": failure, "deletions": history}
            step="five-support path profile"
        elif size==6:
            step="isolated pair of hexagons" if full_cycles else "six-support path profile"
        elif size>=7:
            if full_cycles:
                if size%2 and any(all(set().union(*(a[w] for w in a[v]))-{v}==b[v] for v in failure)
                                  for a,b in (colors[ij], colors[ij][::-1])):
                    return {"realizable": False, "obstruction": failure, "deletions": history}
                step="isolated pair of heptagons" if size==7 else "isolated pair of spanning cycles"
            elif max_length is None:
                step="path profile with a certified twelve-support reduction"
            else:
                step=("path profile with at most nine supports" if max_length<=10
                      else "path profile with at most twelve supports")
        elif size==4:
            step="complementary four-support paths"
        else:
            raise ValueError("a connected two-color obstruction should have at least four supports")
        history.append((step,failure))
        active.difference_update(failure)
    return {"realizable": True, "deletions": history, "clustered_core": []}


def orders_valid(lines, edges, blocks):
    positions = defaultdict(dict)
    for a,b in edges:
        u,v,w=lines[a]
        x,y,z=lines[b]
        denom=u*y-v*x
        if not denom:
            return False
        p=(F(v*z-w*y,denom),F(w*x-u*z,denom))
        positions[a][b]=p[0] if v else p[1]
        positions[b][a]=p[0] if y else p[1]
    for a, rows in blocks.items():
        if len(rows)==2 and all(rows):
            g,h=([positions[a][b] for b in row] for row in rows)
            if not (max(g)<min(h) or max(h)<min(g)):
                return False
    return True


def four_support_fixture():
    # The two pentagons through A,B,C,D close through different supports.
    blocks,edges = contact_carrier(("ABCDU","CADBV","UVWXY","WZH","XZI","YHI"))
    test=short_cycle_decision(blocks,edges)
    if not test["realizable"] or test["deletions"][0] != ("complementary four-support paths",list("ABCD")):
        raise ValueError("the intended local obstruction was not removed")
    old = set(blocks)-set("ABCD")
    small_edges={e for e in edges if set(e)<=old}
    small_blocks={v:tuple(tuple(w for w in row if w in old) for row in blocks[v]) for v in sorted(old)}
    reduced=clustered(small_blocks,small_edges,F(1,128))
    lines={v:tuple(map(F,h)) for v,h in reduced["support_lines"].items()}
    hits=verify_intersections(lines)
    origin=hits["U"]["V"]
    directions={v:(lines[v][1],-lines[v][0]) for v in "UV"}
    cap={v:max(abs(next((x-o)/d for x,o,d in zip(p,origin,directions[v],strict=True) if d))
               for p in hits[v].values()) for v in "UV"}
    a,b=2*(1+cap["U"]), 2*(1+cap["V"])

    def moved(x,y):
        along=plus_scaled(origin,a*x,directions["U"])
        return plus_scaled(along,b*y,directions["V"])

    trial=lines.copy()
    for name in "ABCD":
        u,v,w=map(F,TEMPLATE[name])
        trial[name]=line(moved(-w/u,0),moved(0,-w/v))
    if not orders_valid(trial,edges,blocks):
        raise ValueError("transplanted template failed complete block order")
    full=literal(make_generic(trial,lambda co: orders_valid(co,edges,blocks),old),edges,blocks)
    if any(full["points"][a+b]!=reduced["drawing"]["points"][a+b] for a,b in small_edges):
        raise ValueError("a fixed retained mark moved")
    return {"decision": test, "reduced": reduced, "full": full,
            "point_segment_pairs": read_back(reduced["drawing"],full)}


def short_cycle_controls():
    negative=short_cycle_decision(*contact_carrier(("ABCDE","ACEBD")))
    if negative["realizable"] or negative["obstruction"]!=list("ABCDE"):
        raise ValueError("the complementary pentagon component should reject")
    fano=defaultdict(list)
    triangles=("ABC","ADE","AFG","BDF","BEG","CDG","CEF")
    for a,b,c in triangles:
        fano[a].append((b,c))
        fano[b].append((a,c))
        fano[c].append((a,b))
    invalid_cases={"three_blocks_per_support": (fano,set(combinations("ABCDEFG",2))),
                   "repeated_neighbor": ({"A":("BC","CD"),"B":("AC","CD"),
                                          "C":("AB","BD"),"D":("AB","BC")},
                                         set(combinations("ABCD",2)))}
    invalid={}
    for test,fixture in invalid_cases.items():
        try:
            short_cycle_decision(*fixture)
        except ValueError as error:
            invalid[test]=str(error)
        else:
            raise ValueError(f"the invalid carrier {test} was accepted")
    return {"closure_fixture": four_support_fixture(), "complementary_pentagons": negative,
            "invalid_carriers_rejected": invalid}


def main():
    required=contact_carrier(("ABCDE","ACFBG","DFEG"))
    examples=[clustered(*required,F(1,128)),clustered(*required,F(1,4096)),
              clustered(*separated_seed(4),F(1,128)),clustered(*separated_seed(6),F(1,1024))]
    if any("obstruction" in x for x in examples) or examples[0]["refinement_depth"]<2:
        raise ValueError("the intended clustered examples should succeed")
    blocked=contact_carrier(("ABCDE","ACEBD"))
    pentagon=clustered(*blocked,F(1,128))
    if len(pentagon.get("obstruction", []))!=5:
        raise ValueError("the complementary pentagons should fail the tight-center test")
    separation=separated_orders(*blocked)
    if separation["orders"]:
        raise ValueError("the complementary pentagons cannot be globally separated")
    print(json.dumps({"clustered_examples": examples, "color_graph_controls": four_controls(),
                      "six_support_positive_counterexample": six_control(),
                      "pentagon_cluster_obstruction": pentagon, "pentagon_separator_test": separation,
                      "short_cycle_recognition": short_cycle_controls()}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

"""Exact projective three-line interfaces and cyclic transversal controls."""

from fractions import Fraction as Q
from itertools import combinations, count, permutations, product
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
G = runpy.run_path(str(HERE.parent/"fixed-free-layouts"/"replay.py"))
FIVE = runpy.run_path(str(HERE.parent/"five_lines.py"))
through,meet,dot = (G[v] for v in ("through","meeting","dot"))
SIDES = "ABC"
FRAME = ((Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1)))
TRIANGLE = {v:through(FRAME[i],FRAME[(i+1)%3]) for i,v in enumerate(SIDES)}


def weighted(weights,rows):
    return tuple(sum(w*t for w,t in zip(weights,coords,strict=True)) for coords in zip(*rows))


def at(i,t,vertices=FRAME):
    return weighted((1-t,t),(vertices[i],vertices[(i+1)%3]))


def barycentric(p,vertices):
    a,b,c = (G["signed_area"](*vertices[:i],p,*vertices[i+1:]) for i in range(3))
    area = a+b+c
    assert area
    return a/area,b/area,c/area


def from_values(values,vertices):
    chart = tuple(barycentric(p,vertices) for p in FRAME)
    b0,b1,b2 = (sum(s*t for s,t in zip(values,row,strict=True)) for row in chart)
    return b1-b0,b2-b0,b0


def corners(lines,shared):
    # Start of a cyclic side is its meeting with the preceding side.
    return tuple(meet(lines,shared[i-1],v) for i,v in enumerate(shared))


def affine_samples(forms):
    """Hit every open cell of finitely many affine line tests."""
    graphs = []
    event_x = set()
    for c,a,b in forms:
        if b:
            graphs.append((-a/b,-c/b))
        elif a:
            event_x.add(-c/a)
    for (m,b),(n,c) in combinations(graphs,2):
        if m!=n:
            event_x.add((c-b)/(m-n))
    for x in gaps(event_x):
        for y in gaps({m*x+b for m,b in graphs}):
            yield x,y


def gaps(cuts):
    if not cuts:
        return (Q(0),)
    points = sorted(cuts)
    return (points[0]-1,*((a+b)/2 for a,b in zip(points,points[1:])),points[-1]+1)


def marked_edges(profile):
    return {tuple(sorted((u,v))) for u,blocks in profile.items() for row in blocks for v in row}


def align(profile,left,right,shared=SIDES):
    assert set(left)&set(right)==set(shared)
    assert G["generic"](left) and G["generic"](right)
    vertices_left,vertices_right = corners(left,shared),corners(right,shared)
    mapped = {edge:barycentric(meet(right,*edge),vertices_right)
              for edge in marked_edges(profile) if set(edge)<=right.keys() and not set(edge)<=left.keys()}
    retained = {edge:meet(left,*edge) for edge in marked_edges(profile) if set(edge)<=left.keys()}
    assert retained.keys()|mapped.keys()==marked_edges(profile)
    values = {u:tuple(dot(line,p) for p in vertices_right)
              for u,line in right.items() if u not in left}
    tests = [(Q(0),Q(1),Q(0)),(Q(0),Q(0),Q(1)),*mapped.values()]
    for u in shared:
        i = shared.index(u)
        axis = 0 if vertices_left[i][0]!=vertices_left[(i+1)%3][0] else 1
        coordinate = tuple(p[axis] for p in vertices_left)
        for e,p in retained.items():
            if u not in e:
                continue
            for f,w in mapped.items():
                if u in f:
                    tests.append(tuple((t-p[axis])*z for t,z in zip(coordinate,w,strict=True)))
    assert all(any(row) for row in tests)
    tests = sorted({tuple(x/next(v for v in row if v) for x in row) for row in tests})

    def layout(scales):
        return left|{v:from_values(tuple(c/s for c,s in zip(raw,scales,strict=True)),vertices_left)
                     for v,raw in values.items()}

    cells = 0
    for x,y in affine_samples(tests):
        cells += 1
        base = (Q(1),x,y)
        if not G["orders_valid"](profile,layout(base)):
            continue
        signs = [sum(a*b for a,b in zip(row,base,strict=True)) for row in tests]
        assert all(signs)
        safe = min([Q(1)]+[abs(s)/(2*(abs(a)+abs(b)))
                            for (_,a,b),s in zip(tests,signs,strict=True) if a or b])
        if G["generic"](layout(base)):
            return layout(base),{"scale":base,"samples":cells,"tests":len(tests)}
        for k in count(2):
            t = safe/k
            scale = (Q(1),x+t,y+t**9)
            proposed = layout(scale)
            if G["generic"](proposed):
                assert G["orders_valid"](profile,proposed)
                return proposed,{"scale":scale,"samples":cells,"tests":len(tests)}
    return None,{"samples":cells,"tests":len(tests)}


def point_leaves(prefix,ratio):
    lines = dict(TRIANGLE)
    for i,r in enumerate(ratio):
        p = at(i,r)
        for k in count(2):
            q = (Q(k),Q(k*k+3))
            cand = lines|{prefix+str(i):through(p,q)}
            if G["generic"](cand):
                lines = cand
                break
    return lines


def separate_leaves():
    return {v:((SIDES[i-1],"P"+str(i)),(SIDES[(i+1)%3],"Q"+str(i)))
            for i,v in enumerate(SIDES)}|{
                prefix+str(i):((v,),) for prefix in "PQ" for i,v in enumerate(SIDES)}


def fixed_layout_controls():
    profile = separate_leaves()
    left = point_leaves("Q",[Q(1,3)]*3)
    no_right = point_leaves("P",[Q(1,2)]*3)
    failed,negative = align(profile,left,no_right)
    assert failed is None
    # One return at a time can enter its own window. These matrices need
    # not agree, and the unused returning lines have no contacts.
    marginals = []
    for v in SIDES:
        i = SIDES.index(v)
        p = "P"+str(i)
        restrict = {k:tuple(tuple(w for w in row if not w.startswith("P") or w==p) for row in rows)
                    for k,rows in profile.items() if not k.startswith("P") or k==p}
        drawing,data = align(restrict,left,{k:r for k,r in no_right.items() if k in SIDES or k==p})
        assert drawing is not None
        marginals.append({"line":v,**data})
    yes_right = point_leaves("P",[Q(1,4)]*3)
    ordinary,good = align(profile,left,yes_right)
    assert ordinary is not None
    mixed = {"A":(("U","P0"),("V",)),"B":((),),"C":((),),
             "U":(("A",),),"V":(("A",),),"P0":(("A",),)}
    u = at(0,Q(-2))
    v = at(0,Q(-1))
    left2 = TRIANGLE|{"U":through(u,(4,5)),"V":through(v,(3,8))}
    right2 = {k:r for k,r in yes_right.items() if k in SIDES or k=="P0"}
    flip,flipped = align(mixed,left2,right2)
    assert flip is not None and min(flipped["scale"])<0
    thresholds = point_leaves("Q",[Q(2,3)]*3)
    one = {v:((SIDES[i-1],"P"),(SIDES[(i+1)%3],"Q"+str(i))) for i,v in enumerate(SIDES)}
    one |= {"Q"+str(i):((v,),) for i,v in enumerate(SIDES)}
    one["P"] = (("A","C"),("B",))
    right3 = TRIANGLE|{"P":line_from_ratios((Q(-4,9),Q(3,2),Q(3,2)))}
    checked,split = align(one,thresholds,right3)
    assert checked is not None
    return {"coupled_no":{"profile":profile,"left":left,"right":no_right,
                          "independent_alignments":marginals,**negative},
            "ordinary_yes":{"profile":profile,"left":left,"right":yes_right,"lines":ordinary,
                            **good,**G["literal"](profile,ordinary)},
            "mixed_sign":{"profile":mixed,"left":left2,"right":right2,"lines":flip,
                          **flipped,**G["literal"](mixed,flip)},
            "private_split":{"profile":one,"left":thresholds,"right":right3,"lines":checked,
                             **split,**G["literal"](one,checked)}}


def line_from_ratios(r):
    a,b,c = Q(1),-1/r[0],1/(r[0]*r[1])
    assert c/a==-r[2]
    return from_values((a,b,c),FRAME)


def transversal_profile(pair=None):
    profile = {u:((SIDES[i-1],"P"),(SIDES[(i+1)%3],"Q")) for i,u in enumerate(SIDES)}
    if pair is None:
        return profile|{u:(tuple(SIDES),) for u in "PQ"}
    return profile|{u:((side,other),tuple(k for k in SIDES if k!=side))
                    for u,other,side in zip("PQ","QP",pair,strict=True)}


def transversals(catalogue):
    controls = {}
    for i,j in permutations(range(3),2):
        k, = set(range(3))-{i,j}
        p,q = [None]*3,[None]*3
        p[i],p[j],p[k] = Q(-1,2),Q(6),Q(1,3)
        q[i],q[j],q[k] = Q(1),Q(-2),Q(1,2)
        lines = TRIANGLE|{"P":line_from_ratios(p),"Q":line_from_ratios(q)}
        selectors = ((SIDES[i],SIDES[j]) if j==(i+1)%3 else (SIDES[k],SIDES[k]))
        profile = transversal_profile(selectors)
        for order in (p,q):
            assert all(v!=-1 for v in order)
        assert G["generic"](lines) and G["orders_valid"](profile,lines)
        controls["".join(selectors)] = {"exceptional":[SIDES[i],SIDES[j]],"profile":profile,
                                          "lines":lines,**G["literal"](profile,lines)}
    known = set()
    labels = SIDES+"PQ"
    for a in SIDES:
        for b in SIDES:
            desired = transversal_profile((a,b))
            blocks = [[tuple(labels.index(w) for w in col) for col in desired[u]] for u in labels]
            if any(all(FIVE["ordered_split"](row,req) for row,req in zip(orders,blocks,strict=True))
                   for orders in catalogue):
                known.add(a+b)
    assert known==controls.keys()
    return {"feasible":controls,"excluded":sorted(a+b for a in SIDES for b in SIDES if a+b not in known),
            "all_exact_order_types":len(catalogue)}


def direct_identifications():
    graph = marked_edges(transversal_profile())
    labels = SIDES+"PQ"
    counts = []
    for k in range(1,6):
        valid=0
        for first in combinations(labels,k):
            for second in permutations(labels,k):
                image = dict(zip(second,first,strict=True))
                right = {tuple(sorted(image.get(v,"r"+v) for v in e)) for e in graph}
                degree = {u:sum(u in row for row in right|graph) for e in right|graph for u in e}
                valid+= max(degree.values())<=4
        counts.append(valid)
    assert counts==[0,0,0,0,120]
    return counts



def released_corner(catalogue):
    # Remove AB and PQ. Taking away a literal mark does not remove its
    # geometric crossing from the complete order of the five lines.
    labels = SIDES+"PQ"
    neighbors = [tuple(v for v in range(5) if v!=u and {u,v} not in ({0,1},{3,4}))
                 for u in range(5)]
    rows = []
    for row in neighbors:
        options = (FIVE["all_splits"](row) if len(row)==4 else
                   {FIVE["split"]((v,),tuple(w for w in row if w!=v)) for v in row})
        rows.append(((row,),*sorted(options)))
    cases = list(product(range(4),repeat=5))
    indices = {code:i for i,code in enumerate(cases)}
    covers = []
    for order,data in sorted(catalogue.items()):
        exterior = []
        for v in (3,4):
            if all(not min(order[u].index((u-1)%3),order[u].index((u+1)%3))
                           < order[u].index(v)
                           < max(order[u].index((u-1)%3),order[u].index((u+1)%3))
                   for u in range(3)):
                exterior.append(labels[v])
        if not exterior:
            continue
        options = []
        for u,row in enumerate(order):
            kept = tuple(v for v in row if v in neighbors[u])
            options.append([j for j,p in enumerate(rows[u])
                            if len(p)==1 or FIVE["ordered_split"](kept,p)])
        mask = sum(1<<indices[code] for code in product(*options))
        covers.append((mask,data,exterior))
    remaining = (1<<len(cases))-1
    witness = []
    pairs = 0
    while remaining:
        mask,data,exterior = max(covers,key=lambda row:(remaining&row[0]).bit_count())
        keep = mask&remaining
        assert keep
        slopes,intercepts = data
        lines = {v:(Q(m),Q(-1),Q(b)) for v,m,b in zip(labels,slopes,intercepts,strict=True)}
        assert G["generic"](lines)
        for v in exterior:
            for i,u in enumerate(SIDES):
                p = barycentric(meet(lines,u,v),corners(lines,SIDES))
                assert p[(i+2)%3]==0 and p[i]*p[(i+1)%3]<0
        assigned = [j for j in range(len(cases)) if (keep>>j)&1]
        for j in assigned:
            profile = {v:tuple(tuple(labels[k] for k in block) for block in rows[u][choice])
                       for u,(v,choice) in enumerate(zip(labels,cases[j],strict=True))}
            assert G["orders_valid"](profile,lines)
            pairs += G["literal"](profile,lines)["literal_pairs"]
        witness.append({"slopes":slopes,"intercepts":intercepts,"outside_triangle":exterior,
                        "base_four_profile_ids":assigned})
        remaining &= ~keep
    return {"profiles":len(cases),"literal_pairs":pairs,"cover":witness}

def replay():
    controls=fixed_layout_controls()
    catalogue = FIVE["labelled_catalogue"](FIVE["rational_catalogue"](5))
    cyclic=transversals(catalogue)
    return {"fixed_alignment":controls,"cyclic_transversals":cyclic,
            "released_corner":released_corner(catalogue),
            "degree_feasible_direct_identifications_by_overlap":direct_identifications(),
            "literal_pairs":sum(v.get("literal_pairs",0) for v in controls.values())+
                            sum(v["literal_pairs"] for v in cyclic["feasible"].values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

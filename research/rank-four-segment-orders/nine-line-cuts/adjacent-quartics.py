"""Exact insertion of two marked supports over a fixed generic drawing."""

from fractions import Fraction as Q
from itertools import combinations, count, product
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
T = runpy.run_path(str(HERE.parent/"single-block-cycle"/"triangle-interfaces-replay.py"))
G = T["G"]
strict_point = runpy.run_path(str(HERE/"chord_windows.py"))["strict_point"]
cross,meet,det = (G[v] for v in ("cross","meeting","determinant"))
plus,scale = G["plus"],G["scaled"]
COORDINATES = tuple(tuple(Q(i==j) for j in range(3)) for i in range(3))


def value(row,p):
    return sum(a*b for a,b in zip(row,p,strict=True))


def sign(x):
    return (x>0)-(x<0)


def direction(line):
    return -line[1],line[0]


def strict_position(p,q,axis):
    return (q[0]-p[0])*axis[0]+(q[1]-p[1])*axis[1]>0


def order_mask(blocks,before):
    """1 permits the recorded order, 2 its reverse."""
    lo,hi = blocks
    return (int(all(before(u,v) for u in lo for v in hi)) +
            2*int(all(before(v,u) for u in lo for v in hi)))


def inhomogeneous(rows):
    result = strict_point([(c,a,b) for a,b,c in rows])
    if result is None:
        return None
    x,y = result
    point = (x,y,Q(1))
    assert all(value(row,point)>0 for row in rows)
    return point


def normalized(row,signed=True):
    first = next(x for x in row if x)
    divisor = abs(first) if signed else first
    return tuple(x/divisor for x in row)


def rays(rows):
    ends = set()
    for a,b in combinations(rows,2):
        u = cross(a,b)
        if any(u):
            for v in (u,scale(-1,u)):
                if all(value(row,v)>=0 for row in rows):
                    ends.add(normalized(v))
    assert len(ends)>=3
    return tuple(sorted(ends))


def line_cones(profile,fixed,label,other,receivers,old_points):
    names = set(sum(profile[label],()))-{other}
    linear = set(COORDINATES)
    for u in names:
        a,b,_ = fixed[u]
        linear.add((b,-a,Q(0)))
        linear.update((*p,Q(1)) for (k,_v),p in old_points.items() if k==u)
    linear.update(cross(fixed[u],fixed[v]) for u,v in combinations(sorted(names),2))
    linear = sorted({normalized(row,False) for row in linear})
    tested = set()
    for b,c in T["affine_samples"](linear):
        p = (Q(1),b,c)
        sides = tuple(sign(value(row,p)) for row in linear)
        if sides in tested:
            continue
        tested.add(sides)
        assert all(sides)
        den = {u:sign(cross(p,fixed[u])[2]) for u in names}
        coords = {u:meet(fixed|{label:p},label,u) for u in names}
        axis = direction(p)
        fixed_order = {(u,v):strict_position(coords[u],coords[v],axis)
                       for u,v in permutations2(sorted(names))}
        permitted = {}
        for u in receivers:
            if not G["is_split"](profile[u]):
                continue
            blocks = tuple(tuple(v for v in row if v!=other) for row in profile[u])
            if u not in names:
                continue
            def before(v,w):
                if label==v:
                    return sign(value(p,(*old_points[u,w],Q(1))))*den[u]<0
                if label==w:
                    return sign(value(p,(*old_points[u,v],Q(1))))*den[u]>0
                return strict_position(old_points[u,v],old_points[u,w],direction(fixed[u]))
            permitted[u] = order_mask(blocks,before)
        if any(mask==0 for mask in permitted.values()):
            continue
        inequalities = [scale(s,row) for s,row in zip(sides,linear,strict=True)]
        yield den,fixed_order,permitted,inequalities,rays(inequalities)


def permutations2(values):
    return ((u,v) for u in values for v in values if u!=v)


def on_new(blocks,state,other,sign_at):
    if not G["is_split"](blocks):
        return True
    den,relative,*_ = state
    def before(u,v):
        if v==other:
            return den[u]*sign_at[u]>0
        if u==other:
            return den[v]*sign_at[v]<0
        return relative[u,v]
    return bool(order_mask(blocks,before))


def orientations(profile,p,q,at,p_state,q_state):
    _,_,ps,*_ = p_state
    _,_,qs,*_ = q_state
    both = {u:ps.get(u,3)&qs.get(u,3) for u in ps.keys()|qs.keys()}
    if any(v==0 for v in both.values()):
        return ()
    requirements = []
    p_den,q_den = p_state[0],q_state[0]
    for u in both.keys() & p_den.keys() & q_den.keys():
        left,right = profile[u]
        if (p in left)==(q in left):
            continue
        expected = 1 if p in left else -1
        requirements.append((both[u],-expected*p_den[u]*q_den[u]*at[u]))
    return tuple(s for s in (-1,1) if all(mask&(1 if s*want==1 else 2)
                                         for mask,want in requirements))


def oriented_pairs(ends):
    for a,b in permutations2(ends):
        edge = cross(a,b)
        if any(edge):
            yield a,b,edge


def interior(ends,r):
    pos = [v for v in ends if value(v,r)>0]
    neg = [v for v in ends if value(v,r)<0]
    zero = [v for v in ends if value(v,r)==0]
    terms = [cross(cross(a,b),r) for a,b in product(pos,neg)]+zero
    assert pos and neg
    return tuple(map(sum,zip(*terms,strict=True)))


def insertion_data(profile,fixed,p,q):
    assert set(profile)==set(fixed)|{p,q} and G["generic"](fixed)
    assert all((len(row)<=2 if len(blocks)==2 else len(row)<=4)
               for blocks in profile.values() for row in blocks)
    for u,blocks in profile.items():
        ends = sum(blocks,())
        assert len(set(ends))==len(ends) and u not in ends
        assert all(u in sum(profile[v],()) for v in ends)
    restricted = {u:tuple(r for row in profile[u] if (r:=tuple(v for v in row if v in fixed)))
                  for u in fixed}
    if not G["orders_valid"](restricted,fixed):
        return None
    receivers = sorted((set(sum(profile[p],()))|set(sum(profile[q],())))-{p,q})
    retained = {(u,v):meet(fixed,u,v) for u in receivers for v in sum(restricted[u],())}
    cone_p = tuple(line_cones(profile,fixed,p,q,receivers,retained))
    cone_q = tuple(line_cones(profile,fixed,q,p,receivers,retained))
    return receivers,cone_p,cone_q


def extend(profile,fixed,p="P",q="Q"):
    prepared = insertion_data(profile,fixed,p,q)
    if prepared is None:
        return None,{"retained_profile_invalid":True}
    receivers,cone_p,cone_q = prepared
    stats = {"cone_counts":[len(cone_p),len(cone_q)],"intersection_signs":0,
             "orientation_branches":0,"linear_systems":0}
    signs = {tuple(sign(value(fixed[u],(x,y,Q(1)))) for u in receivers)
             for x,y in T["affine_samples"]([(fixed[u][2],*fixed[u][:2]) for u in receivers])}
    for pattern in sorted(signs):
        assert all(pattern)
        at = dict(zip(receivers,pattern,strict=True))
        region = [scale(s,fixed[u]) for u,s in at.items()]
        stats["intersection_signs"] += 1
        pc = [c for c in cone_p if on_new(profile[p],c,q,at)]
        qc = [c for c in cone_q if on_new(profile[q],c,p,at)]
        for a,b in product(pc,qc):
            for orient in orientations(profile,p,q,at,a,b):
                stats["orientation_branches"] += 1
                for (u,v,e),(w,z,f) in product(oriented_pairs(a[-1]),oriented_pairs(b[-1])):
                    direction_test = cross(e,f)
                    if not any(direction_test):
                        continue
                    rows = [*region,u,scale(-1,v),w,scale(-1,z),scale(orient,direction_test)]
                    stats["linear_systems"] += 1
                    r = inhomogeneous(rows)
                    if r is None:
                        continue
                    p_edge,q_edge = cross(e,r),cross(f,r)
                    p_inside,q_inside = interior(a[-1],r),interior(b[-1],r)
                    assert sign(det(e,f,r))==orient
                    for k in count(1):
                        t = Q(1,2**k)
                        pl,ql = plus(p_edge,scale(t,p_inside)),plus(q_edge,scale(t,q_inside))
                        if sign(cross(pl,ql)[2])==orient:
                            break
                    assert value(pl,r)==value(ql,r)==0
                    lines = fixed|{p:pl,q:ql}
                    assert G["orders_valid"](profile,lines)
                    generic = dict(fixed)
                    for label in (p,q):
                        for k in count(1):
                            test = generic|{label:(Q(1),Q(k),Q(k*k+1))}
                            if G["generic"](test):
                                generic = test
                                break
                    for k in count(1):
                        t = Q(1,2**k)
                        draw = fixed|{label:plus(scale(1-t,lines[label]),scale(t,generic[label]))
                                      for label in (p,q)}
                        if G["generic"](draw) and G["orders_valid"](profile,draw):
                            stats |= {"intersection_before_genericization":r,
                                      "linear_rows":rows,"determinant_sign":orient}
                            return draw,stats
    return None,stats




def extend_pinned(profile,fixed,first_pin,second_pin,p="P",q="Q"):
    """Two specified remote marks, with exact feasibility in the intersection coordinates."""
    pinned = dict(zip((p,q),(first_pin,second_pin),strict=True))
    for label,(receiver,point) in pinned.items():
        assert receiver in sum(profile[label],()) and receiver in fixed
        assert value(fixed[receiver],point)==0 and point[2]==1
        if any(value(row,point)==0 for name,row in fixed.items() if name!=receiver):
            return None,{"pin_at_retained_crossing":True}
    s,t = first_pin[1],second_pin[1]
    if s==t:
        return None,{"coincident_pins":True}
    prepared = insertion_data(profile,fixed,p,q)
    if prepared is None:
        return None,{"retained_profile_invalid":True}
    receivers,cone_p,cone_q = prepared
    poles = {tuple(sign(value(fixed[u],(x,y,Q(1)))) for u in receivers)
             for x,y in T["affine_samples"]([(fixed[u][2],*fixed[u][:2]) for u in receivers])}
    stats = {"cone_counts":[len(cone_p),len(cone_q)],"linear_systems":0}
    a,b = s,t
    for pattern in sorted(poles):
        at = dict(zip(receivers,pattern,strict=True))
        region = [scale(x,fixed[u]) for u,x in at.items()]
        pc = [c for c in cone_p if on_new(profile[p],c,q,at)]
        qc = [c for c in cone_q if on_new(profile[q],c,p,at)]
        for cp,cq in product(pc,qc):
            permitted = orientations(profile,p,q,at,cp,cq)
            for i,j,orient in product((-1,1),(-1,1),permitted):
                rows = [*region,*(scale(i,cross(u,a)) for u in cp[3]),
                        *(scale(j,cross(v,b)) for v in cq[3]),
                        scale(i*j*orient,cross(a,b))]
                stats["linear_systems"]+=1
                r = inhomogeneous(rows)
                if r is None:
                    continue
                def at_r(vec):
                    return fixed|{p:scale(i,cross(a,vec)),q:scale(j,cross(b,vec))}
                if G["generic"](at_r(r)):
                    draw = at_r(r)
                else:
                    for k in count(1):
                        step = Q(1,2**k)
                        point = plus(r,(step,step**3,Q(0)))
                        if all(value(u,point)>0 for u in rows) and G["generic"](at_r(point)):
                            draw = at_r(point)
                            break
                assert G["orders_valid"](profile,draw)
                for label,(receiver,point) in pinned.items():
                    assert meet(draw,label,receiver)==point[:2]
                return draw,{"linear_rows":rows,**stats}
    return None,stats

def profile_from_edges(lines,edges):
    profile = {}
    for u,line in lines.items():
        neighbors = sorted({v for v in lines if tuple(sorted((u,v))) in edges},
                           key=lambda v:value((*direction(line),0),(*meet(lines,u,v),Q(1))))
        if len(neighbors)>2:
            profile[u] = (tuple(neighbors[:2]),tuple(neighbors[2:]))
        else:
            profile[u] = (tuple(neighbors),)
    return profile


def flexible_background_control():
    profile = {
        "A": (("B","P"),("D","C")), "B": (("A","P"),("D","Q")),
        "C": (("P","D"),("Q","A")), "D": (("C","B"),("Q","A")),
        "P": (("C","B"),("A","Q")), "Q": (("P","D"),("C","B")),
    }
    fixed = G["parabola_lines"]("ABCD")
    rejected,note = extend(profile,fixed)
    assert rejected is None and note.get("cone_counts") and not note["orientation_branches"]
    moved = {v:(Q(m),Q(-1),Q(b)) for v,m,b in zip("ABCDPQ",(3,4,2,1,0,5),(-6,7,18,8,-17,-12),strict=True)}
    assert G["generic"](moved) and G["orders_valid"](profile,moved)
    retained = {v:moved[v] for v in "ABCD"}
    repaired,after = extend(profile,retained)
    assert repaired is not None
    return {"profile":profile,"fixed":fixed,"rejected":note,"moved_example":moved,
            "moved_fixed_supports":retained,"recomputed":repaired,**after,**G["literal"](profile,repaired)}


def six_receivers(adjacent):
    old = "ABCDEF"
    lines = G["parabola_lines"]("CQABEPDF")
    edges = {tuple(sorted((u,old[(i+1)%6]))) for i,u in enumerate(old)}
    if adjacent:
        edges |= {tuple(sorted((v,u))) for v,block in (("P","ABC"),("Q","DEF")) for u in block}
        edges.add(("P","Q"))
    else:
        edges |= {tuple(sorted((v,u))) for v,block in (("P","ABCD"),("Q","ABEF")) for u in block}
    profile = profile_from_edges(lines,edges)
    assert G["orders_valid"](profile,lines)
    fixed = {u:lines[u] for u in old}
    drawing,note = extend(profile,fixed)
    assert drawing is not None and all(drawing[u]==fixed[u] for u in old)
    return {"profile":profile,"fixed":fixed,"lines":drawing,**note,**G["literal"](profile,drawing)}

def replay():
    out = {}
    for a,b in product("ABC",repeat=2):
        profile = T["transversal_profile"]((a,b))
        fixed = T["TRIANGLE"]
        drawing,note = extend(profile,fixed)
        valid = a==b or "ABC".index(b)==("ABC".index(a)+1)%3
        assert (drawing is not None)==valid,(a,b,note)
        out[a+b] = {"profile":profile,"fixed":fixed,"lines":drawing,**note}
        if drawing is not None:
            out[a+b] |= G["literal"](profile,drawing)
    outside = {"same_profile_changed_layout":flexible_background_control(),
               "six_distinct_receivers":six_receivers(True),
               "unmarked_mutual_intersection":six_receivers(False)}
    return {"cyclic_controls":out,"additional_controls":outside,
            "literal_pairs":sum(row.get("literal_pairs",0) for row in (out|outside).values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

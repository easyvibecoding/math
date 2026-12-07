"""Exact tests and constructions for two alternating four-contact folds."""

from fractions import Fraction as Q
from itertools import combinations, count, product
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
U = runpy.run_path(str(HERE/"unfolded-fixed-free.py"))
S = runpy.run_path(str(HERE/"signed-localization.py"))
C = runpy.run_path(str(HERE/"quartic-cycle-fold-replay.py"))
G,D = U["G"],U["D"]
dot,meet,through,plus,scale = (U[v] for v in ("dot","meeting","through","plus","scaled"))
difference = C["difference"]
CELLS = ("A","B","C","D")
BITS = dict(zip(CELLS,((0,0),(1,0),(1,1),(0,1)),strict=True))


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def open_interval(low,high):
    a = max(low) if low else None
    b = min(high) if high else None
    if a is None:
        return b-1 if b is not None else Q(0)
    if b is None:
        return a+1
    return (a+b)/2 if a<b else None


def quadrants(ratios,empty):
    """Choose cuts and points on y = r*x in the four indicated quadrants."""
    assert set(ratios)==(set(CELLS)-({"A"} if empty else set()))
    if empty and ratios["C"]<0:
        return None
    for s in ((Q(1),) if empty else (Q(1),Q(-1),Q(0))):
        low = [Q(0)] if empty else []
        high = []
        for name,r in ratios.items():
            a,b = BITS[name]
            if (r>0)==bool(a) and not b:
                low.append(r*s)
            if (r>0)!=bool(a) and b:
                high.append(r*s)
        t = open_interval(low,high)
        if t is None:
            continue
        xy = {"A":(Q(0),Q(0))} if empty else {}
        for name,r in ratios.items():
            a,b = BITS[name]
            goes_right = bool(b)==(r>0)
            x = open_interval(([s] if a else [])+([t/r] if goes_right else []),
                              ([] if a else [s])+([] if goes_right else [t/r]))
            if x is None:
                break
            xy[name] = (x,r*x)
        else:
            assert all((x>s)==bool(BITS[k][0]) and (y>t)==bool(BITS[k][1])
                       and x!=s and y!=t for k,(x,y) in xy.items())
            return (s,t),xy
    return None


def normalize(profile,z,w):
    active,before,_,_ = G["block_components"](profile)
    assert {u for u in active if before[u,0]==before[u,1]}=={z,w}
    original = before[z,0]
    assert before[w,0]==original
    assert all(len(profile[v][j])==2 and set(profile[v][j])<=set(active)
               for (v,j),k in before.items() if k==original)
    if w in profile[z][1]:
        profile = profile|{z:profile[z][::-1]}
    if z in profile[w][1]:
        profile = profile|{w:profile[w][::-1]}
    subject = profile|{v:(sum(profile[v],()),) for v in (z,w)}
    active,comp,at,receivers = G["block_components"](subject)
    groups = {}
    for i,k in enumerate((z,w)):
        other = (w,z)[i]
        for bit,block in enumerate(profile[k]):
            for u in block:
                if u==other:
                    continue
                e = at[u,k]
                group,further = comp[e],comp[u,1-e[1]]
                groups.setdefault(group,{})[i] = (bit,u,further)
    assert len(groups) in (3,4)
    by_cell = {}
    for group,ports in groups.items():
        assert len(ports)==2
        a,b = (ports[i][0] for i in (0,1))
        label = next(v for v,row in BITS.items() if row==(a,b))
        by_cell[label] = (group,tuple(ports[i][1:] for i in (0,1)))
    assert set(by_cell)==(set(CELLS)-({"A"} if len(groups)==3 else set()))
    assert all(j not in groups for _,ends in by_cell.values() for _,j in ends)
    return profile,subject,active,comp,at,receivers,by_cell


def outer_trials(subject,fixed,active,comp,receivers,near):
    arcs,coupled = U["collect"](subject,fixed,active,comp,receivers)
    outside = [i for i in range(len(receivers)) if i not in near]
    h,reflect = U["slope_heights"](arcs,coupled,
                                  {v:{i for i in outside if v in receivers[i]} for v in fixed})
    special = {u for _,_,a,b in reflect.values() for u in (a,b)}
    selected = {u:subject[u] for u in active if u not in special}
    external = {u:r for u,r in selected.items() if all(comp[u,i] not in near for i in (0,1))}
    base_rows = D["centers_at_receivers"]([receivers[i] for i in outside],fixed)
    bases = {i:base_rows[j] for j,i in enumerate(outside)}
    raw = {}
    for i in outside:
        rows = {v:(a,b,-h[v][i]) for v in receivers[i] for a,b,_ in (fixed[v],)}
        raw[i] = G["center_spaces"]([receivers[i]],rows)[0][0]
    targets = U["targets"](bases,reflect,{pair:bases[pair[0]] for pair in reflect})
    for step in count(1):
        t = Q(1,2**step)
        seed = {i:plus(p,scale(t,raw[i])) for i,p in bases.items()}
        centers = U["blend"](seed,targets,t*t)
        if (U["centers_generic"](centers) and
            D["open_contact_intervals"](external,comp,centers,fixed) and
            all(dot(fixed[v],centers[a]) for (a,b),(x,y,_,_) in reflect.items() for v in (x,y))):
            yield t,centers,reflect,selected


def choose_axes(rest,fixed,by_cell):
    empty = len(by_cell)==3
    tied = {k:ends[0][1] for k,(_,ends) in by_cell.items() if ends[0][1]==ends[1][1]}
    flex = set(by_cell)-tied.keys()
    candidates = set(tied.values())
    for k in count(1):
        origin = (Q(k),Q(k*k+k+1))
        if all(dot(line,origin) for line in fixed.values()) and U["centers_generic"](rest|{-1:origin}):
            break
    guide = {i:difference(p,origin) for i,p in rest.items()}
    pos,neg = None,None
    if empty:
        pos = tied.get("C")
        if not ({"B","D"} & flex):
            neg = next(tied[k] for k in ("B","D") if tied[k]!=pos)
    elif len(candidates)>1:
        pos,neg = sorted(candidates)[:2]
    if pos is not None and neg is not None:
        p,m = guide[pos],guide[neg]
        x,y = plus(p,m),difference(m,p)
    else:
        x,y = (Q(1),Q(0)),(Q(0),Q(1))
    for j in count(2):
        t = Q(1,2**j)
        tx,ty = plus(x,scale(t,(-x[1],x[0]))),plus(y,scale(t*t,(-y[1],y[0])))
        if not det(tx,ty) or any(not det(tx,g) or not det(ty,g) for g in guide.values()):
            continue
        ratio = {i:det(tx,g)/det(ty,g) for i,g in guide.items()}
        rows = (through(origin,plus(origin,tx)),through(origin,plus(origin,ty)))
        if ((pos is None or neg is None or ratio[pos]>0>ratio[neg]) and
            G["generic"](fixed|dict(zip((0,1),rows,strict=True)))):
            break
    values = {k:ratio[i] for k,i in tied.items()}
    if empty:
        if ((pos is not None and ratio[pos]<0) or
            (pos is None and neg is not None and ratio[neg]>0)):
            ty = scale(-1,ty)
            values = {k:-v for k,v in values.items()}
        if "C" in flex:
            values["C"] = Q(1)
        for k in sorted(flex-{"C"}):
            values[k] = Q(-1)
    else:
        for k in sorted(flex):
            values[k] = Q(-1) if all(v>0 for v in values.values()) else Q(1)
        if quadrants(values,False) is None:
            ty = scale(-1,ty)
            values = {k:-v for k,v in values.items()}
    placed = quadrants(values,empty)
    assert placed is not None, (values,tied,flex)
    cuts,coordinates = placed
    velocity = {}
    for k,(i,ports) in by_cell.items():
        dx,dy = coordinates[k]
        g,h = (guide[j] for _,j in ports)
        if g==h:
            v = scale(dx,tx)
        else:
            v,_ = S["solve"]([(g[1],-g[0]),(h[1],-h[0])],[dx*det(tx,g),dy*det(ty,h)],2)
        assert v is not None
        velocity[i] = v
    return origin,(tx,ty),velocity,values,cuts


def first_order(profile,subject,fixed,active,comp,receivers,by_cell,schemes,z,w):
    near = {i for i,_ in by_cell.values()}
    for outer,rest,reflect,selected in outer_trials(subject,fixed,active,comp,receivers,near):
        origin,axes,vel,ratios,cuts = choose_axes(rest,fixed,by_cell)
        free = fixed|{v:through(origin,plus(origin,d)) for v,d in zip((z,w),axes,strict=True)}
        if any(not dot(free[v],p) for v in (z,w) for p in rest.values()):
            continue
        for step in range(1,65):
            t = Q(1,2**step)
            seed = rest|{i:plus(origin,scale(t,vel[i])) for i in near}
            if not U["centers_generic"](seed):
                target = U["targets"](seed,{}, {})
                seed |= {i:plus(seed[i],scale(t*t,target[i])) for i in near}
            if not U["centers_generic"](seed):
                continue
            if not D["open_contact_intervals"](selected,comp,seed,free):
                continue
            limits = {v:through(seed[comp[v,0]],seed[comp[v,1]]) for v in active}
            fold_only = {v:profile[v] for v in (z,w)}
            if not G["orders_valid"](fold_only,free|limits):
                continue
            result = U["draw_bundles"](profile,free,active,schemes,seed,reflect)
            return result,{"method":"intersecting_cuts","ratios":ratios,
                           "cuts":cuts,"outer_scale":outer,"center_scale":t}
    raise AssertionError("outer parameter stream exhausted")


def connected(vertices,edges):
    reached = {min(vertices)}
    while True:
        nxt = reached|{v for u,v in edges if u in reached}|{u for u,v in edges if v in reached}
        if nxt==reached:
            return reached==vertices
        reached = nxt


def local_rows(subject,comp,by_cell,active):
    near = {i for i,_ in by_cell.values()}
    far, = {j for _,ends in by_cell.values() for _,j in ends}
    tag = {i:k for k,(i,_) in by_cell.items()}
    members = {k:{v for v in active if i in (comp[v,0],comp[v,1])} for i,k in tag.items()}
    names = sorted(set.union(*members.values()))
    ids = {v:j for j,v in enumerate(names)}
    n = 2*len(names)
    pairs = {tuple(sorted((v,u))):comp[v,j]
             for v in names for j,row in enumerate(subject[v]) for u in row if u in ids}
    far_edges = {e for e,i in pairs.items() if i==far}
    anchors = {k:Q(j+1,32) for j,k in enumerate(CELLS)}
    cuts = (Q(0),Q(1,2))
    positions = {e:(Q(1) if i==far else anchors[tag[i]]) for e,i in pairs.items()}
    R,S_rows,_,_ = S["line_constraints"](names,positions,[],[])
    return near,far,tag,members,ids,far_edges,anchors,cuts,R,S_rows,n


def two_cuts(profile,subject,fixed,active,comp,receivers,by_cell,schemes,z,w):
    near,far,tag,members,ids,far_edges,anchors,cuts,R,S_rows,n = local_rows(
        subject,comp,by_cell,active)
    certificate,vector = {},None
    flips = (False,) if len(by_cell)==3 else (False,True)
    for flip in flips:
        mixed = ("A","C") if flip else ("B","D")
        core = set.union(*(members[k] for k in mixed))
        spanning = connected(core,{(u,v) for u,v in far_edges if {u,v}<=core})
        obs = []
        for name,(_,ends) in sorted(by_cell.items()):
            for j,((v,_),x) in enumerate(zip(ends,cuts,strict=True)):
                bit = BITS[name][j] ^ bool(j and flip)
                s = 1 if bit else -1
                row = [Q(0)]*n
                row[2*ids[v]:2*ids[v]+2] = [s*x,Q(s)]
                obs.append(row)
        vec,answer = S["signed_peel"](R,S_rows,obs,n)
        assert ("stages" in answer)==(not spanning), (subject,mixed,answer)
        certificate["AC" if flip else "BD"] = answer
        if "stages" in answer:
            vector = vec
            break
    if vector is None:
        return None,{"method":"separated_cuts_rejected","signed_evidence":certificate}
    for outer,rest,reflect,selected in outer_trials(subject,fixed,active,comp,receivers,near):
        p = rest[far]
        for k in range(1,2*(len(rest)+len(fixed))+10):
            axis,normal = (Q(1),Q(k)),(Q(-k),Q(1))
            if (any(not det(axis,difference(q,p)) for i,q in rest.items() if i!=far) or
                any(dot((*l[:2],0),axis)==0 for l in fixed.values())):
                continue
            origin = difference(p,axis)
            def at(x,y):
                return plus(origin,plus(scale(x,axis),scale(y,normal)))
            fixed_cuts = [at(x,0) for x in cuts]
            for a,b in product(range(1,len(fixed)**2+7),repeat=2):
                free = fixed|{z:through(fixed_cuts[0],at(-a,1)),
                              w:through(fixed_cuts[1],at(cuts[1]+b,1))}
                if G["generic"](free):
                    break
            else:
                continue
            centers = rest|{i:at(anchors[k],0) for i,k in tag.items()}
            if not D["open_contact_intervals"](selected,comp,centers,free):
                continue
            def rewrite(t):
                values = S["coefficients"](vector,t)
                return {v:through(at(0,values[2*i+1]),at(1,sum(values[2*i:2*i+2])))
                        for v,i in ids.items()}
            drawing = U["draw_bundles"](profile,free,active,schemes,centers,reflect,rewrite=rewrite)
            return drawing,{"method":"separated_cuts","outer_scale":outer,"coordinates":centers,
                            "signed_evidence":certificate,"reverse_second_block_order":flip}
    raise AssertionError("outer parameter stream exhausted")


def resolve(profile,fixed,z="Z",w="W"):
    profile,subject,active,comp,at,receivers,by_cell = normalize(profile,z,w)
    schemes,core = U["digits_for"](subject,active,comp,at)
    assert core is None, core
    args = profile,subject,fixed,active,comp,receivers,by_cell,schemes,z,w
    far = {j for _,ends in by_cell.values() for _,j in ends}
    if len(far)==1:
        return two_cuts(*args)
    return first_order(*args)



def singleton_obstruction(profile):
    _,subject,active,comp,_,_,by_cell = normalize(profile,"Z","W")
    assert all(ends[0][0]==ends[1][0] for _,ends in by_cell.values())
    _,_,_,members,_,far_edges,*_ = local_rows(subject,comp,by_cell,active)
    pairs = {k:next(iter(row)) for k,row in members.items()}
    assert connected(set(pairs.values()),far_edges)
    assert tuple(sorted((pairs["B"],pairs["D"]))) in far_edges
    assert "A" not in pairs or tuple(sorted((pairs["A"],pairs["C"]))) in far_edges
    return {"gap_supports":pairs,"induced_far_edges":sorted(far_edges)}


def intercept_control(extra):
    z,w = (Q(0),Q(1),Q(0)),(Q(1),Q(0),Q(0))
    lines = {"Z":z,"W":w}
    for k,(x,y) in zip(CELLS,((1,1),(3,-3),(4,5),(-2,4)),strict=True):
        lines[k] = through((Q(x),Q(0)),(Q(0),Q(y)))
    if extra:
        p = through((Q(15),Q(-55,4)),(Q(-6),Q(-9)))
        lines |= {"P":p,"F":(Q(7),Q(3),Q(-68))}
    return lines


def replay():
    make = C["profile_with_cycle"]
    cases = {
        "separate_guides":("ZAWBZCWD",("FA","GB","HC","ID"),"FGHI"),
        "one_flexible_gap":("ZAXWBZCWD",("XBCDF","GA"),"FG"),
        "one_empty_mixed_directions":("ZWBZCWD",("FB","GC","HD"),"FGH"),
        "one_empty_flexible_opposite":("ZWBZCLWD",("CBDF","GL"),"FG"),
        "common_far":("ZAWBZCWD",("BADC",),""),
        "common_far_reverse_needed":("ZAWBZCWD",("ABDC",),""),
        "common_far_empty":("ZWBZCWD",("BCD",),""),
        "crossing_port_connectivity_without_spanning":("ZAWBKLZCWD",("KACBDL",),""),
        "empty_diagonal_connected":("ZWBZCWD",("BDC",),""),
        "two_diagonals_with_external_bridge":("ZAWBZCWD",("ACPBD","FP"),"F"),
        "two_diagonals_connected":("ZAWBZCWD",("ACBD",),""),
    }
    output = {}
    for name,(cycle,paths,free) in cases.items():
        profile = make(tuple(cycle),list(map(tuple,paths)),set(free))
        fixed = ({"F":intercept_control(True)["F"]} if name.endswith("bridge")
                 else G["parabola_lines"](sorted(free)))
        drawing,note = resolve(profile,fixed)
        if name.endswith("bridge"):
            assert drawing is None and note["method"]=="separated_cuts_rejected"
            drawing = intercept_control(True)
        if name.endswith("connected"):
            assert drawing is None and note["method"]=="separated_cuts_rejected"
            output[name] = {"profile":profile,"ordinary_obstruction":
                            singleton_obstruction(profile),**note}
            continue
        assert G["generic"](drawing) and G["orders_valid"](profile,drawing),name
        assert all(drawing[k]==v for k,v in fixed.items())
        output[name] = {"profile":profile,"lines":drawing,"fixed":fixed,**note,**G["literal"](profile,drawing)}
    samples = (-2,-1,1,2)
    for r in product(samples,repeat=4):
        values = dict(zip(CELLS,map(Q,r),strict=True))
        kept = (quadrants(values,False) is not None or
                quadrants({k:-v for k,v in values.items()},False) is not None)
        expected = (min(r)<0<max(r) or r[0]!=r[2] or r[1]!=r[3])
        assert kept==expected,r
    for b,c,d in product(samples,repeat=3):
        kept = quadrants(dict(zip("BCD",map(Q,(b,c,d)),strict=True)),True) is not None
        assert kept==(c>0 and (min(b,d)<0 or b<d)),(b,c,d)
    return {"cases":output,"scalar_cases":4**4+4**3,
            "literal_pairs":sum(row.get("literal_pairs",0) for row in output.values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

"""Resolve a single four-contact fold in a cycle when the local test succeeds."""

from fractions import Fraction as F
from itertools import combinations, count
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
U = runpy.run_path(str(HERE/"unfolded-fixed-free.py"))
L = runpy.run_path(str(HERE/"signed-localization.py"))
S = runpy.run_path(str(HERE/"cubic-folds-replay.py"))
K = runpy.run_path(str(HERE/"common-guide-core.py"))
G,D = U["G"],U["D"]
dot,meeting,through,plus,scaled,blend = (U[v] for v in
    ("dot","meeting","through","plus","scaled","blend"))
difference,direction_for,projection_velocity,first_digit = (S[v] for v in
    ("difference","direction_for","projection_velocity","first_digit"))


def resolve_cycle(profile, free, z):
    active,orig,_,_ = G["block_components"](profile)
    assert [u for u in active if orig[u,0]==orig[u,1]]==[z]
    cycle = orig[z,0]
    assert all(all(v in active for v in row) and len(row)==2
               for u in active for j,row in enumerate(profile[u]) if orig[u,j]==cycle)
    subject = profile|{z:(tuple(v for row in profile[z] for v in row),)}
    active,comp,at,receivers = G["block_components"](subject)
    pair_for = {v:tuple(comp[v,i] for i in (0,1)) for v in active}
    port = {}
    for side,block in enumerate(profile[z]):
        for v in block:
            pair = pair_for[v]
            group = comp[at[v,z]]
            other = next(i for i in pair if i!=group)
            port.setdefault(group,{})[side] = (v,other)
    assert len(port)==2 and all(len(row)==2 for row in port.values())
    tied = {i:next(iter(q)) for i,rows in port.items()
            if len(q:={j for _,j in rows.values()})==1}
    coincident = None
    if len(tied)==2 and len(set(tied.values()))==1:
        coincident = frozenset((*tied,*tied.values()))
    schemes,core = U["digits_for"](subject,active,comp,at)
    if core:
        return None,{"status":"requires_double_color_return","core":core[0]}
    arcs,coupled = U["collect"](subject,free,active,comp,receivers)
    receiving = {v:{i for i,r in enumerate(receivers) if v in r} for v in free}
    assert not arcs[z] and receiving[z]==set(port)
    h,reflect = U["slope_heights"](arcs,coupled,receiving)
    special = {u for _,_,a,b in reflect.values() for u in (a,b)}
    selected = {u:rows for u,rows in subject.items() if u not in special}
    bases = D["centers_at_receivers"](receivers,free)
    q0 = G["distinct_anchor"]((z,),free)
    raw = {}
    for i,row in enumerate(receivers):
        normal_lines = {v:(a,b,-h[v][i]) for v in row for a,b,_ in (free[v],)}
        raw[i] = G["center_spaces"]([row],normal_lines)[0][0]
    target = U["targets"](bases,reflect,{pair:bases[pair[0]] for pair in reflect})
    axis,n = direction_for(free,z)

    def generic(points):
        return len(set(points.values()))==len(points) and all(
            frozenset(trio)==coincident or G["signed_area"](*(points[i] for i in trio))
            for trio in combinations(points,3))

    def ok(points):
        return (generic(points) and D["open_contact_intervals"](selected,comp,points,free)
                and all(dot(free[v],points[a])
                        for (a,b),(x,y,_,_) in reflect.items() for v in (x,y)))

    for step in count(1):
        t = F(1,2**step)
        seed = {i:plus(p,scaled(t,raw[i])) for i,p in bases.items()}
        rest = {i:p for i,p in blend(seed,target,t*t).items() if i not in port}
        if not generic(rest) or any(not dot(free[z],p) for p in rest.values()):
            continue
        for j in count():
            q = plus(q0,scaled(t*F(j,j+1),axis[:2]))
            if generic(rest|{-1:q}) and all(v==z or dot(line,q) for v,line in free.items()):
                break
        slopes = {}
        for i in set(port)-set(tied):
            e,f = (difference(rest[port[i][j][1]],q) for j in (0,1))
            coefficients = [difference(axis[:2],scaled(dot(axis,g)/dot(n,g),n[:2])) for g in (e,f)]
            point,_ = L["solve"](coefficients,[F(-1),F(1)],2)
            assert point is not None
            slopes[i] = point
        centers = place_on_both_sides(q,rest,port,tied,slopes,t,free[z],axis,ok,schemes)
        if centers is not None:
            if coincident is not None:
                side = max(tied)
                alternate = centers|{side:difference(scaled(2,q),centers[side])}
                if not ok(alternate):
                    continue
            break

    if coincident is not None:
        near_groups = sorted(tied)
        far, = set(tied.values())
        types = [tuple(sorted(schemes[tuple(sorted((i,far)))])) for i in near_groups]
        members = sorted(v for group in types for v in group)
        anchors = {tuple(sorted((u,v))):comp[u,k]
                   for u in members for k,w in enumerate(subject[u]) for v in w if v in members}
        near = [[e for e,i in anchors.items() if i==j] for j in near_groups]
        far_edges = [e for e,i in anchors.items() if i==far]
        ends = [tuple(port[i][side][0] for side in (0,1)) for i in near_groups]
        core = K["common_guide_core"](types,near,far_edges,ends)
        along = difference(centers[far],q)
        j = 0 if along[0] else 1
        refusals = []
        for orientation,trial in (("same",centers),("opposite",alternate)):
            abscissa = {i:(trial[i][j]-q[j])/along[j] for i in coincident}
            positions = {e:abscissa[i] for e,i in anchors.items()}
            R,S_rows,P,dim = L["line_constraints"](members,positions,*profile[z])
            vectors,certificate = L["signed_peel"](R,S_rows,P,dim)
            if "stages" in certificate:
                assert core is None
                centers = trial
                break
            refusals.append({"relative_side":orientation,"anchors":positions_serializable(positions),
                             **certificate})
        else:
            assert core is not None
            return None,{"status":"localization_rejected","common_guide_core":core,"tested":refusals}
        certificate = {"relative_side":orientation,**certificate}
        def rewrite(t):
            data = L["coefficients"](vectors,t)
            lines = {}
            for i,v in enumerate(members):
                m,b = data[2*i:2*i+2]
                lines[v] = through(plus(q,scaled(b,axis[:2])),
                                   plus(plus(q,along),scaled(m+b,axis[:2])))
            return lines
        kind = "shared_guide_signed"
    else:
        def rewrite(t):
            out = {}
            for i,j in tied.items():
                pair = tuple(sorted((i,j)))
                p0,p1 = (centers[v] for v in pair)
                along = difference(p1,p0)
                upward = (-along[1],along[0])
                beta = dot(n,upward)/dot(n,along)
                tau = -dot(free[z],p0)/dot(n,along)
                direction = dot(axis,plus(upward,scaled(-beta,along)))
                values = {u:tuple(sum(t**k*row[b] for k,row in digits.items()) for b in (0,1))
                          for u,digits in schemes[pair].items()}
                low,high = (port[i][side][0] for side in (0,1))
                a,b = ((1-tau)*values[u][0]+tau*values[u][1] for u in (low,high))
                sign = 1 if direction*(b-a)>0 else -1
                center = sign*(a+b)/2
                for u,(h,j) in values.items():
                    out[u] = through(plus(p0,scaled(sign*h-center,upward)),
                                     plus(p1,scaled(sign*j-center,upward)))
            return out
        certificate = {}
        kind = ("independent_guides","one_tied_group","two_distinct_tied_guides")[len(tied)]

    drawing = U["draw_bundles"](profile,free,active,schemes,centers,reflect,rewrite=rewrite)
    assert all(drawing[u]==row for u,row in free.items())
    return drawing,{"method":kind,"centers":centers,"reference":q,**certificate}


def positions_serializable(positions):
    return [[a,b,x] for (a,b),x in sorted(positions.items())]


def place_on_both_sides(q,rest,ports,tied,slopes,scale,z_line,axis,check,schemes):
    # Try rational stencils at the current scale; later dyadic scales make
    # every prescribed transverse crossing and virtual interval strict.
    finish = dict(rest)
    for i,j in sorted(tied.items()):
        limit = difference(rest[j],q)
        pair = tuple(sorted((i,j)))
        low,high = (ports[i][l][0] for l in (0,1))
        d0,d1 = first_digit(schemes[pair],low,high)
        for k in range(1,4*len(rest)**2+16):
            p = plus(q,scaled(scale*F(k,k+1),limit))
            cand = finish|{i:p}
            a,b = (cand[v] for v in pair)
            tau = -dot(z_line,a)/(dot(z_line,b)-dot(z_line,a))
            allowed_triple = {i,j}|{v for v in tied if v!=i and tied[v]==j and v in finish}
            forbidden = any(not G["signed_area"](p,finish[a],finish[b])
                            for a,b in combinations(finish,2) if {i,a,b}!=allowed_triple)
            if len(set(cand.values()))==len(cand) and not forbidden and (1-tau)*d0+tau*d1:
                finish = cand
                break
        else:
            return None
    for i,d in sorted(slopes.items()):
        for k in range(1,4*len(finish)**2+16):
            p = plus(plus(q,scaled(scale,d)),scaled(scale*scale,(k,k*k)))
            if any(G["signed_area"](p,*r)==0 for r in combinations(finish.values(),2)):
                continue
            receivers = [rest[ports[i][side][1]] for side in (0,1)]
            eval_p = dot(z_line,p)
            evals = [dot(z_line,v) for v in receivers]
            if eval_p in evals:
                continue
            hits = [plus(p,scaled(-eval_p/(value-eval_p),difference(v,p)))
                    for v,value in zip(receivers,evals,strict=True)]
            if dot(axis,hits[0])<dot(axis,q)<dot(axis,hits[1]):
                finish[i] = p
                break
        else:
            return None
    return finish if check(finish) else None


def profile_with_cycle(cycle,paths,free):
    rows = {}
    for i,u in enumerate(cycle):
        rows.setdefault(u,[]).append((cycle[i-1],cycle[(i+1)%len(cycle)]))
    for path in paths:
        for i,u in enumerate(path):
            rows.setdefault(u,[]).append(path[max(0,i-1):i]+path[i+1:i+2])
    result = {v:(tuple(u for block in row for u in block),) if v in free else tuple(row)
              for v,row in sorted(rows.items())}
    for u,blocks in result.items():
        neighbors = [u for row in blocks for u in row]
        assert len(neighbors)==len(set(neighbors))
        assert all(sum(u in b for b in result[v])==1 for v in neighbors)
    return result


def replay():
    result = {}
    cases = {
        "independent_guides":("ZAXBZDYC",("FA","GB","HD","IC","JX","KY"),"FGHIJKZ"),
        "one_tied_group":("ZAXBZDYC",("AB","HD","IC","JX","KY"),"HIJKZ"),
        "two_distinct_tied_guides":("ZAXBZDYC",("AB","DC","JX","KY"),"JKZ"),
        "shared_guide_signed":("ZABZDC",("BPACQD","FP","GQ"),"FGZ"),
        "shared_guide_opposite_required":("ZABZDC",("ADPBC","FP"),"FZ"),
        "shared_guide_obstructed":("ZABZDC",("ACBD",),"Z"),
    }
    for name,(word,paths,receivers) in cases.items():
        profile = profile_with_cycle(tuple(word),list(map(tuple,paths)),set(receivers)-{"Z"})
        free = G["parabola_lines"](sorted(receivers))
        drawn,note = resolve_cycle(profile,free,"Z")
        if name.endswith("obstructed"):
            assert drawn is None and note["status"]=="localization_rejected"
            result[name] = {"profile":profile,**note}
        else:
            expected = "shared_guide_signed" if name.startswith("shared_guide_") else name
            assert drawn is not None and note["method"]==expected,(name,note)
            if name.endswith("required"):
                assert note["relative_side"]=="opposite"
            result[name] = {"profile":profile,"free":free,"lines":drawn,**note,**G["literal"](profile,drawn)}
    return {"cases":result,"literal_pairs":sum(row.get("literal_pairs",0) for row in result.values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

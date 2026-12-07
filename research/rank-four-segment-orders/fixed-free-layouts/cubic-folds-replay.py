"""Construct fixed-free layouts when all folded supports have three contacts."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, count
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
U = runpy.run_path(str(HERE/"unfolded-fixed-free.py"))
G,D = U["G"],U["D"]
dot,meeting,through,plus,scaled,blend = (U[v] for v in
    ("dot","meeting","through","plus","scaled","blend"))


def relax_cubic_folds(profile,folds):
    if any(sorted(map(len,profile[u]))!=[1,2] for u in folds):
        return None
    return profile|{u:(tuple(v for row in profile[u] for v in row),) for u in folds}


def describe_folds(profile):
    active,initial,_,_ = G["block_components"](profile)
    folds = [u for u in active if initial[u,0]==initial[u,1]]
    subject = relax_cubic_folds(profile,folds)
    assert subject is not None
    active,groups,at,receivers = G["block_components"](subject)
    simple = {}
    crossed = defaultdict(dict)
    for z in folds:
        single,other = sorted(profile[z],key=len)
        p, = single
        marks = (p,*other)
        ports = {groups[at[v,z]] if v in active else None:v for v in marks}
        if p in active:
            own = groups[at[p,z]]
            same = [v for v in other if v in active and groups[at[v,z]]==own]
            if same:
                q, = same
                r, = set(other)-{q}
                simple[z] = (own,p,q,r)
                continue
        assert len(ports)==3
        crossed[initial[z,0]][z] = (p,ports)
    crossed = [ports for ports in crossed.values()]
    assert all(len(mates)==2 for mates in crossed)
    return subject,active,groups,at,receivers,folds,simple,crossed


def direction_for(lines,receiver):
    a,b,_ = lines[receiver]
    return (b,-a,0),(a,b,0)


def difference(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))


def projection_velocity(axis, normal, guide, velocity):
    return dot(axis,velocity)-dot(normal,velocity)*dot(axis,guide)/dot(normal,guide)


def adjust_crossed(displacements, bases, crossed, free, contacts):
    for records in crossed:
        (z,(p,first)),(w,(q,second)) = sorted(records.items())
        assert first.keys()==second.keys()
        a, = (i for i,v in first.items() if v==p)
        c, = (i for i,v in second.items() if v==q)
        b, = set(first)-{a,c}
        assert a!=c
        origin = meeting(free,z,w)
        candidates = {}
        for i in set(first)-{None}:
            axes = [direction_for(free,v) for v in (z,w)]
            receivers = [first[i],second[i]]
            outward = [difference(bases[next(j for j in contacts[v] if j!=i)],origin) for v in receivers]
            for k in count(0):
                raw = (F(1),F(k))
                projected = [projection_velocity(axis,n,g,raw) for (axis,n),g in zip(axes,outward,strict=True)]
                if all(projected):
                    candidates[i] = raw,projected
                    break

        def assign(i,value,coordinate):
            raw,projections = candidates[i]
            displacements[i] = scaled(value/projections[coordinate],raw)
            return value*projections[1-coordinate]/projections[coordinate]

        if b is not None:
            displacements[b] = (F(0),F(0))
        if a is None:
            target = assign(b,F(1),0)
            slope = candidates[c][1]
            assign(c,1+abs(target*slope[0]/slope[1]),0)
        elif c is None:
            target = assign(b,F(1),1)
            slope = candidates[a][1]
            assign(a,1+abs(target*slope[1]/slope[0]),1)
        else:
            target = assign(a,F(-1),0)
            slope = candidates[c][1]
            assign(c,1+abs(target*slope[0]/slope[1]),0)


def draw_clean_cubic_folds(profile, free):
    subject,active,comp,at,receivers,folds,simple,crossed = describe_folds(profile)
    contacts = {v:tuple(comp[v,i] for i in (0,1)) for v in active}
    schemes,core = U["digits_for"](subject,active,comp,at)
    if core:
        return None,{"core":core[0]}
    arcs,coupled = U["collect"](subject,free,active,comp,receivers)
    groups = {v:{i for i,row in enumerate(receivers) if v in row} for v in free}
    assert all(not arcs[z] for z in folds)
    heights,reflected = U["slope_heights"](arcs,coupled,groups)
    special = {v for _,_,a,b in reflected.values() for v in (a,b)}
    selected = {v:row for v,row in subject.items() if v not in special}
    bases = D["centers_at_receivers"](receivers,free)
    displacements = {}
    for i,recs in enumerate(receivers):
        normal_lines = {v:(a,b,-heights[v][i]) for v in recs for a,b,_ in (free[v],)}
        displacements[i] = G["center_spaces"]([recs],normal_lines)[0][0]
    adjust_crossed(displacements,bases,crossed,free,contacts)
    target = U["targets"](bases,reflected,{pair:bases[pair[0]] for pair in reflected})
    individual = {group:z for z,(group,_,_,_) in simple.items()}

    def projection(v,z,centers):
        axis,_ = direction_for(free,z)
        row = free[v] if v in free else through(*(centers[i] for i in contacts[v]))
        a,b,_ = row
        c,d,_ = free[z]
        if a*d==b*c:
            return None
        return dot(axis,meeting({v:row,z:free[z]},v,z))

    def virtual(centers):
        return (U["centers_generic"](centers)
                and D["open_contact_intervals"](selected,comp,centers,free)
                and all(dot(free[v],centers[a]) for (a,_),(x,y,_,_) in reflected.items() for v in (x,y)))

    for power in count(1):
        t = F(1,2**power)
        raw = {i:plus(p,scaled(t,displacements[i])) for i,p in bases.items()}
        positions = {i:p for i,p in blend(raw,target,t*t).items() if i not in individual}
        if not U["centers_generic"](positions):
            continue
        if any(sum(dot(free[z],p)==0 for p in positions.values())>=2 for z in simple):
            continue
        for i,z in sorted(individual.items()):
            axis,_ = direction_for(free,z)
            for j in count():
                pin = plus(bases[i],scaled(t*F(j,j+1),axis[:2]))
                proposal = positions|{i:pin}
                if all(z==v or dot(row,pin) for v,row in free.items()) and U["centers_generic"](proposal):
                    positions[i] = pin
                    break
        if not virtual(positions):
            continue
        if not all(fold_has_order(z,profile,lambda v:projection(v,z,positions))
                   for records in crossed for z in records):
            continue
        aims = {}
        for z,(i,p,q,r) in simple.items():
            axis,_ = direction_for(free,z)
            outer = projection(r,z,positions)
            center = dot(axis,positions[i])
            if outer is None or outer==center:
                break
            aims[z] = 1 if outer>center else -1
        else:
            break

    shifts,signs,secondary,kinds = {},{},[],{}
    for z,(i,p,q,r) in simple.items():
        axis,normal = direction_for(free,z)
        own = positions[i]
        j,k = (next(w for w in contacts[v] if w!=i) for v in (p,q))
        if j!=k:
            guide_j,guide_k = (difference(positions[w],own) for w in (j,k))
            lead = (projection_velocity(axis,normal,guide_j,normal[:2])
                    -projection_velocity(axis,normal,guide_k,normal[:2]))
            assert lead
            shifts[i] = -1 if lead*aims[z]>0 else 1
            kinds[z] = "distinct_guides"
            continue
        pair = tuple(sorted((i,j)))
        end = pair.index(i)
        lead = first_digit(schemes[pair],p,q)
        along = difference(positions[pair[1]],positions[pair[0]])
        upward = (-along[1],along[0])
        motion = plus(upward,scaled(-dot(normal,upward)/dot(normal,along),along))
        projected = dot(axis,motion)
        if lead[end]:
            signs.setdefault(pair,[1,1])[end] = -1 if aims[z]*projected*lead[end]>0 else 1
            shifts[i] = 1
        else:
            secondary.append((pair,end,z,lead[1-end]*projected,j))
        kinds[z] = "one_guide"
    for pair,end,z,lead,j in secondary:
        lead *= signs.get(pair,[1,1])[1-end]
        lead /= -dot(free[z],positions[j])
        shifts[pair[end]] = -1 if lead*aims[z]>0 else 1

    for power in count(1):
        t = F(1,2**power)
        moved = positions|{i:plus(positions[i],scaled(sign*t,direction_for(free,individual[i])[1][:2]))
                          for i,sign in shifts.items()}
        if not virtual(moved):
            continue
        if not all(fold_has_order(z,profile,lambda v:projection(v,z,moved))
                   for records in crossed for z in records):
            continue
        if not all(fold_has_order(z,profile,lambda v:projection(v,z,moved))
                   for z in simple if kinds[z]=="distinct_guides"):
            continue
        if not all(fold_has_order_with_digits(z,record,aims[z],moved,contacts,free,schemes,signs,projection)
                   for z,record in simple.items() if kinds[z]=="one_guide"):
            continue
        break
    drawn = U["draw_bundles"](profile,free,active,schemes,moved,reflected,signs)
    return drawn,{"simple":kinds,"crossed_pairs":len(crossed),
                  "fold_marks":{z:{v:meeting(drawn,v,z) for row in profile[z] for v in row}
                                for z in folds}}


def first_digit(scheme,p,q):
    first = next(i for i in sorted(scheme[p].keys()|scheme[q].keys())
                 if scheme[p].get(i,(0,0))!=scheme[q].get(i,(0,0)))
    return difference(scheme[p].get(first,(0,0)),scheme[q].get(first,(0,0)))


def fold_has_order(z,profile,projection):
    single,heavy = sorted(profile[z],key=len)
    p, = single
    a,b,c = map(projection,(p,*heavy))
    return None not in (a,b,c) and (a<min(b,c) or a>max(b,c))


def fold_has_order_with_digits(z,record,aim,points,contacts,free,schemes,signs,projection):
    i,p,q,r = record
    pair = tuple(sorted(contacts[p]))
    p0,p1 = (points[j] for j in pair)
    axis,normal = direction_for(free,z)
    along = difference(p1,p0)
    upward = (-along[1],along[0])
    L,B = dot(normal,along),dot(normal,upward)
    t = -dot(free[z],p0)/L
    a,b = (c*s for c,s in zip(first_digit(schemes[pair],p,q),signs.get(pair,(1,1)),strict=True))
    lead = ((1-t)*a+t*b)*dot(axis,plus(upward,scaled(-B/L,along)))
    common = projection(p,z,points)
    outer = projection(r,z,points)
    return aim*lead<0 and None not in (common,outer) and aim*(outer-common)>0


def fixture(words,folds,guides):
    ordinary = {v for w in words for v in w.split()}-set(folds)
    free = set(guides)
    source = list(words)
    for v in sorted(ordinary-free):
        degree = sum(w.split().count(v) for w in words)
        if degree==1:
            a,b = f"F{v}",f"G{v}"
            source.append(f"{a} {v} {b}")
            free.update((a,b))
    profile = D["profile_from_paths"]([tuple(w.split()) for w in source],free)
    return profile,G["parabola_lines"](sorted(free|set(folds)))


def replay():
    sources = {
        "uncrossed_same_path":(["Z P A Q Z R T W C D E W"],"ZW",""),
        "crossed_all_private":(["Z P A Q W R T Z C D E W","P Q","C E"],"ZW",""),
        "crossed_fixed_a":(["Z W R T Z C D E W"],"ZW",""),
        "crossed_fixed_b":(["Z P A Q W Z C D E W"],"ZW",""),
        "crossed_fixed_c":(["Z P A Q W R T Z W"],"ZW",""),
        "separate_paths_primary":(["Z P A Q Z R","W Q B P W S"],"ZW",""),
        "separate_paths_secondary":(["Z P Q Z R","W Q B P W S"],"ZW",""),
    }
    rows = {}
    for name,(words,folds,guides) in sources.items():
        profile,free = fixture(words,folds,guides)
        decision = U["recognize"](profile,relax_cubic_folds)
        assert decision["realizable"] and not decision["return_stack"]
        drawn,info = draw_clean_cubic_folds(profile,free)
        assert drawn is not None,(name,info)
        assert all(drawn[u]==line for u,line in free.items())
        rows[name] = {"profile":profile,"fixed":free,"lines":drawn,**info,**G["literal"](profile,drawn)}
    return {"cases":rows,"literal_pairs":sum(r["literal_pairs"] for r in rows.values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

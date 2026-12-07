"""Place the central contacts at a four-contact fold on a private path."""

from fractions import Fraction as F
from itertools import count
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
S = runpy.run_path(str(HERE/"cubic-folds-replay.py"))
U,G,D = (S[z] for z in ("U","G","D"))
dot,meeting,through,plus,scaled,blend = (U[v] for v in
    ("dot","meeting","through","plus","scaled","blend"))
difference,direction_for,projection_velocity,first_digit = (S[v] for v in
    ("difference","direction_for","projection_velocity","first_digit"))


def endpoint_height_setup(outer, bases, contacts, free, z, mid, profile, receiving, arcs,
                          coupled, heights, reflected):
    base_positions = [meeting(free,z,v) if group is None else bases[group]
                      for group,v in outer]
    if base_positions[0]!=base_positions[1]:
        return base_positions,None,[]
    corner = base_positions[0]
    players = {group for group,_ in outer if group is not None}
    x, = {v for v in free if v!=z and dot(free[v],corner)==0}
    observer_groups = {contacts[v][1-i] for v in contacts for i in (0,1)
                       if contacts[v][i]==mid and x in profile[v][1-i]}
    if observer_groups:
        orders = heights[x]
        factor = {i:-1 if i in players else 1 for i in receiving[x]}
        unplaced = set(factor)
        cursor = []
        while unplaced:
            blocked = {b for a,b in arcs[x] if a in unplaced and b in unplaced and factor[a]==factor[b]}
            ready = sorted(unplaced-blocked)
            assert ready
            cursor.extend(ready)
            unplaced.difference_update(ready)
        orders.update({u:i*factor[u] for i,u in enumerate(cursor,1)})
    elif len(players)==2:
        a,b = sorted(players)
        if heights[x][a]==heights[x][b]:
            for k in count(2):
                edited = heights[x]|{b:heights[x][b]+F(1,2**k)}
                if all(edited.values()) and U["C"]["allowed"](edited,arcs[x]):
                    heights[x] = edited
                    break
    assert U["fits_heights"](heights,arcs,coupled,
                            {v for _,_,a,b in reflected.values() for v in (a,b)})
    used = {F(0),*(heights[x][u] for u in players)}
    for u,v in outer:
        if u is None:
            continue
        other = next(i for i in contacts[v] if i!=u)
        guide = difference(bases[other],corner)
        nx = (*free[x][:2],0)
        nz = (*free[z][:2],0)
        if dot(nx,guide):
            target = next(-k for k in count(1) if -k not in used)
            used.add(target)
            heights[z][u] = (heights[x][u]-target)*dot(nz,guide)/dot(nx,guide)
    return base_positions,x,sorted(observer_groups)


def resolve_path(profile,free,z):
    active,old,_,_ = G["block_components"](profile)
    assert [u for u in active if old[u,0]==old[u,1]]==[z]
    assert len(profile[z][0])==len(profile[z][1])==2
    subject = profile|{z:(profile[z][0]+profile[z][1],)}
    active,comp,at,receivers = G["block_components"](subject)
    contacts = {v:tuple(comp[v,i] for i in (0,1)) for v in active}
    mark_groups = [{u:comp[at[u,z]] if u in contacts else None for u in row} for row in profile[z]]
    mid, = (set(mark_groups[0].values())&set(mark_groups[1].values()))-{None}
    p,q = (next(v for v,g in row.items() if g==mid) for row in mark_groups)
    outer = [next((g,v) for v,g in row.items() if g!=mid) for row in mark_groups]
    assert receivers[mid]==(z,)
    scheme,core = U["digits_for"](subject,active,comp,at)
    if core:
        return None,{"scope":"bundle_return","core":core[0]}
    arcs,coupled = U["collect"](subject,free,active,comp,receivers)
    assert not arcs[z]
    rec = {v:{i for i,row in enumerate(receivers) if v in row} for v in free}
    heights,reflected = U["slope_heights"](arcs,coupled,rec)
    special = {v for _,_,x,y in reflected.values() for v in (x,y)}
    selected = {v:row for v,row in subject.items() if v not in special}
    bases = D["centers_at_receivers"](receivers,free)
    base_ports,collision,observers = endpoint_height_setup(
        outer,bases,contacts,free,z,mid,profile,rec,arcs,coupled,heights,reflected)
    displacement = {}
    for i,row in enumerate(receivers):
        lines = {v:(a,b,-heights[v][i]) for v in row for a,b,_ in (free[v],)}
        displacement[i] = G["center_spaces"]([row],lines)[0][0]
    target = U["targets"](bases,reflected,{pair:bases[pair[0]] for pair in reflected})
    axis,normal = direction_for(free,z)

    def cross(v,positions):
        row = free[v] if v in free else through(*(positions[i] for i in contacts[v]))
        if row[0]*free[z][1]==row[1]*free[z][0]:
            return None
        return meeting({v:row,z:free[z]},v,z)

    def virtual(positions):
        return (U["centers_generic"](positions)
                and D["open_contact_intervals"](selected,comp,positions,free)
                and all(dot(free[v],positions[a]) for (a,_),(x,y,_,_) in reflected.items() for v in (x,y)))

    for precision in count(1):
        t = F(1,2**precision)
        trial = {i:plus(bases[i],scaled(t,d)) for i,d in displacement.items()}
        others = {i:v for i,v in blend(trial,target,t*t).items() if i!=mid}
        if not U["centers_generic"](others) or any(not dot(free[z],v) for v in others.values()):
            continue
        bounds = [cross(v,others) for _,v in outer]
        if None in bounds or bounds[0]==bounds[1]:
            continue
        if observers and not all(dot(free[collision],b)<=0 for b in bounds):
            continue
        for j in range(1,4*len(bases)**2+4*len(free)+25):
            s = F(1,4)+F(j,2*(j+1))
            limiting = plus(scaled(1-s,base_ports[0]),scaled(s,base_ports[1]))
            if collision is None and any(v!=z and not dot(line,limiting) for v,line in free.items()):
                continue
            pin = plus(scaled(1-s,bounds[0]),scaled(s,bounds[1]))
            proposed = others|{mid:pin}
            if (virtual(proposed) and all(v==z or dot(line,pin) for v,line in free.items())):
                break
        else:
            continue
        break

    other_p,other_q = (next(i for i in contacts[v] if i!=mid) for v in (p,q))
    direction = 1 if dot(axis,bounds[0])<dot(axis,bounds[1]) else -1
    signs = {}
    for depth in count(3):
        t = F(1,2**depth)
        accepted = None
        for sign in (-1,1):
            trial = proposed|{mid:plus(pin,scaled(sign*t,normal[:2]))}
            if not virtual(trial):
                continue
            x,y = (cross(v,trial) for v in (p,q))
            if x is None or y is None or not (
                direction*dot(axis,difference(x,bounds[0]))>0 and
                direction*dot(axis,difference(bounds[1],y))>0):
                continue
            if other_p!=other_q:
                if direction*dot(axis,difference(y,x))<=0:
                    continue
            else:
                pair = tuple(sorted((mid,other_p)))
                d0,d1 = first_digit(scheme[pair],p,q)
                origin = trial[pair[0]]
                run = difference(trial[pair[1]],origin)
                up = (-run[1],run[0])
                L,B = dot(normal,run),dot(normal,up)
                tau = -dot(free[z],origin)/L
                factor = ((1-tau)*d0+tau*d1)*dot(axis,plus(up,scaled(-B/L,run)))
                if not factor:
                    continue
                sign_bundle = -1 if direction*factor>0 else 1
                signs[pair] = (sign_bundle,sign_bundle)
            accepted = trial
            break
        if accepted is not None:
            break
    drawn = U["draw_bundles"](profile,free,active,scheme,accepted,reflected,signs)
    return drawn,{"coincident_outer_limit":collision,"observer_groups":observers,"centers":accepted,
                  "middle_guide":"one" if other_p==other_q else "two",
                  "marks":{v:meeting(drawn,v,z) for v in profile[z][0]+profile[z][1]}}


def replay():
    sc = {
      "distinct_outer_limits":(("R Z A B Z S","F A","G B","H R I","J S K"),"FGHIJK"),
      "two_fixed_outer_marks":(("X Z A C B Z Y","A B","F C"),"FXY"),
      "coincident_with_observers":(("X R Z A B Z S X","X A R","X B S"),"X"),
      "fixed_and_moving_with_observers":(("X Z A B Z S X","X A S","X B"),"X"),
      "two_reciprocals_no_observers":(("X U R Z A B Z S V X","X R J U V K S X",
                                      "F A","G B","H J","I K"),"FGHIX"),
    }
    rows = {}
    for name,(words,tag) in sc.items():
        profile = D["profile_from_paths"]([tuple(w.split()) for w in words],set(tag))
        free = G["parabola_lines"](sorted(tag+"Z"))
        drawn,info = resolve_path(profile,free,"Z")
        assert drawn is not None,(name,info)
        assert all(drawn[v]==line for v,line in free.items())
        rows[name] = {"profile":profile,"fixed":free,"lines":drawn,**info,**G["literal"](profile,drawn)}
    return {"cases":rows,"literal_pairs":sum(v["literal_pairs"] for v in rows.values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

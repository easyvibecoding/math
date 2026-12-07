"""Exact replay of the two-line deletion and return for one block cycle."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, count, product
from pathlib import Path
import json
import runpy

CIRCLE = runpy.run_path(str(Path(__file__).with_name("circular-offset-replay.py")))
G = CIRCLE["LAYOUT"]
meet, through = G["meeting"], G["through"]


def dot(a, b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def sign(value):
    return (value > 0) - (value < 0)


def determinant(a, b):
    return a[0]*b[1] - a[1]*b[0]


def minus(a, b):
    return (a[0]-b[0], a[1]-b[1])


def move(p, v, t):
    return (p[0]+t*v[0], p[1]+t*v[1])


def foot(line):
    a,b,c = line
    return move((F(0),F(0)),(a,b),-c/(a*a+b*b))


def tangent(line):
    return (-line[1],line[0])


def mark_parameters(profile, lines, u):
    d = tangent(lines[u])
    return [[dot(d,meet(lines,u,v)) for v in block] for block in profile[u]]


def outside(profile, lines, poles, include_foot=False):
    x,y = poles
    if not determinant(lines[x],lines[y]):
        # At the limiting analytic layout the two tangent lines can be
        # parallel. Distinct parallel lines are interior to this condition.
        a,b,c = lines[x]
        d,e,f = lines[y]
        return a*f!=c*d or b*f!=c*e
    q = meet(lines,x,y)
    for u in poles:
        d = tangent(lines[u])
        marks = sum(mark_parameters(profile,lines,u),[])
        if include_foot:
            marks.append(dot(d,foot(lines[u])))
        sides = {sign(z-dot(d,q)) for z in marks}
        if sides not in ({1},{-1}):
            return False
    return True


def profile_of_word(word):
    blocks = defaultdict(list)
    for i,u in enumerate(word):
        blocks[u].append((word[i-1],word[(i+1)%len(word)]))
    assert all(u not in (neighbors:=sum(rows,())) and
               len(neighbors)==len(set(neighbors)) for u,rows in blocks.items())
    return {u:tuple(rows)+((),)*(2-len(rows)) for u,rows in sorted(blocks.items())}


def matching_layout(profile, pairs, repair_every_middle=False):
    """Realize unmarked crossing probes with distinct one-occurrence poles."""
    slots,N = CIRCLE["positions"](profile)
    by_index = {i:slot for slot,i in slots.items()}
    used = [u for pair in pairs for u in pair]
    assert len(used)==len(set(used))
    ends = {}
    for u in used:
        h, = (slot for slot in slots if slot[0]==u)
        ends[u] = h[1]
    for x,y in pairs:
        assert y not in profile[x][ends[x]]

    retained_pairs, near = [], {}
    for x,y in pairs:
        ix,iy = slots[x,ends[x]],slots[y,ends[y]]
        distance = min((iy-ix)%N,(ix-iy)%N)
        if distance==2:
            step = 1 if (iy-ix)%N==2 else -1
            middle,_ = by_index[(ix+step)%N]
            if repair_every_middle or sum(bool(r) for r in profile[middle])==2:
                near[x,y] = middle
                continue
        retained_pairs.append((x,y))

    removed = {u for pair in near for u in pair}
    middles = set(near.values())
    assert not removed.intersection(middles)
    rest = {u:[tuple(v for v in row if v not in removed) for row in rows]
            for u,rows in profile.items() if u not in removed}
    receivers, center = {}, {}
    for pair,m in near.items():
        for u in pair:
            center[u] = m
            v = next((v for v in profile[u][ends[u]] if v!=m),None)
            receivers[u] = None if v is None else (v,next(j for j,r in enumerate(profile[v]) if u in r))

    temporary = set()
    for receiver in receivers.values():
        if receiver is None or receiver[0] in removed:
            continue
        u,j = receiver
        v = max(profile.keys()|rest.keys())+1
        rest[u][j] += (v,)
        rest[v] = [(u,),()]
        temporary.add(v)
    missing = {m for m in middles if not any(rest[m])}
    rest = {u:tuple(rows) for u,rows in rest.items() if u not in missing}

    def checks(lines):
        return (all(outside(rest,lines,pair,include_foot=True) for pair in retained_pairs)
                and all(lines[m][2]<0 for m in sorted(middles-missing) if m in lines)
                and all(dot(lines[center[u]],(*foot(lines[v]),1))<0
                        for u,r in receivers.items() if r is not None
                        for v,_ in (r,) if v not in removed and center[u] not in missing))

    lines = CIRCLE["circular_layout"](rest,checks)[0] if rest else {}
    lines = {u:l for u,l in lines.items() if u not in temporary}
    for m in sorted(missing):
        offset = max((foot(line)[0] for line in lines.values()),default=F(0))+2
        lines[m] = G["regular_near"]((F(1),F(0),-max(F(2),offset)),lines,
            lambda row: row[2]<0 and all(dot(row,(*foot(l),1))<0 for l in lines.values()))

    # Choose all returns before drawing any removed pole. If a mark
    # joins two removed poles, the two pencils share its single pin.
    pin, occupied = {}, set()
    for u,r in receivers.items():
        if u in pin:
            continue
        m = center[u]
        v,j = r if r is not None else (None,None)
        if v is None or v in removed:
            if v is not None:
                assert receivers[v] is not None and receivers[v][0]==u
            for k in count(1):
                p = (F(1,2**k),F(1,2**(2*k)))
                if (p not in occupied and all(dot(l,(*p,1)) for l in lines.values())
                        and all(dot(lines[c],(*p,1))<0 for c in middles)):
                    break
            if v is not None:
                pin[v] = p
        else:
            o,d = foot(lines[v]),tangent(lines[v])
            partner = next((b if a==v else a for a,b in retained_pairs if v in (a,b)),None)
            for k in count(1):
                p = move(o,d,F(1 if j==1 else -1,2**k))
                if (p not in occupied and dot(lines[m],(*p,1))<0
                        and all(dot(l,(*p,1)) for z,l in lines.items() if z!=v)
                        and (partner is None or
                             dot(d,minus(p,meet(lines,v,partner)))*
                             dot(d,minus(o,meet(lines,v,partner)))>0)):
                    break
        occupied.add(p)
        pin[u] = p

    for (x,y),middle in near.items():
        m = lines[middle]
        p,q = pin[x],pin[y]
        d = tangent(m)
        old = [dot(d,meet(lines,middle,v)) for row in profile[middle]
               for v in row if v not in (x,y) and v in lines]
        old += [dot(d,pin[u]) for u,r in receivers.items() if r is not None and r[0]==middle]
        base = point_at_parameter(m,max(old,default=F(0))+1)
        for k in count():
            pivot = move(base,d,k)
            left = through(p,pivot)
            if (determinant(minus(p,pivot),minus(q,pivot)) and G["generic"](lines|{x:left})
                    and all(dot(left,(*r,1)) for r in occupied if r!=p)):
                break
        for k in count(2):
            accepted = None
            for displacement in (F(1,2**k),F(-1,2**k)):
                second = move(pivot,d,displacement)
                if old and dot(d,second)<=max(old):
                    continue
                right = through(q,second)
                result = lines|{x:left,y:right}
                if (all(dot(right,(*r,1)) for r in occupied if r!=q)
                        and G["generic"](result) and G["orders_valid"](profile,result)
                        and dot(m,(*meet(result,x,y),1))>0):
                    accepted = result
                    break
            if accepted is not None:
                lines = accepted
                break
    assert G["generic"](lines) and G["orders_valid"](profile,lines)
    assert all(outside(profile,lines,pair) for pair in pairs)
    return lines, {"middle_returns":len(near),
                   "between_removed_poles":sum(r is not None and r[0] in removed
                                                for r in receivers.values())//2}


def two_pole_layout(profile, poles):
    lines, stats = matching_layout(profile,(poles,),repair_every_middle=True)
    return lines,"middle_return" if stats["middle_returns"] else "separated_slots"


def point_at_parameter(line, value):
    a,b,_ = line
    return move(foot(line),tangent(line),value/(a*a+b*b))


def anchor(profile, lines, u, pair_point, requested=None, avoid=()):
    rows = mark_parameters(profile,lines,u)
    d = tangent(lines[u])
    p = dot(d,pair_point)
    if len(rows)==1:
        rows.append([])
    a,b = rows
    direction = 1
    if a and b:
        if min(a)>max(b):
            a,b = b,a
            direction = -1
        assert max(a)<min(b)
    if requested is not None:
        if bool(a)!=bool(b):
            active = -1 if a else 1
            real = a or b
            if requested!=active:
                assert all(p<z for z in real) or all(p>z for z in real)
                direction = requested*sign(p-real[0])
                if direction<0:
                    a,b = b,a
        if direction*requested<0:
            a = a+[p]
        else:
            b = b+[p]
    if not a and not b:
        lo,hi = p-1,p+1
    elif not a:
        lo,hi = min(b)-1,min(b)
    elif not b:
        lo,hi = max(a),max(a)+1
    else:
        lo,hi = max(a),min(b)
    assert lo<hi
    forbidden = {p,*(dot(d,q) for q in avoid)}
    c = (lo+hi)/2
    while c in forbidden:
        c = (c+lo)/2
    frame = (point_at_parameter(lines[u],c),tuple(direction*z for z in d))
    if requested is not None:
        assert sense(frame,pair_point)==requested
    return frame


def sense(frame, p):
    return sign(dot(frame[1],minus(p,frame[0])))


def validate_anchors(profile, lines, frames):
    return all(sense(frame,meet(lines,u,v))==2*j-1
               for u,frame in frames.items() for j,row in enumerate(profile[u]) for v in row)


def glue(profile, fixed, local, fixed_frames, local_frames, poles):
    if len(poles)==2:
        x,y = poles
        old,new = meet(local,x,y),meet(fixed,x,y)
        e,f = (minus(local_frames[u][0],old) for u in poles)
        E,Fv = (minus(fixed_frames[u][0],new) for u in poles)
        D = determinant(e,f)
        assert D and determinant(E,Fv)
        for u in poles:
            assert sense(fixed_frames[u],new)==sense(local_frames[u],old)

        def transform(point):
            p = minus(point,old)
            w,z = determinant(p,f)/D,determinant(e,p)/D
            return move(move(new,E,w),Fv,z)
    elif poles:
        u, = poles
        old,e = local_frames[u]
        new,E = fixed_frames[u]
        f,Fv = (-e[1],e[0]),(-E[1],E[0])
        D = determinant(e,f)

        def transform(point):
            p = minus(point,old)
            return move(move(new,E,determinant(p,f)/D),Fv,determinant(e,p)/D)
    else:
        def transform(point):
            return point
    limits = fixed|{u:through(transform(foot(l)),transform(move(foot(l),tangent(l),1)))
                    for u,l in local.items() if u not in poles}
    placed = dict(fixed)
    for u,line in limits.items():
        if u in fixed:
            continue
        def check(l):
            proposal = limits|placed|{u:l}
            return (G["orders_valid"](profile,proposal) and validate_anchors(profile,proposal,fixed_frames))
        placed[u] = G["regular_near"](line,placed,check)
    assert {u:placed[u] for u in fixed}==fixed and G["generic"](placed)
    assert validate_anchors(profile,placed,fixed_frames)
    return placed


def controls():
    outside_word = (0,10,11,12,1,13,14,15)
    outside_profile = profile_of_word(outside_word)
    retained = {u:((),r[0]) if u in (0,1) else r for u,r in outside_profile.items()}
    poles = (0,1)
    fixed,_ = CIRCLE["circular_layout"](retained,lambda lines: outside(retained,lines,poles))
    X = meet(fixed,*poles)
    details = {}
    for name,word,keep_mark in (
        ("middle_repeats",(0,2,1,3,2,4,5),False),
        ("same_remote_receiver",(0,2,1,3),False),
        ("opposite_slots",(0,2,3,1,4,5),False),
        ("separated_slots",(0,2,3,1,4,2,5,6),False),
        ("boundary_mark_retained",(0,1,2,3,4,2,5),True),
        ("boundary_mark_retained_short",(0,1,2),True),
    ):
        full_leaf = profile_of_word(word)
        leaf = CIRCLE["forest"](full_leaf,[poles]) if keep_mark else full_leaf
        rows = retained|{u:row for u,row in leaf.items() if u not in poles}
        for u in poles:
            rows[u] = (full_leaf[u][0],retained[u][1])
        fixed_rows = retained|({u:((1-u,),retained[u][1]) for u in poles} if keep_mark else {})
        local,method = two_pole_layout(leaf,poles)
        Q = meet(local,*poles)
        tables = [(-1,-1)] if keep_mark else list(product((-1,1),repeat=2))
        for state in tables:
            frames = {u:anchor(fixed_rows,fixed,u,X,s) for u,s in zip(poles,state)}
            local_frames = {u:anchor(leaf,local,u,Q,s) for u,s in zip(poles,state)}
            result = glue(rows,fixed,local,frames,local_frames,poles)
            assert all(meet(result,u,v)==meet(fixed,u,v)
                       for u,v in combinations(fixed,2) if any(v in b for b in fixed_rows[u]))
            checked = CIRCLE["literal"](rows,result)
            details.setdefault(name,{"method":method,"per_state":checked,"states":[]})
            details[name]["states"].append(state)
    return details


def triangle_returns():
    solver = runpy.run_path(str(Path(__file__).parents[1]/"projective-chart"/"parity-replay.py"))
    details = {}
    for a,b in product(range(3),repeat=2):
        rows = {x:(tuple(y for y in range(3) if x!=y),(3,4)) for x in range(3)}
        rows[3] = ((4,a),tuple(x for x in range(3) if x!=a))
        rows[4] = ((3,b),tuple(x for x in range(3) if x!=b))
        if a==b:
            line_labels = [a]+[x for x in range(3) if x!=a]
            lines = dict(zip(line_labels,[(1,0,0),(0,1,0),(1,1,-1)],strict=True))
            lines |= {3:(F(2),F(1),F(2)),4:(F(17,8),F(1),F(15,8))}
            assert G["generic"](lines) and G["orders_valid"](rows,lines)
            details[f"{a},{b}"] = CIRCLE["literal"](rows,lines)
        else:
            comparisons,_ = solver["equations"](list(rows.values()))
            _,proof = solver["parity"](comparisons)
            assert proof and len(proof)==10
            shared = set(combinations(range(3),2))
            triangle = CIRCLE["forest"]({v:rows[v] for v in rows},
                                       set(combinations(rows,2))-shared)
            triangle = {v:r for v,r in triangle.items() if any(r)}
            complement = CIRCLE["forest"](rows,shared)
            checks = []
            for piece in (triangle,complement):
                lines,_ = CIRCLE["circular_layout"](piece)
                checks.append(CIRCLE["literal"](piece,lines))
            details[f"{a},{b}"] = {"parity_rows":proof,"separate_layouts":checks}
    return details


if __name__=="__main__":
    print(json.dumps({"two_poles":controls(),"triangle":triangle_returns()},indent=2,sort_keys=True))

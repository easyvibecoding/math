"""Construct rational layouts for a ring of block cycles with two-line cuts."""

from fractions import Fraction as F
from itertools import count
from pathlib import Path
import json
import runpy

I = runpy.run_path(str(Path(__file__).with_name("component-interfaces-replay.py")))
T, G, C = I["T"], I["G"], I["CIRCLE"]
dot, meet, det, through = T["dot"], T["meet"], T["determinant"], T["through"]
move, minus, foot, tangent = (T[key] for key in ("move","minus","foot","tangent"))
RADIUS = F(1,16)


def near(p, q, radius=RADIUS):
    return all(abs(z)<radius for z in minus(p,q))


def contract(piece, alias, guides):
    """Prepare the simple carrier, retaining block labels at private lines."""
    groups = {}
    for u in piece:
        if u in alias:
            groups.setdefault(alias[u],[]).append(u)
    slots = {u:i for row in groups.values() for i,u in enumerate(sorted(row))}

    def image(u):
        return alias.get(u,u)

    grid, thin = set(), {}
    for u,rows in piece.items():
        if u in alias:
            continue
        left,right = ({image(v) for v in row if v in alias} for row in rows)
        conflict = left&right
        if not conflict:
            continue
        rest = [v for row in rows for v in row if v not in alias]
        if not rest:
            grid.add(u)
        elif len(conflict)==1 and len(rest)==2:
            key, = conflict
            # Each row is one of the conflicting aliases plus a private receiver.
            if any(len(row)!=2 for row in rows):
                raise ValueError("interacting return outside the simple guide construction")
            ports = [(next(v for v in row if v in alias),next(v for v in row if v not in alias))
                     for row in rows]
            thin[u] = (key,ports)
        else:
            raise ValueError("interacting return outside the simple guide construction")

    if len(thin)>1:
        raise ValueError("only one private support is smoothed onto a guide at each piece")
    ignored = grid|thin.keys()
    quotient = {image(u):[[],[]] for u in piece if u not in ignored}
    inserted = set()
    for u,v in sorted(I["edge_set"](piece)):
        if u in ignored or v in ignored:
            continue
        a,b = image(u),image(v)
        if a==b or tuple(sorted((a,b))) in inserted:
            continue
        inserted.add(tuple(sorted((a,b))))
        for x,y in ((u,v),(v,u)):
            slot = slots[x] if x in alias else next(i for i,row in enumerate(piece[x]) if y in row)
            quotient[image(x)][slot].append(image(y))
    for u,(guide,ports) in thin.items():
        for pole,v in ports:
            edge = tuple(sorted((guide,v)))
            if edge in inserted or v in ignored:
                raise ValueError("smoothing requires two unused guide-to-receiver pairs")
            inserted.add(edge)
            quotient[guide][slots[pole]].append(v)
            j = next(i for i,row in enumerate(piece[v]) if u in row)
            quotient[v][j].append(guide)
    for guide in guides:
        quotient.setdefault(guide,[[],[]])
    out = {u:tuple(tuple(row) for row in rows) for u,rows in quotient.items()}
    return out,grid,thin


def align_and_shrink(layout, target, box):
    poles = tuple(target)
    p,q = meet(layout,*poles),meet(target,*poles)
    a,b = [tangent(layout[v]) for v in poles]
    A,B = [tangent(target[v]) for v in poles]
    D = det(a,b)
    assert D
    def change(point, scale):
        vector = minus(point,p)
        return move(move(q,A,scale*det(vector,b)/D),B,scale*det(a,vector)/D)
    for k in count():
        scale = F(1,2**k)
        result = dict(target)
        for u,line in layout.items():
            if u not in target:
                p0,p1 = foot(line),move(foot(line),tangent(line),1)
                result[u] = through(change(p0,scale),change(p1,scale))
        if all(near(meet(result,*edge),q,RADIUS/4) for edge in I["edge_set"](box)):
            return result


def level_grid(limit, family, rows):
    groups = [sorted(u for u,j in family.items() if j==k) for k in (0,1)]
    lines = dict(limit)
    complete = [list(row) for row in rows]
    remaining = set(lines)-set(sum(complete,[]))
    for members in groups:
        while len(members)<2:
            v = min(lines)-1
            a,b,c = lines[members[0]]
            lines[v] = (a,b,c+1)
            members.append(v)
            remaining.add(v)
    for v in sorted(remaining):
        next(row for row in complete if len(row)<2).append(v)
    first,second = set(complete[0]),set(complete[1])
    if first in (set(groups[0]),set(groups[1])):
        one,two = groups
        n,m = lines[one[0]][:2],lines[two[0]][:2]
        intercept = max(-lines[v][2] for v in two)-min(-lines[v][2] for v in one)+1
        pivot = (m[0]-n[0],m[1]-n[1],-intercept)
    else:
        a,b = sorted(first)
        c,d = sorted(second)
        pivot = through(meet(lines,a,b),meet(lines,c,d))
    def good(line):
        if not all(det(line,row) for row in lines.values()):
            return False
        coordinates = {u:meet(lines|{None:line},None,u) for u in lines}
        j = G["SIDE"].axis(line)
        return G["separate"](coordinates,complete,j)
    return G["regular_near"](pivot,{},good)


def make_words(kinds):
    n = len(kinds)
    words = []
    i = 2*n
    for k,kind in enumerate(kinds):
        a,b = (2*((k-1)%n),2*((k-1)%n)+1)
        c,d = 2*k,2*k+1
        p,q,r,s,t = range(i,i+5)
        candidates = {
            "distinct":(a,p,c,q,b,r,d,s),
            "harmless_duplicate":(a,p,b,q,c,r,d,s),
            "crossed_grid":(a,p,c,q,b,p,d,q),
            "mixed_grid":(a,p,b,q,c,p,d,q),
            "marked_bundle":(a,b,p,c,q,d,r),
            "smoothed":(a,p,q,c,r,p,b,s,d,t),
        }
        word = candidates[kind]
        words.append(word)
        i = max(i,max(word)+1)
    return words


def ring_layout(words):
    n = len(words)
    assert n>=3
    profile = I["multi_profile"](words)
    pieces = [T["profile_of_word"](word) for word in words]
    all_edges = I["edge_set"](profile)
    assert sum(map(len,words))==len(all_edges)
    labels = [set(word) for word in words]
    bundle = [tuple(sorted(labels[k]&labels[(k+1)%n])) for k in range(n)]
    assert all(1<=len(b)<=2 for b in bundle)
    assert len(set(sum(bundle,())))==sum(map(len,bundle))
    for k,row in enumerate(labels):
        assert row.intersection(set.union(*[part for j,part in enumerate(labels) if j!=k]))==(
            set(bundle[(k-1)%n])|set(bundle[k]))
    shift = max(profile)+1
    guide = {k+shift:(F(k+1),F(-1),F((k+1)**2)) for k in range(n)}
    key = {u:k+shift for k,b in enumerate(bundle) for u in b}
    centers = [meet(guide,(k-1)%n+shift,k+shift) for k in range(n)]
    assert len(set(centers))==n
    assert all(not near(centers[k],centers[(k+1)%n],4*RADIUS) for k in range(n))

    owners = {edge:k for k,p in enumerate(pieces) for edge in I["edge_set"](p)}
    alias_sign = {u:(0 if len(b)==1 else 2*j-1) for b in bundle for j,u in enumerate(b)}
    safe, grid_steps, thin_steps, colliding_marks = {}, [], {}, 0
    for k,p in enumerate(pieces):
        target = {i:guide[i] for i in ((k-1)%n+shift,k+shift)}
        alias = {u:key[u] for u in p if u in key}
        quotient,grid,thin = contract(p,alias,target)
        drawn,_ = C["circular_layout"](quotient)
        local = align_and_shrink(drawn,target,quotient)
        safe |= {u:line for u,line in local.items() if u not in target}
        for v,(row,returns) in thin.items():
            marks = [meet(local,row,i) for _,i in returns]
            assert marks[0][0]!=marks[1][0]
            thin_steps[v] = (row,[pole for pole,_ in returns],marks)
        if grid:
            grid_steps.append((k,p,alias,grid))
        colliding_marks += len(I["edge_set"](p))-len(I["edge_set"](quotient))

    perturbation, marker = {}, {}
    for k,labels_in_bundle in enumerate(bundle):
        u = k+shift
        if len(labels_in_bundle)==2 and labels_in_bundle in owners:
            center = centers[owners[labels_in_bundle]]
            forbidden = {p[0] for row,_,marks in thin_steps.values() if row==u for p in marks}
            forbidden.update(p[0] for p in (centers[k],centers[(k+1)%n]))
            # x is a valid coordinate along the guide, with y derivative k+1.
            for j in count(1):
                hit_x = center[0]+RADIUS/(2**(j+2)*(k+2))
                if hit_x not in forbidden:
                    break
            perturbation[u] = (F(1),F(0),-hit_x)
            marker[labels_in_bundle] = (hit_x,(k+1)*hit_x+(k+1)**2)
        else:
            perturbation[u] = (F(0),F(0),F(1))

    smoothing,small = {},{}
    for v,(row,poles,(a,b)) in thin_steps.items():
        # L + delta*H has the two virtual limiting contacts because
        # H agrees there with the corresponding alias perturbations.
        f,g = [alias_sign[pole]*dot(perturbation[row],(*mark,1))
               for pole,mark in zip(poles,(a,b),strict=True)]
        assert f and g
        m = (g-f)/(b[0]-a[0])
        smoothing[v] = (row,(m,F(0),f-m*a[0]))
    for k,p,alias,grid in grid_steps:
        center = centers[k]
        limit = {u:(*guide[row][:2],alias_sign[u]*dot(perturbation[row],(*center,1)))
                 for u,row in alias.items()}
        family = {u:int(row==k+shift) for u,row in alias.items()}
        for u in grid:
            a,b,c = level_grid(limit,family,p[u])
            small[u] = (a,b,c,center)

    def good(lines):
        return (all(det(lines[a],lines[b]) and near(meet(lines,a,b),centers[k])
                    for (a,b),k in owners.items())
                and G["orders_valid"](profile,lines))

    def aliased(δ):
        return {u:tuple(x+δ*alias_sign[u]*y
                        for x,y in zip(guide[row],perturbation[row],strict=True))
                for u,row in key.items()}

    for k in count(5):
        δ = F(1,2**k)
        lines = safe|aliased(δ)|{u:(a,b,δ*c-dot((a,b),center))
                                 for u,(a,b,c,center) in small.items()}
        lines |= {u:tuple(x+δ*y for x,y in zip(guide[row],offs,strict=True))
                  for u,(row,offs) in smoothing.items()}
        if good(lines):
            break
    for e,p in marker.items():
        assert meet(lines,*e)==p
    placed = {}
    for u,line in lines.items():
        placed[u] = G["regular_near"](line,placed,lambda v:good(lines|placed|{u:v}))
    assert G["generic"](placed) and good(placed)
    metrics = C["literal"](profile,placed)
    active = [len(a) for _,_,a in I["pieces"](profile)[2]]
    return metrics|{"components":n,"active_shared":active,"removed_marks_in_quotients":colliding_marks,
                    "marked_bundles":len(marker),"grid_returns":len(small),
                    "smoothed_returns":len(smoothing),"dyadic_scale_exponent":k}


def wrong_fixed_contact():
    # Two opposite blocks each contain one new mark and one old mark.
    # A common limit near x=0 cannot separate the blocks with old marks 1 and 2.
    e = F(1,100)
    fixed = {0:(0,1,0),1:(1,1,-1),2:(1,2,-2)}
    proposed = fixed|{3:(1,-3*e,e),4:(1,2*e,-e)}
    assert G["generic"](proposed)
    marked = {v:meet(proposed,0,v)[0] for v in range(1,5)}
    assert marked=={1:F(1),2:F(2),3:-e,4:e}
    profile = {0:((1,3),(2,4)),1:((0,),()),2:((0,),()),3:((0,),()),4:((0,),())}
    assert not G["orders_valid"](profile,proposed)
    return {"retained_order":[str(marked[v]) for v in (3,4,1,2)]}


if __name__=="__main__":
    controls = (
        ("five_pieces",("distinct","harmless_duplicate","crossed_grid","marked_bundle","mixed_grid")),
        ("nine_pieces",("marked_bundle","crossed_grid","smoothed")*3),
        ("twenty_one_pieces",("mixed_grid","distinct","smoothed",
                             "marked_bundle","harmless_duplicate","crossed_grid","smoothed")*3),
    )
    result = {name:ring_layout(make_words(kinds)) for name,kinds in controls}
    result["fixed_limit_failure"] = wrong_fixed_contact()
    print(json.dumps(result,indent=2,sort_keys=True))

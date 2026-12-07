"""Extend free lines over unfolded private groups after deleting double-color parts."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, count, permutations
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
D = runpy.run_path(str(HERE/"receiver-directions.py"))
C = runpy.run_path(str(HERE/"corner-certificates.py"))
R = runpy.run_path(str(HERE.parent/"clustered-blocks"/"replay.py"))
G = D["G"]
dot,meeting,through = (G[name] for name in ("dot","meeting","through"))
plus,scaled = G["plus"],G["scaled"]


def collect(profile, free, active, comp, receivers):
    arcs = {v:set() for v in free}
    coupled = defaultdict(dict)
    for u in active:
        a,b = comp[u,0],comp[u,1]
        left = set(profile[u][0]) & set(receivers[b])
        right = set(profile[u][1]) & set(receivers[a])
        for v in left:
            arcs[v].add((a,b))
        for v in right:
            arcs[v].add((b,a))
        if left and right:
            x, = left
            y, = right
            if x<y:
                coupled[x,y][a,b] = u
            else:
                coupled[y,x][b,a] = u
    return arcs,coupled


def table_case(edges, arcs_x, arcs_y, groups_x, groups_y, table):
    members = sorted({u for e in edges for u in e})
    for ordered in permutations(members):
        ids = {v:i for i,v in enumerate(ordered)}
        shape = frozenset((ids[a],ids[b]) for a,b in edges)
        name = next((key for key,value in C["SHAPES"].items() if frozenset(value)==shape),None)
        if name is None:
            continue
        both = []
        for groups,arcs in ((groups_x,arcs_x),(groups_y,arcs_y)):
            remap = ids|{v:3 for v in sorted(groups-set(ids))}
            assert len(remap)==len(set(remap.values()))
            both.append((remap,frozenset((remap[a],remap[b]) for a,b in arcs)))
        rows = table[name,both[0][1],both[1][1]]
        return [{u:row[i] for u,i in ids.items()} for row,(ids,_) in zip(rows,both,strict=True)]
    raise ValueError("the coupled receiver graph is outside the certified shapes")


def slope_heights(arc_sets, coupled, groups):
    heights = {v:{} for v in arc_sets}
    reflect = {}
    singles = []
    finished = set()
    def reciprocal(x,a,b):
        return (a,b) in arc_sets[x] and (b,a) in arc_sets[x]
    table = C["load"]()
    for (x,y),pairs in sorted(coupled.items()):
        remaining = dict(pairs)
        for a,b in sorted(pairs):
            if a<b and (b,a) in pairs:
                for v in (x,y):
                    heights[v].update({a:16,b:-16})
                reflect[a,b] = (x,y,remaining.pop((a,b)),remaining.pop((b,a)))
        if len(remaining)>1:
            assert x not in finished and y not in finished and not heights[x] and not heights[y]
            hx,hy = table_case(remaining,arc_sets[x],arc_sets[y],groups[x],groups[y],table)
            heights[x],heights[y] = hx,hy
            finished.update((x,y))
        elif remaining:
            (a,b), = remaining
            if reciprocal(x,a,b) and reciprocal(y,a,b):
                heights[x].update({a:16,b:-48})
                heights[y].update({a:48,b:-16})
            else:
                singles.append((x,y,a,b))
    for v,preset in heights.items():
        if v in finished:
            continue
        arcs = {e for e in arc_sets[v] if not set(e)&preset.keys()}
        same = [(a,b) for x,y,a,b in singles if v in (x,y) and not reciprocal(v,a,b)]
        options = D["height_options"](arcs,groups[v]-preset.keys())
        new = next(row for row in options if all(row[a]*row[b]>0 for a,b in same))
        preset.update(new)
    return heights,reflect


def fits_heights(heights, arcs, coupled, special):
    if not all(all(row.values()) and C["allowed"](row,arcs[v]) for v,row in heights.items()):
        return False
    return all(u in special or C["crossing"](heights[x],a,b)<C["crossing"](heights[y],a,b)
               for (x,y),pairs in coupled.items() for (a,b),u in pairs.items())


def centers_generic(points):
    values = tuple(points.values())
    return len(set(values))==len(values) and all(G["signed_area"](*trio) for trio in combinations(values,3))


def targets(voices, reflect, origins):
    partners = {a:b for a,b in reflect}
    placed = {}
    blocked = set(origins.values())
    for i in sorted(voices):
        if i in placed:
            continue
        j = partners.get(i)
        for k in count(1):
            p = (F(k),F(k*k+1))
            trial = {i:p}
            if j is not None:
                trial[j] = tuple(2*x-y for x,y in zip(origins[i,j],p,strict=True))
            if not blocked.intersection(trial.values()) and centers_generic(placed|trial):
                placed.update(trial)
                break
    return placed


def blend(before,target,t):
    return {v:plus(scaled(1-t,row),scaled(t,target[v])) for v,row in before.items()}


def group_centers(profile, free, comp, receivers, arcs, coupled, h, reflected):
    g = D["centers_at_receivers"](receivers,free)
    special = {u for _,_,a,b in reflected.values() for u in (a,b)}
    selected = {u:r for u,r in profile.items() if u not in special}
    raw = {}
    for i,receiving in enumerate(receivers):
        normal_lines = {v:(a,b,-h[v][i]) for v in receiving for a,b,_ in (free[v],)}
        raw[i] = G["center_spaces"]([receiving],normal_lines)[0][0]
    aim = targets(raw,reflected,{pair:(F(0),F(0)) for pair in reflected})
    for power in count(1):
        candidate = blend(raw,aim,F(1,2**power))
        h1 = {v:{i:dot((*free[v][:2],0),candidate[i]) for i in row} for v,row in h.items()}
        if len(set(candidate.values()))==len(candidate) and fits_heights(h1,arcs,coupled,special):
            break
    origins = {pair:g[pair[0]] for pair in reflected}
    for power in count(1):
        t = F(1,2**power)
        seed = {i:plus(p,scaled(t,candidate[i])) for i,p in g.items()}
        if (len(set(seed.values()))==len(seed)
                and D["open_contact_intervals"](selected,comp,seed,free)):
            break
    aim = targets(seed,reflected,origins)
    for power in count(1):
        trial = blend(seed,aim,F(1,2**power))
        if (centers_generic(trial) and D["open_contact_intervals"](selected,comp,trial,free)
                and all(dot(free[v],trial[a]) for (a,b),(x,y,_,_) in reflected.items() for v in (x,y))):
            return trial


def digits_for(profile, active, comp, at):
    bundles = defaultdict(list)
    key = {}
    for u in active:
        key[u] = tuple(sorted((comp[u,0],comp[u,1])))
        assert key[u][0]!=key[u][1]
        bundles[key[u]].append(u)
    schemes = {}
    for pair,labels in sorted(bundles.items()):
        colors = tuple({v:set() for v in labels} for _ in pair)
        for v in labels:
            for j,block in enumerate(profile[v]):
                for u in block:
                    if key.get(u)==pair:
                        side = pair.index(comp[v,j])
                        assert comp[u,at[u,v][1]]==pair[side]
                        colors[side][v].add(u)
        core,scheme = R["refine"](labels,*colors)
        if core is not None:
            core_set = set(core)
            restricted = [{v:row[v]&core_set for v in core} for row in colors]
            return None,(core,restricted)
        schemes[pair] = scheme
    return schemes,None


def draw_bundles(profile, free, active, schemes, centers, reflect, signs=None, rewrite=None):
    signs = {} if signs is None else signs
    for power in count(1):
        t = F(1,2**power)
        lines = dict(free)
        for (a,b),scheme in schemes.items():
            p,q = centers[a],centers[b]
            along = tuple(y-x for x,y in zip(p,q,strict=True))
            normal = (-along[1],along[0])
            values = {u:tuple(sum(t**j*row[i] for j,row in code.items()) for i in (0,1))
                      for u,code in scheme.items()}
            left_sign,right_sign = signs.get((a,b),(1,1))
            values = {u:(left_sign*h,right_sign*j) for u,(h,j) in values.items()}
            correction = 0
            flip = 1
            if (a,b) in reflect:
                assert (a,b) not in signs
                x,y,e,f = reflect[a,b]
                c1,c2 = sum(values[e])/2,sum(values[f])/2
                m = [-dot((*free[v][:2],0),normal)/dot((*free[v][:2],0),along) for v in (x,y)]
                if (m[0]-m[1])*(c1-c2)>0:
                    flip = -1
                correction = flip*(c1+c2)/2
            for u,(h,j) in values.items():
                lines[u] = through(plus(p,scaled(flip*h-correction,normal)),
                                   plus(q,scaled(flip*j-correction,normal)))
        if rewrite is not None:
            lines.update(rewrite(t))
        if G["orders_valid"](profile,lines):
            break
    target = dict(free)
    for u in active:
        for k in count(1):
            candidate = (F(k),F(-1),F(k*k+7))
            if G["generic"](target|{u:candidate}):
                target[u] = candidate
                break
    for power in count(1):
        trial = blend(lines,target,F(1,2**power))
        if G["orders_valid"](profile,trial) and G["generic"](trial):
            return trial


def extend_clean_parts(profile, free):
    assert G["generic"](free)
    active,comp,at,receivers = G["block_components"](profile)
    if any(comp[u,0]==comp[u,1] for u in active):
        return None,{"scope":"folded_support"}
    schemes,core = digits_for(profile,active,comp,at)
    if core is not None:
        return None,{"two_color_core":core[0]}
    arcs,coupled = collect(profile,free,active,comp,receivers)
    groups = {v:{i for i,r in enumerate(receivers) if v in r} for v in free}
    heights,reflect = slope_heights(arcs,coupled,groups)
    special = {u for _,_,a,b in reflect.values() for u in (a,b)}
    assert fits_heights(heights,arcs,coupled,special)
    centers = group_centers(profile,free,comp,receivers,arcs,coupled,heights,reflect)
    lines = draw_bundles(profile,free,active,schemes,centers,reflect)
    assert all(lines[v]==value for v,value in free.items())
    return lines,{"heights":heights,"centers":centers,"reflected":[[a,b,*row] for (a,b),row in reflect.items()],
                  "couplings":[[x,y,sorted((a,b,u) for (a,b),u in pairs.items())]
                               for (x,y),pairs in sorted(coupled.items())]}


def odd_cycle_square(colors):
    if any(len(row)!=2 for color in colors for row in color.values()):
        return False
    n = len(colors[0])
    if n%2==0:
        return False
    for own,other in (colors,colors[::-1]):
        start = min(own)
        walk = [start,min(own[start])]
        while len(walk)<n:
            walk.append(next(v for v in own[walk[-1]] if v!=walk[-2]))
        if all(other[v]=={walk[(i-2)%n],walk[(i+2)%n]} for i,v in enumerate(walk)):
            return True
    return False


def recognize(profile, relax=None):
    """Decide the supported class. A scope result carries no recognition answer."""
    residue = dict(profile)
    deleted = []
    while True:
        active,comp,at,_ = G["block_components"](residue)
        folded = sorted(u for u in active if comp[u,0]==comp[u,1])
        subject = residue
        if folded:
            subject = None if relax is None else relax(residue,folded)
            if subject is None:
                return {"scope":"folded_support","supports":folded}
            active,comp,at,_ = G["block_components"](subject)
        _,failure = digits_for(subject,active,comp,at)
        if failure is None:
            return {"realizable":True,"return_stack":deleted,"residual_size":len(residue)}
        core,colors = failure
        if odd_cycle_square(colors):
            return {"realizable":False,"isolated_odd_cycle_square":core}
        removed = set(core)
        deleted.append(core)
        residue = {u:tuple(row for block in blocks if (row:=tuple(v for v in block if v not in removed)))
                   for u,blocks in residue.items() if u not in removed}


def fixture_rows():
    base = {
        "double_digon":(["X U W V Y","Y U Z V X","F W","G Z"],"FGXY"),
        "marked_parallel_bundle":(["X P Q S Y","U P R Q V","R S"],"UXVY"),
        "single_both_reciprocals":(["X P U S V Y","X U V T P Y","S T"],"XY"),
        "path_three":(["X A B S Y","X B C A Y","X D C Y","S D"],"XY"),
    }
    for n in (3,4):
        words = [f"X A{i} B{i} A{(i-1)%n} Y" for i in range(n)]
        words.append(" ".join(f"B{i}" for i in range(n)))
        base[f"cycle_{n}"] = (words,"XY")
    corners = ("X P A S Y","X T B P Y","A B","S T")
    doubled = [" ".join(v if len(v)==1 and v in "XY" else f"{i}{v}" for v in word.split())
               for i in range(2) for word in corners]
    base["two_disjoint_edges"] = (doubled,"XY")
    mixed = [" ".join(v if v in "XY" else f"H{v}" for v in word.split()) for word in corners]
    base["mixed_opposite_and_single"] = (base["double_digon"][0]+mixed,"FGXY")
    axis_cycle = []
    for j,(x,y) in enumerate(("XY","YZ","ZX")):
        rename = {"X":x,"Y":y,**{v:f"{j}{v}" for v in "PABST"}}
        axis_cycle.extend(" ".join(rename[v] for v in word.split()) for word in corners)
    base["coupling_axis_cycle"] = (axis_cycle,"XYZ")
    return base


def replay():
    out = {}
    for label,(words,name) in fixture_rows().items():
        profile = D["profile_from_paths"]([tuple(w.split()) for w in words],set(name))
        fixed = G["parabola_lines"](sorted(name))
        drawn,note = extend_clean_parts(profile,fixed)
        assert drawn is not None, (label,note)
        decision = recognize(profile)
        assert decision["realizable"] and not decision["return_stack"]
        out[label] = {"profile":profile,"fixed":fixed,"lines":drawn,
                      **G["literal"](profile,drawn),**note}
    controls = {}
    for n in (7,8):
        red = tuple(range(n))
        blue = tuple((2*i)%n for i in range(n)) if n%2 else (0,2,4,6,1,3,7,5)
        assert len(set(blue))==n
        rows = {v:[] for v in red}
        for order in (red,blue):
            for i,v in enumerate(order):
                rows[v].append((order[i-1],order[(i+1)%n]))
        profile = {v:tuple(r) for v,r in rows.items()}
        assert all(len(set(a+b))==4 for a,b in profile.values())
        decision = recognize(profile)
        assert decision["realizable"]==(n%2==0)
        controls[f"closed_{n}"] = decision
    return {"cases":out,"decision_controls":controls,
            "literal_pairs":sum(v["literal_pairs"] for v in out.values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

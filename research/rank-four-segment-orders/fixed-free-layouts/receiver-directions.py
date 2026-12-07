"""Separate private block groups near the same fixed receiver."""

from fractions import Fraction as F
from itertools import combinations, count, product
from pathlib import Path
import json
import runpy

G = runpy.run_path(str(Path(__file__).resolve().with_name("replay.py")))
dot,meeting,through = (G[name] for name in ("dot","meeting","through"))


def height_options(arcs, vertices):
    """Enumerate signs with a valid increasing-height order in each sign."""
    arcs = set(arcs)
    vertices = tuple(vertices)
    assert len(arcs)<=4 and all(a!=b for a,b in arcs)
    used = sorted({u for edge in arcs for u in edge})
    for sides in product((1,-1),repeat=len(used)):
        signs = dict(zip(used,sides,strict=True))
        remaining = set(used)
        sequence = []
        while remaining:
            incoming = {b for a,b in arcs if a in remaining and b in remaining and signs[a]==signs[b]}
            starts = sorted(remaining-incoming)
            if not starts:
                break
            sequence.extend(starts)
            remaining.difference_update(starts)
        if not remaining:
            height = {v:1 for v in vertices}
            height.update({u:s*signs[u] for s,u in enumerate(sequence,1)})
            yield height


def choose_heights(domains, couplings):
    neighbors = {v:set() for v in domains}
    for a,b in couplings:
        neighbors[a].add(b)
        neighbors[b].add(a)
    assert all(len(row)<=2 for row in neighbors.values())

    def compatible(a,b,i,j):
        first,second = domains[a][i],domains[b][j]
        return all(first[u]*first[v]>0 or second[u]*second[v]>0
                   for u,v in couplings[tuple(sorted((a,b)))])

    unseen = set(domains)
    choices = {}
    while unseen:
        raw = min(unseen)
        part = [raw]
        seen = {raw}
        for u in part:
            for v in sorted(neighbors[u]-seen):
                part.append(v)
                seen.add(v)
        unseen.difference_update(seen)
        first = min(part,key=lambda w:(len(neighbors[w]),w))
        cyclic = len(neighbors[first])==2
        order = [first]
        for u in order:
            available = neighbors[u]-set(order)
            if available:
                order.append(min(available))
        assert len(order)==len(part)

        for i in range(len(domains[first])):
            predecessors = [{i:None}]
            for a,b in zip(order[:-1],order[1:],strict=True):
                allowed = {}
                for j in range(len(domains[b])):
                    match = next((k for k in predecessors[-1] if compatible(a,b,k,j)),None)
                    if match is not None:
                        allowed[j] = match
                predecessors.append(allowed)
            last = next((j for j in predecessors[-1]
                         if not cyclic or compatible(order[-1],first,j,i)),None)
            if last is not None:
                for j in reversed(range(len(order))):
                    u = order[j]
                    choices[u] = domains[u][last]
                    last = predecessors[j][last]
                break
        else:
            return None
    return choices


def centers_at_receivers(receivers, free):
    spaces = G["center_spaces"](receivers,free)
    points = {i:q for i,(q,directions) in enumerate(spaces) if not directions}
    for i,(q,directions) in enumerate(spaces):
        if not directions:
            continue
        for k in count(1):
            values = (k,) if len(directions)==1 else (k,k*k)
            p = q
            for value,basis in zip(values,directions,strict=True):
                p = G["plus"](p,G["scaled"](value,basis))
            if p in points.values():
                continue
            if all(dot(row,p) for v,row in free.items() if v not in receivers[i]):
                points[i]=p
                break
    return points


def open_contact_intervals(profile, comp, centers, free):
    for u,blocks in profile.items():
        if not G["is_split"](blocks):
            continue
        p,q = (centers[comp[u,i]] for i in (0,1))
        vals = [[F(0)],[F(1)]]
        for i,block in enumerate(blocks):
            for v in block:
                if v not in free:
                    continue
                a,b = dot(free[v],p),dot(free[v],q)
                if a==b:
                    return False
                vals[i].append(a/(a-b))
        if max(vals[0])>=min(vals[1]):
            return False
    return True


def fixed_free_extension(profile, free):
    assert G["generic"](free)
    active,comp,at,receivers = G["block_components"](profile)
    assert set(active)|set(free)==set(profile) and not set(active)&set(free)
    for u in active:
        if comp[u,0]==comp[u,1]:
            return None,{"scope":"same_group","support":u}
        for i,block in enumerate(profile[u]):
            for v in block:
                if v in free or u>=v:
                    continue
                if comp[u,1-i]==comp[v,1-at[v,u][1]]:
                    return None,{"scope":"marked_parallel_bundle","supports":[u,v]}
    base = centers_at_receivers(receivers,free)
    arcs = {v:set() for v in free}
    couplings = {}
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
            assert x!=y and receivers[a]==receivers[b] and len(receivers[a])==2
            couplings.setdefault(tuple(sorted((x,y))),set()).add(tuple(sorted((a,b))))
    domains = {v:list(height_options(arcs[v],(i for i,r in enumerate(receivers) if v in r))) for v in free}
    assert all(domains.values())
    heights = choose_heights(domains,couplings)
    if heights is None:
        return None,{"scope":"incompatible_outward_signs",
                     "arcs":{v:sorted(es) for v,es in arcs.items()}}
    direction = {}
    for i,receiving in enumerate(receivers):
        # Solve the selected receiver evaluations at the displacement vector.
        normal_lines = {v:(a,b,-heights[v][i]) for v in receiving for a,b,_ in (free[v],)}
        direction[i] = G["center_spaces"]([receiving],normal_lines)[0][0]
    for step in count(1):
        t = F(1,2**step)
        proposed = {i:G["plus"](G["scaled"](1-t,p),G["scaled"](t,(i+1,(i+1)**2)))
                    for i,p in direction.items()}
        if len(set(proposed.values()))<len(proposed):
            continue
        if all(dot((*free[v][:2],0),proposed[i])*heights[v][i]>0
               for v in free for i in heights[v]) and all(
                heights[v][a]*heights[v][b]<0 or
                abs(dot((*free[v][:2],0),proposed[a]))<abs(dot((*free[v][:2],0),proposed[b]))
                for v in free for a,b in arcs[v]):
            direction = proposed
            break
    for step in count(1):
        t = F(1,2**step)
        centers = {i:G["plus"](p,G["scaled"](t,direction[i])) for i,p in base.items()}
        if (len(set(centers.values()))==len(centers)
                and open_contact_intervals(profile,comp,centers,free)):
            break
    for step in count(1):
        t = F(1,2**step)
        trial = {i:G["plus"](G["scaled"](1-t,p),G["scaled"](t,(i,i*i))) for i,p in centers.items()}
        if (len(set(trial.values()))==len(trial)
                and all(G["signed_area"](*q) for q in combinations(trial.values(),3))
                and open_contact_intervals(profile,comp,trial,free)):
            centers = trial
            break
    limits = {u:through(centers[comp[u,0]],centers[comp[u,1]]) for u in active}
    assert G["orders_valid"](profile,free|limits)
    target = dict(free)
    for u in active:
        for k in count(1):
            candidate = (F(k),F(-1),F(k*k+1))
            if G["generic"](target|{u:candidate}):
                target[u] = candidate
                break
    for step in count(1):
        t = F(1,2**step)
        placed = dict(free)
        for u in active:
            placed[u] = G["plus"](G["scaled"](1-t,limits[u]),G["scaled"](t,target[u]))
        if G["orders_valid"](profile,placed) and G["generic"](placed):
            break
    return placed,{"base":base,"centers":centers,
                   "arcs":{v:sorted(es) for v,es in arcs.items()},"heights":heights,
                   "coupled_receivers":[[a,b,sorted(ports)] for (a,b),ports in sorted(couplings.items())],
                   "receivers":receivers}


def profile_from_paths(words, receivers):
    profile = {}
    for w in words:
        for i,v in enumerate(w):
            neighbors = w[max(0,i-1):i]+w[i+1:i+2]
            profile.setdefault(v,[]).append(neighbors)
    profile = {v:(tuple(sorted(x for row in rows for x in row)),) if v in receivers else tuple(rows)
               for v,rows in sorted(profile.items())}
    assert all((len(v)==1 and len(v[0])<=4) if u in receivers else
               (len(v)==2 and all(0<len(row)<=2 for row in v) and sum(map(len,v))>=3)
               for u,v in profile.items())
    for u,rows in profile.items():
        neighbors = [x for row in rows for x in row]
        assert len(neighbors)==len(set(neighbors)) and u not in neighbors
        assert all(sum(u in row for row in profile[v])==1 for v in neighbors)
    return profile


def two_switches_both_inside(profile, fixed):
    # Independently use the direct fixed-free private-cycle construction.
    scripts = Path(__file__).resolve().parent.parent / "single-block-cycle"
    loader = lambda name:runpy.run_path(str(scripts / name))
    cycles,paths,trees,T = map(loader,("private-cycles.py","common-private-blocks.py",
                                     "private-tree-layout.py","two-line-return.py"))
    names = dict(enumerate(sorted(profile)))
    num = {v:i for i,v in names.items()}
    numeric = {num[v]:tuple(tuple(num[u] for u in row) for row in blocks)
               for v,blocks in profile.items()}
    mapped = {num[v]:line for v,line in fixed.items()}
    drawing,methods = cycles["private_max_two"](numeric,mapped,T,
        trees["insert_private_trees"],paths["insert_same_block"])
    lines = {names[i]:row for i,row in drawing.items()}
    assert all(lines[u]==line for u,line in fixed.items())
    return {"construction":methods,"lines":lines,**G["literal"](profile,lines)}


def replay():
    cases = {
        "branching_one_receiver":(["X AB AD AC","X BC BD AB","X AC CD BC","X AD BD CD"],"X",None),
        "two_receiver_triangles":(["X AB AC AE AD Y","X BC BD AB BE","X AC BC CE CD",
                                   "Y DE AD CD BD","Y AE BE DE CE"],"XY",None),
        "opposite_receiver_digon":(["X U Q V","X V R U","Q R"],"X",None),
        "repeated_receiver_corner":(["X AB AD Y","X BC CD Y","AB BC BD U","AD CD BD"],"UXY",None),
        "opposed_same_corner":(["X P A S Y","X T B P Y","A B","S T"],"XY",None),
        "double_digon":(["X U W V Y","Y U Z V X","F W","G Z"],"FGXY","incompatible_outward_signs"),
        "marked_parallel_bundle":(["X P Q S Y","U P R Q V","R S"],"UXVY","marked_parallel_bundle"),
    }
    cycle_words = []
    for j,(x,y) in enumerate(("XY","YZ","ZX")):
        rename = {"X":x,"Y":y,**{v:f"{j}{v}" for v in "PABST"}}
        cycle_words.extend(" ".join(rename[v] for v in word.split())
                           for word in ("X P A S Y","X T B P Y","A B","S T"))
    cases["coupling_axis_cycle"] = (cycle_words,"XYZ",None)
    results = {}
    for name,(words,which,expected) in cases.items():
        profile = profile_from_paths([tuple(w.split()) for w in words],set(which))
        fixed = G["parabola_lines"](sorted(which))
        old,failed = G["transverse_limits"](profile,fixed)
        assert old is None
        drawing,status = fixed_free_extension(profile,fixed)
        if expected:
            assert drawing is None and status["scope"]==expected
            results[name] = {"out_of_scope":status,"blocks":profile,"transverse_test":failed}
            if name=="double_digon":
                results[name]["exact_witness"] = two_switches_both_inside(profile,fixed)
        else:
            case = {"blocks":profile,"transverse_test":failed,"fixed":sorted(fixed),
                    **G["literal"](profile,drawing),**status}
            case["private_degrees"] = {
                u:sum(v not in fixed for row in rows for v in row)
                for u,rows in profile.items() if u not in fixed}
            case["lines"] = drawing
            assert all(drawing[u]==value for u,value in fixed.items())
            results[name] = case
    vertices = range(5)
    potential = [(u,v) for u in vertices for v in vertices if u!=v]
    digraphs = 0
    for n in range(5):
        for arcs in combinations(potential,n):
            h = next(height_options(arcs,vertices))
            assert all(h[i]*h[j]<0 or abs(h[i])<abs(h[j]) for i,j in arcs)
            digraphs+=1
    return {"cases":results,"loopless_digraph_assignments":digraphs}


if __name__=="__main__":
    print(json.dumps(replay(),default=str,sort_keys=True,indent=2))

"""Exact controls for affine and projective gluing through far contacts."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import combinations, count, product
import json
from pathlib import Path
import runpy

from glue import add, area, at, contact, det, generic, scale, subtract

HERE = Path(__file__).resolve().parent
LAYOUT = runpy.run_path(str(HERE.parent / "fixed-free-layouts" / "replay.py"))


def sign(x):
    return (x > 0) - (x < 0)


def canonical_cycle(order):
    return min(row[i:] + row[:i] for row in (order,order[::-1]) for i in range(len(order)))


def angular_order(vectors):
    def better(i,j):
        a,b = vectors[i],vectors[j]
        half = lambda v: int(v[1]<0 or v[1]==0 and v[0]<0)
        return sign(half(a)-half(b)) or -sign(det(a,b))
    return tuple(sorted(range(len(vectors)),key=cmp_to_key(better)))


def ray_types(vectors):
    order = angular_order(vectors)
    wide = [i for i,v in enumerate(order) if det(vectors[order[i-1]],vectors[v])<0]
    if wide:
        i, = wide
        a,b,c,d = order[i:]+order[:i]
        return False, {("convex",*canonical_cycle((a,b,c,d))),
                       ("convex",*canonical_cycle((a,b,d,c))),
                       ("interior",b),("interior",c)}
    result = {("convex",*canonical_cycle(order))}
    for i in order:
        a,b,c = (vectors[j] for j in order if j!=i)
        if det(a,b)>0 and det(b,c)>0 and det(c,a)>0:
            result.add(("interior",i))
    assert len(result)==3
    return True,result


def barycentric(points, p):
    a,b,c = points
    x = Q(area((p,b,c)),area(points))
    y = Q(area((a,p,c)),area(points))
    return x,y,1-x-y


def point_type(points):
    if any(not area(t) for t in combinations(points,3)):
        return None
    for i,v in enumerate(points):
        if all(x>0 for x in barycentric(tuple(p for j,p in enumerate(points) if i!=j),v)):
            return ("interior",i)
    center = tuple(sum(col)/Q(4) for col in zip(*points,strict=True))
    order = angular_order(tuple(subtract(v,center) for v in points))
    return ("convex",*canonical_cycle(order))


def projectivity(source,target):
    old = barycentric(source[:3],source[3])
    new = barycentric(target[:3],target[3])
    scales = tuple(y/x for x,y in zip(old,new,strict=True))
    assert all(v>0 for v in scales)
    def transform(p):
        weights = tuple(x*y for x,y in zip(scales,barycentric(source[:3],p),strict=True))
        den = sum(weights)
        assert den>0
        return tuple(sum(x*y for x,y in zip(weights,col,strict=True))/den
                     for col in zip(*target[:3],strict=True))
    return transform, scales


def old_lines(tag,directions):
    lines = {}
    for i,(a,b) in enumerate(directions):
        for k in count(i+1):
            candidate = ((Q(-b*k,17),Q(a*k,17)),(Q(a),Q(b)))
            if generic((*lines.values(),candidate)):
                lines[f"{tag}{i+1}"] = candidate
                break
    return lines


def tests_on_sides(left,right,cycle=False):
    profile = {}
    for piece,other in ((left,right),(right,left)):
        labels,receivers = tuple(piece),tuple(other)
        for i,key in enumerate(labels):
            neighbors = (labels[i-1],labels[(i+1)%len(labels)]) if cycle else tuple(v for v in labels if v!=key)
            pos = sorted(neighbors,key=lambda v:contact(piece[key],piece[v])[0])
            profile[key] = (tuple(pos[:-1]),(pos[-1],receivers[i]))
    return profile


def old_points(lines):
    points = {at(a,contact(a,b)[0]) for a,b in combinations(lines.values(),2)}
    points.update(p for line in lines.values() for p in (line[0],at(line,1)))
    return points


def check_full(left,right,actual,profile):
    merged = left|actual
    assert generic(merged.values())
    layouts = {v:LAYOUT["through"](line[0],at(line,1)) for v,line in merged.items()}
    assert LAYOUT["orders_valid"](profile,layouts)
    return {"left":left,"right":right,"placed":merged,"profile":profile,
            **LAYOUT["literal"](profile,layouts)}


def stable_tail(lines):
    worst = []
    for (p,d),(q,e) in combinations(lines.values(),2):
        # Valid for all two positive parameters no smaller than the bound.
        numerator = abs(det(p,e))+abs(det(d,q))+abs(det(p,q))
        worst.append(numerator/abs(det(d,e)))
    bound = int(2*max(worst))+2
    assert all(v/bound<Q(1,2) for v in worst)
    return bound


def projective_control(a_dirs,b_dirs,expected):
    left,right = old_lines("A",a_dirs),old_lines("B",b_dirs)
    contains_a, types_a = ray_types(a_dirs)
    contains_b, types_b = ray_types(b_dirs)
    assert contains_b
    shared = sorted(types_a & types_b)
    assert bool(shared)==expected
    bound = max(stable_tail(left),stable_tail(right))
    result = {"left_ray_types":sorted(types_a),"right_ray_types":sorted(types_b),
              "left_encloses_origin":contains_a,"right_encloses_origin":contains_b,
              "common_types":shared,"tail_bound":bound}
    if not shared:
        return result | {"left":left,"right":right}
    state = shared[0]
    assert state==("interior",0)
    all_old = old_points(right)
    for k in count(1):
        radius = bound*2**k
        anchors = tuple(at(line,radius*(1 if i==0 else 8))
                        for i,line in enumerate(right.values()))
        if point_type(anchors)==state and all(
                min(barycentric(anchors[1:],p))>0 for p in all_old):
            break
    # Offsets and independent rational changes leave all required signs open.
    for i in count(0):
        lengths = tuple(radius*(1 if k==0 else 8)+Q(i,i+1)**(2**k) for k in range(4))
        target = tuple(at(line,t) for line,t in zip(left.values(),lengths,strict=True))
        if point_type(target)!=state:
            continue
        transport,weights = projectivity(anchors,target)
        moved = {name:(transport(line[0]),subtract(transport(at(line,1)),transport(line[0])))
                 for name,line in right.items()}
        if generic((left|moved).values()):
            assert tuple(transport(p) for p in anchors)==target
            assert all(det(subtract(p,l[0]),l[1])==0
                       for p,l in zip(target,moved.values(),strict=True))
            result.update({"moving_anchor_points":anchors,"fixed_anchor_points":target,
                           "projective_weights":weights,"radius":radius})
            return result|check_full(left,right,moved,tests_on_sides(left,right))


def affine_control(size):
    left = old_lines("L",tuple((i+1,1) for i in range(size)))
    right = old_lines("R",tuple((1,i+1) for i in range(size)))
    def linear(v):
        x,y = v
        return -3*x+Q(y,2*size),x
    transformed = {k:(linear(p),linear(d)) for k,(p,d) in right.items()}
    limit = max(stable_tail(left),stable_tail(right))
    assert all(det((1,0),a[1])>0 and det((1,0),b[1])>0 and det(a[1],b[1])>0
               for a,b in zip(left.values(),transformed.values(),strict=True))
    for k in count(1):
        size_of_translation = limit*(2**k)
        shifted = {n:(add(p,(size_of_translation,0)),d) for n,(p,d) in transformed.items()}
        positions = [contact(v,w) for v,w in zip(left.values(),shifted.values(),strict=True)]
        if min(min(p) for p in positions)>limit and generic((left|shifted).values()):
            return {"matched_tail_parameters":positions,"translation":size_of_translation,
                    **check_full(left,right,shifted,tests_on_sides(left,right,cycle=True))}


def halfplane_vertex_types():
    vectors = ((1,0),(1,1),(1,2),(1,3))
    encloses,possible = ray_types(vectors)
    found = set()
    for weights in product(map(Q,(1,2,3,5,8)),repeat=4):
        coords = tuple(scale(v,x) for v,x in zip(weights,vectors,strict=True))
        if (s:=point_type(coords)) is not None:
            found.add(s)
    assert not encloses and found==possible
    return sorted(found)


def reversible_ports():
    # Representatives increase within a half-circle. An antipodal flip changes
    # only the relative order of the eight possible labelled directions.
    base = ((1,0),(1,1),(1,2),(1,3))
    summary = {}
    for k in (0,1,2):
        histogram = Counter()
        for free in combinations(range(4),k):
            fixed = tuple(i for i in range(4) if i not in free)
            for signs in product((-1,1),repeat=len(fixed)):
                types = set()
                for flip in product((-1,1),repeat=k):
                    ray_sign = dict(zip(fixed,signs,strict=True))|dict(zip(free,flip,strict=True))
                    types.update(ray_types(tuple(scale(ray_sign[i],base[i]) for i in range(4)))[1])
                histogram[len(types)] += 1
        summary[k] = dict(sorted(histogram.items()))
    assert summary=={0:{3:8,4:8},1:{5:24,6:8},2:{7:24}}
    return summary


def prism_profiles():
    five = runpy.run_path(str(HERE.parent / "five_lines.py"))
    fixed = five["rational_catalogue"](4)
    class_sets = defaultdict(set)
    half = set()
    rows = five["labelled_catalogue"](fixed)
    for row,(slopes,_) in rows.items():
        for signs in product((-1,1),repeat=4):
            state = tuple(o[0 if s==-1 else -1] for o,s in zip(row,signs,strict=True))
            rays = tuple((s,s*m) for s,m in zip(signs,slopes,strict=True))
            enclosed,types = ray_types(rays)
            class_sets[state].update(types)
            if not enclosed:
                half.add(state)
    choices = set(product(*(tuple(j for j in range(4) if j!=i) for i in range(4))))
    assert class_sets.keys()==choices and min(map(len,class_sets.values()))==4
    summary = Counter()
    for a,b in product(choices,repeat=2):
        if a in half and b in half:
            summary["affine"] += 1
        else:
            assert class_sets[a]&class_sets[b]
            summary["projective"] += 1
    return {"four_line_profiles":len(rows), "choices_per_side":len(choices),
            "signature_size_histogram":dict(sorted(Counter(map(len,class_sets.values())).items())),
            "halfplane_choices_per_side":len(half),"prism_profiles":dict(summary)}


def five_support_cut_sides():
    five = runpy.run_path(str(HERE.parent / "five_lines.py"))
    catalogue = five["labelled_catalogue"](five["rational_catalogue"](5))
    prototypes = {
        "wheel": {(0,2),(1,3)},
        "hub_degree_three": {(0,4),(1,2),(1,3)},
        "hub_degree_two": {(0,4),(1,4),(2,3)},
        "isolated_hub": {(0,4),(1,4),(2,4),(3,4)},
        "outer_star_removed": {(0,1),(0,2),(0,3)},
    }
    expected = {
        "wheel": {5:8,6:77,7:158}, "hub_degree_three": {7:162},
        "hub_degree_two": {4:2,5:14,6:10,7:55},
        "isolated_hub": {4:60,5:12,6:9}, "outer_star_removed": {7:81},
    }
    summaries = {}
    for name,missing in prototypes.items():
        neighbors = [{j for j in range(5) if j!=i and tuple(sorted((i,j))) not in missing}
                     for i in range(5)]
        spectra = defaultdict(set)
        for full,(slopes,_) in catalogue.items():
            rows = [tuple(j for j in row if j in neighbors[i]) for i,row in enumerate(full)]
            hub = rows.pop()
            if len(hub)==4:
                variants = (five["split"](hub[:2],hub[2:]),)
            elif len(hub)==3:
                variants = (hub[0],hub[-1])
            else:
                variants = (None,)
            for signs in product((-1,1),repeat=4):
                state = tuple(row[0 if s==-1 else -1] for s,row in zip(signs,rows,strict=True))
                rays = tuple((s,s*m) for s,m in zip(signs,slopes[:4],strict=True))
                types = ray_types(rays)[1]
                for variant in variants:
                    spectra[state+(variant,)].update(types)
        hub_options = (3 if len(neighbors[4])>=3 else 1)
        possible = hub_options
        for row in neighbors[:4]:
            possible *= len(row)
        histogram = Counter(map(len,spectra.values()))
        assert len(spectra)==possible and histogram==expected[name]
        summaries[name] = {"old_neighbor_pairs_missing":sorted(missing),
                           "prescriptions":len(spectra),
                           "type_counts":dict(sorted(histogram.items()))}
    return summaries


def replay():
    left = ((1,0),(0,1),(-1,-1),(1,-2))
    positive = (left[0],left[2],left[1],left[3])
    negative = (left[2],left[0],left[3],left[1])
    return {"affine_six":affine_control(6),"affine_nine":affine_control(9),
            "projective_compatible":projective_control(left,positive,True),
            "projective_disjoint":projective_control(left,negative,False),
            "open_halfplane_exact_types":halfplane_vertex_types(),
            "reversible_port_counts":reversible_ports(),"complete_four_support_prism":prism_profiles(),
            "five_support_cut_sides":five_support_cut_sides()}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

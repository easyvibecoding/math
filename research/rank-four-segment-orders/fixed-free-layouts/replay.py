"""Exact fixed-free-support constructions for rank-four marked line arrangements."""

from fractions import Fraction as F
from itertools import combinations, count, product
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
CHART = runpy.run_path(str(HERE.parent / "projective-chart" / "replay.py"))
GEOMETRY = CHART["GEOMETRY"]
SIDE = GEOMETRY["side"]
cross = CHART["cross"]
dot = SIDE.dot
meeting = SIDE.crossing


def plus(p, q):
    return tuple(x+y for x, y in zip(p, q, strict=True))


def scaled(t, p):
    return tuple(t*x for x in p)


def determinant(a, b, c):
    return CHART["dot"](a, cross(b, c))


def through(a, b):
    assert a != b
    return cross((*a, 1), (*b, 1))


def generic(lines):
    rows = tuple(lines.values())
    return (all(a[0]*b[1] != a[1]*b[0] for a, b in combinations(rows, 2))
            and all(determinant(*triple) for triple in combinations(rows, 3)))


def is_split(blocks):
    return len(blocks) == 2 and sum(map(len, blocks)) > 2


def separate(positions, blocks, axis):
    if len(blocks) < 2:
        return True
    a, b = [[positions[x][axis] for x in block] for block in blocks]
    return max(a) < min(b) or max(b) < min(a)


def orders_valid(profile, lines):
    for v, blocks in profile.items():
        if v not in lines:
            continue
        if not is_split(blocks):
            continue
        represented = [w for block in blocks for w in block]
        if any(w not in lines for w in represented):
            continue
        line = lines[v]
        if any(line[0]*lines[w][1] == line[1]*lines[w][0] for w in represented):
            return False
        positions = {w: meeting(lines, v, w) for w in represented}
        if not separate(positions, blocks, SIDE.axis(line)):
            return False
    return True


def normalized(line, fixed_coordinate):
    i = 1-fixed_coordinate
    return line[i] / F(line[fixed_coordinate]), line[2] / F(line[fixed_coordinate])


def regular_near(limit, placed, keep, pin=None):
    """Select near a line, or near it in a pencil through a prescribed point."""
    axis = int(not limit[0])
    other = 1-axis
    slope, offset = normalized(limit, axis)
    forbidden_directions = {normalized(line, axis)[0] for line in placed.values() if line[axis]}
    vertices = {meeting(placed, u, v) for u, v in combinations(placed, 2)}
    if pin is not None:
        assert dot(limit, pin) == 0 and pin not in vertices
        # Each old crossing can forbid a slope of a line through the pin.
        forbidden_directions.update(
            -(p[axis]-pin[axis]) / (p[other]-pin[other])
            for p in vertices if p[other] != pin[other]
        )
    for step in count(4):
        size = F(1, 2**step)
        offsets = [size*F(j,len(forbidden_directions)+2)
                   for j in range(1,len(forbidden_directions)+2)]
        a = next(slope+d for d in offsets if slope+d not in forbidden_directions)
        if pin is not None:
            b = -pin[axis] - a*pin[other]
        else:
            bad = {-p[axis] - a*p[other] for p in vertices}
            b = next(offset+size*F(j,len(bad)+2) for j in range(1,len(bad)+2)
                     if offset+size*F(j,len(bad)+2) not in bad)
        raw = (F(1), a, b) if axis == 0 else (a, F(1), b)
        if keep(raw):
            assert all(dot(raw, p) for p in vertices)
            return raw


def distinct_anchor(block, background):
    if len(block) == 2:
        return meeting(background, *block)
    assert len(block) == 1
    name = block[0]
    a,b,c = background[name]
    for i in count():
        p = (F(i), -(a*i+c)/F(b)) if b else (F(-c,a), F(i))
        if all(dot(line,p) for v,line in background.items() if v != name):
            return p


def inside_halfplanes(bounds, placed):
    """Find an open admissible joint point away from all old lines."""
    receivers = tuple(sorted({u for u, _, _ in bounds}))
    if len(receivers) == 2:
        start = meeting(placed, *receivers)
    elif receivers:
        a,b,c = placed[receivers[0]]
        start = (F(0),F(-c,b)) if b else (F(-c,a),F(0))
    else:
        start = F(0), F(0)
    for k in count(2):
        t = F(1,2**k)
        p = plus(start, (t,t*t))
        if (all(s*(dot(placed[u],p)-value) < 0 for u,value,s in bounds)
                and all(dot(line,p) for line in placed.values())):
            return p


def insert_matching(profile, background):
    active = [v for v, blocks in profile.items() if is_split(blocks)]
    active_set = set(active)
    assert set(background) == set(profile)-active_set and generic(background)
    adjacent = {v: [w for block in profile[v] for w in block if w in active_set] for v in active}
    assert all(len(neighbors) <= 1 for neighbors in adjacent.values())
    placed = dict(background)
    controls = []
    for v in active:
        if v in placed:
            continue
        if not adjacent[v]:
            a,b = (distinct_anchor(block, background) for block in profile[v])
            placed[v] = regular_near(through(a,b), placed,
                                     lambda line: orders_valid(profile, placed | {v: line}))
            continue
        w = adjacent[v][0]
        bounds = []
        pivots = {}
        for u, neighbor in ((v,w),(w,v)):
            co_block = next(b for b in profile[u] if neighbor in b)
            opposite = next(b for b in profile[u] if neighbor not in b)
            pivot = distinct_anchor(opposite, background)
            pivots[u] = pivot
            if len(co_block) == 2:
                companion = next(q for q in co_block if q != neighbor)
                value = dot(background[companion], pivot)
                assert value
                bounds.append((companion, value, 1 if value > 0 else -1))
        pin = inside_halfplanes(bounds, placed)

        def row_accepts(label, other, line):
            locations = {receiver: meeting(placed | {label: line}, receiver, label)
                         for group in profile[label] for receiver in group if receiver != other}
            locations[other] = pin
            return separate(locations, profile[label], SIDE.axis(line))

        for u, other in ((v,w),(w,v)):
            placed[u] = regular_near(through(pivots[u],pin), placed,
                                     lambda line: row_accepts(u, other, line), pin)
        assert meeting(placed, v, w) == pin
        controls.append({"joined": [str(i) for i in pin],
                         "same_pivot": pivots[v] == pivots[w],
                         "bound_values": [str(value) for _,value,_ in bounds]})
    assert generic(placed) and orders_valid(profile, placed)
    return placed, controls


def block_components(profile):
    active = tuple(v for v, blocks in profile.items() if is_split(blocks))
    nodes = [(v,i) for v in active for i in range(2)]
    at = {(v,w): (v,i) for v,i in nodes for w in profile[v][i]}
    graph = {n: set() for n in nodes}
    for (v,w), key in at.items():
        if w in active:
            graph[key].add(at[w,v])
    comp, receivers = {}, []
    for n in nodes:
        if n in comp:
            continue
        identifier = len(receivers)
        members = {n}
        pending = [n]
        while pending:
            vertex = pending.pop()
            for v in graph[vertex]-members:
                members.add(v)
                pending.append(v)
        for v in members:
            comp[v] = identifier
        ports = [w for v,i in members for w in profile[v][i] if w not in active]
        assert len(ports) <= 2
        receivers.append(tuple(sorted(set(ports))))
    return active, comp, at, receivers


def center_spaces(receivers, free):
    spaces = []
    for row in receivers:
        if len(row) == 2:
            spaces.append((meeting(free,*row), ()))
        elif len(row) == 1:
            a,b,c = free[row[0]]
            origin = (F(0),F(-c,b)) if b else (F(-c,a),F(0))
            spaces.append((origin, ((b,-a),)))
        else:
            spaces.append(((F(0),F(0)), ((1,0),(0,1))))
    return spaces


class Centers:
    def __init__(self, spaces):
        self.origin = [p for p,_ in spaces]
        self.directions = {(i,j): v for i,(_,directions) in enumerate(spaces)
                           for j,v in enumerate(directions)}
        self.by_center = [tuple(k for k in self.directions if k[0] == i)
                          for i in range(len(spaces))]
        self.constraints = []

    def require_nonzero(self, name, scope, expression):
        parameters = tuple(sorted({k for i in scope for k in self.by_center[i]}))
        self.constraints.append((name, scope, parameters, expression))

    def point(self, center, values):
        result = self.origin[center]
        for k in self.by_center[center]:
            result = plus(result, scaled(values[k], self.directions[k]))
        return result

    def nonzero_after(self, check, assigned):
        _name, scope, parameters, expression = check
        unassigned = [p for p in parameters if p not in assigned]
        for samples in product(range(3), repeat=len(unassigned)):
            values = assigned | dict(zip(unassigned,samples,strict=True))
            if expression(*(self.point(center, values) for center in scope)):
                return True
        return False

    def solve(self):
        chosen = {}
        for check in self.constraints:
            if not self.nonzero_after(check, chosen):
                return None, check[0]
        for variable in self.directions:
            affected = [c for c in self.constraints if variable in c[2]]
            for value in range(2*len(affected)+1):
                partial = chosen | {variable: value}
                if all(self.nonzero_after(check, partial) for check in affected):
                    chosen = partial
                    break
            else:
                raise ValueError("polynomial avoidance ran out of samples")
        return [self.point(i,chosen) for i in range(len(self.origin))], None


def signed_area(p,q,r):
    return determinant((*p,1),(*q,1),(*r,1))


def transverse_limits(profile, free):
    active, comp, at, receivers = block_components(profile)
    solver = Centers(center_spaces(receivers, free))
    for v in active:
        a,b = (comp[v,i] for i in range(2))
        solver.require_nonzero(f"two-centers:{v}", (a,b),
                               lambda p,q: (p[0]-q[0])**2+(p[1]-q[1])**2)
        for i, block in enumerate(profile[v]):
            own, other = comp[v,i],comp[v,1-i]
            for w in block:
                if w not in active:
                    solver.require_nonzero(f"free-parallel:{v}:{w}", (other,),
                                           lambda p, line=free[w]: dot(line,p))
                elif v < w:
                    other_w = comp[w,1-at[w,v][1]]
                    solver.require_nonzero(f"active-parallel:{v}:{w}", (own,other,other_w),
                                           signed_area)
    p, failure = solver.solve()
    if p is None:
        return None, failure
    lines = {v: through(*(p[comp[v,i]] for i in (0,1))) for v in active}
    return lines, None


def insert_transverse(profile, free):
    assert generic(free)
    limits, failure = transverse_limits(profile, free)
    if limits is None:
        return None, failure
    assert orders_valid(profile, free | limits)
    placed = dict(free)
    for v, limit in limits.items():
        placed[v] = regular_near(limit, placed,
                                 lambda line: orders_valid(profile, limits | placed | {v: line}))
    assert generic(placed) and orders_valid(profile, placed)
    return placed, None


def literal(profile, lines):
    names = {v:chr(0x41+i) for i,v in enumerate(profile)}
    named_lines = {names[v]:line for v,line in lines.items()}
    points = {}
    rows = {}
    padding = 0
    for v, blocks in profile.items():
        if not blocks:
            blocks = ((),)
        support = names[v]
        rows[support] = []
        for block in blocks:
            contacts = []
            for w in block:
                assert any(v in block_w for block_w in profile[w])
                name = "".join(sorted((support,names[w])))
                points[name] = meeting(lines,v,w)
                contacts.append(name)
            rows[support].append(tuple(contacts))
        if len(blocks) == 1:
            a,b,c = named_lines[support]
            while len(rows[support][0]) < 2:
                for i in count():
                    p = (F(i),-(a*i+c)/F(b)) if b else (F(-c,a),F(i))
                    if p not in points.values() and all(
                        dot(line,p) for name,line in named_lines.items() if name != support
                    ):
                        break
                key = "private-" + support + str(len(rows[support][0]))
                points[key] = p
                rows[support][0] += (key,)
                padding += 1
    points = SIDE.add_gap_points(rows, named_lines, points)
    rank = max(len(block)+2*(len(parts)==2) for parts in rows.values() for block in parts)
    expected = (len(points),sum(map(len,rows.values())),rank,padding)
    assert rank <= 4
    GEOMETRY["record_geometry"](rows,points,named_lines,expected)
    return {"supports": len(lines), "points": expected[0], "segments": expected[1],
            "literal_pairs": expected[0]*expected[1]}


def parabola_lines(labels):
    return {name: (F(i),F(-1),F(i*i)) for i,name in enumerate(labels,1)}


def merge(profile, free_rows):
    return profile | {v: (tuple(B),) for v,B in free_rows.items()}


def pair_cases():
    same = merge({"P": (("Q","A"),("U","V")), "Q": (("P","A"),("U","V"))},
                 {v: ("P","Q") for v in "AUV"})
    fixed_same = parabola_lines("AUV")
    geometry, info = insert_matching(same, fixed_same)
    assert info[0]["same_pivot"]
    failure = transverse_limits(same, fixed_same)[1]
    assert failure == "active-parallel:P:Q"
    constrained = {"P": (("Q","A"),("C","D")), "Q": (("P","A"),("E","F"))}
    opposite = merge(constrained, {"A": ("P","Q"),"C":("P",),"D":("P",),
                                   "E":("Q",),"F":("Q",)})
    fixed_opposite = {"A": (0,1,0), "C": (1,-1,1), "D": (-2,-1,4),
                      "E": (3,-1,-2), "F": (-4,-1,1)}
    assert generic(fixed_opposite)
    restored, bounds = insert_matching(opposite, fixed_opposite)
    a,b = map(F,bounds[0]["bound_values"])
    assert a*b < 0
    return {"coincident_limits": literal(same,geometry) | info[0] | {"transverse_failure": failure},
            "same_receiver_opposite_levels": literal(opposite,restored) | bounds[0]}


def cycle_profile(size):
    active = tuple(f"p{i}" for i in range(size))
    receivers = tuple((f"a{i}",f"b{i}") for i in range(size))
    rows = {
        v: ((active[(i-1)%size],receivers[(i-1)%size][1]),
            (active[(i+1)%size],receivers[i][0]))
        for i,v in enumerate(active)
    }
    free = {v: (owner,) for i,(a,b) in enumerate(receivers)
            for v,owner in ((a,active[i]),(b,active[(i+1)%size]))}
    return merge(rows,free), parabola_lines(free)


def band_modules(size):
    assert size >= 4 and size%2 == 0
    rows, free_rows, modules = {}, {}, []
    for t in range(size):
        A = [f"x{t}-{i}" for i in range(3)]
        B = [f"y{t}-{i}" for i in range(4)]
        modules.append((*A,*B))
        for v, paired in zip(A,((0,1,2,3),(0,2,1,3),(0,3,1,2)),strict=True):
            a,b,c,d = (B[i] for i in paired)
            rows[v] = ((a,b),(c,d))
        for j,v in enumerate(B):
            neighbor = f"y{(t+(-1 if j<2 else 1))%size}-{(j+2)%4}"
            free_rows[v] = (*A,neighbor)
    return merge(rows,free_rows), parabola_lines(free_rows), modules


def verify_connectivity(profile, module_count, modules):
    colors = {}
    for i, group in enumerate(modules):
        for j,v in enumerate(group):
            colors[v] = (i+(j>=3))%2
    neighbors = {v: set(w for row in blocks for w in row) for v,blocks in profile.items()}
    for v,adjacent in neighbors.items():
        assert len(adjacent) <= 4 and all(colors[w] != colors[v] for w in adjacent)
    def reaches_after(removed):
        unseen = set(profile)-set(removed)
        pending = [unseen.pop()]
        while pending:
            fresh = neighbors[pending.pop()] & unseen
            pending.extend(fresh)
            unseen -= fresh
        return not unseen
    cuts = 0
    for k in range(3):
        for cut in combinations(neighbors,k):
            assert reaches_after(cut)
            cuts += 1
    assert len(modules) == module_count and all(len(group) == 7 for group in modules)
    return cuts


def max_face(lines):
    projective = lines | {"infinity": (0,0,1)}
    by_cell = CHART["chart_cells"](projective)
    def adjacent(s, i):
        return tuple(c*(-1 if j==i else 1)*(-1 if i==0 else 1) for j,c in enumerate(s))
    counts = [sum(adjacent(s,i) in by_cell for i in range(len(s))) for s in by_cell]
    return max(counts), len(counts)


def main():
    pairs = pair_cases()
    paths = {}
    for size in (4,9,16):
        profile, free = cycle_profile(size)
        lines, failure = insert_transverse(profile,free)
        assert failure is None
        assert all(lines[v] == line for v,line in free.items())
        paths[size] = literal(profile,lines)
    bundles = {}
    for size in (4,8):
        profile, free, groups = band_modules(size)
        lines, _ = insert_matching(profile,free)
        cuts = verify_connectivity(profile,size,groups)
        bundles[size] = literal(profile,lines) | {"connected_after_cuts": cuts,
                                                 "minimum_omitted_in_any_face": size}
        if size == 4:
            size_of_face, cells = max_face(lines)
            assert size_of_face <= len(lines)+1-size
            bundles[size] |= {"witness_largest_projective_face": size_of_face,
                              "projective_cells": cells}
    print(json.dumps({"matching": pairs,"transverse": paths,"large_face_controls": bundles},
                     indent=2,sort_keys=True))


if __name__ == "__main__":
    main()

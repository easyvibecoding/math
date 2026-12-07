"""Reconstruct private trees from finite unions of open contact regions."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, count, product
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE/"adjacent-quartics.py"))
T,G = A["T"],A["G"]
cross,meet,value,sign,scale,plus,normalized = (A[v] for v in
    ("cross","meet","value","sign","scale","plus","normalized"))
strict_point,bet = A["inhomogeneous"],runpy.run_path(str(HERE/"chord_windows.py"))["between"]


@dataclass(frozen=True)
class Target:
    line: tuple | None
    rows: tuple
    child: object = None


@dataclass
class Trace:
    rows: tuple
    sample: tuple
    cone: tuple
    choices: dict
    order: tuple | None


def interval(shape,p):
    if shape.line is not None:
        q = meet({"p":p,"a":shape.line},"p","a")
        if not all(value(row,(*q,Q(1)))>0 for row in shape.rows):
            return None
        return ((q[1],shape.line),(q[1],shape.line))
    lo,hi = [],[]
    for row in shape.rows:
        if not any(row[:2]):
            if row[2]<=0:
                return None
            continue
        rate = cross(p,row)[2]
        assert rate
        q = meet({"p":p,"a":row},"p","a")
        (lo if rate>0 else hi).append((q[1],row))
    first,last = max(lo,default=None),min(hi,default=None)
    if first is not None and last is not None and first[0]>=last[0]:
        return None
    return first,last


def span_bounds(order,limits):
    first,last = order
    lows = [limits[v][0] for v in first if v in limits and limits[v][0] is not None]
    highs = [limits[v][1] for v in last if v in limits and limits[v][1] is not None]
    return max(lows,default=None),min(highs,default=None)


def chamber_rows(choices):
    boundary = {normalized(row,False) for shape in choices.values()
                for row in (*shape.rows,*(() if shape.line is None else (shape.line,)))}
    forms = set(A["COORDINATES"])
    forms |= {(b,-a,Q(0)) for a,b,_ in boundary}
    forms |= {cross(u,v) for u,v in combinations(sorted(boundary),2)}
    linear = sorted({normalized(row,False) for row in forms if any(row)})
    seen = set()
    for b,c in T["affine_samples"](linear):
        p = (Q(1),b,c)
        signs = tuple(sign(value(row,p)) for row in linear)
        if signs not in seen:
            seen.add(signs)
            yield p,linear,signs


def cone_patches(ends,guard):
    for u,v in A["permutations2"](ends):
        block = (u,scale(-1,v))
        if guard is not None:
            block += (guard,)
        if strict_point(block) is not None:
            yield tuple(sorted({normalized(row) for row in block if any(row[:2])}))


def add_patch(pieces,trace):
    # Strict linear feasibility suffices for containment of open
    # full-dimensional intersections of half-planes.
    def subset(left,right):
        return all(row in left or strict_point((*left,scale(-1,row))) is None
                   for row in right)
    if trace.rows in pieces or any(subset(trace.rows,old) for old in pieces):
        return
    for old in tuple(pieces):
        if subset(old,trace.rows):
            del pieces[old]
    pieces[trace.rows] = trace


def compile_return(blocks,options,parent=None,first_only=False):
    pieces = {}
    orders = (blocks,blocks[::-1]) if G["is_split"](blocks) else (None,)
    labels = tuple(sorted(options))
    for shapes in product(*(options[v] for v in labels)):
        choices = dict(zip(labels,shapes,strict=True))
        for p,forms,signs in chamber_rows(choices):
            limits = {v:interval(shape,p) for v,shape in choices.items()}
            if any(v is None for v in limits.values()):
                continue
            ends = None
            for order in orders:
                guard = None
                if order is not None:
                    left,right = span_bounds(order,limits)
                    if left is not None and right is not None and left[0]>=right[0]:
                        continue
                    if parent in order[0] and right is not None:
                        guard = scale(-sign(cross(p,right[1])[2]),right[1])
                    if parent in order[1] and left is not None:
                        guard = scale(sign(cross(p,left[1])[2]),left[1])
                if first_only:
                    return Trace((),p,(),choices,order)
                if ends is None:
                    ends = A["rays"]([scale(s,row) for s,row in zip(signs,forms,strict=True)])
                for rows in cone_patches(ends,guard):
                    add_patch(pieces,Trace(rows,p,ends,choices,order))
    return [pieces[row] for row in sorted(pieces)]


def pencil_line(cone,r,parent_line):
    line = A["interior"](cone,r)
    if parent_line is not None and not any(cross(line,parent_line)):
        for a,b,e in A["oriented_pairs"](cone):
            if value(a,r)>0>value(b,r):
                edge = cross(e,r)
                if any(cross(edge,parent_line)):
                    return plus(line,edge)
        raise AssertionError("a full-dimensional cone cuts an open pencil")
    return line


def unfold(profile,label,trace,point=None,parent_line=None,parent=None):
    line = trace.sample if point is None else pencil_line(trace.cone,point,parent_line)
    limits = {v:interval(shape,line) for v,shape in trace.choices.items()}
    assert all(v is not None for v in limits.values())
    if point is not None:
        token = (point[1],())
        limits[parent] = token,token
    cut = None
    if trace.order is not None:
        low,high = span_bounds(trace.order,limits)
        cut = bet(low[0] if low else None,high[0] if high else None)
        assert cut is not None
    out = {label:line}
    used = {limits[v][0][0] for v,t in trace.choices.items() if t.line is not None}
    if point is not None:
        used.add(point[1])
    for u,shape in trace.choices.items():
        if shape.child is None:
            continue
        lower,upper = (b[0] if b is not None else None for b in limits[u])
        if cut is not None:
            if u in trace.order[0]:
                upper = cut if upper is None else min(upper,cut)
            else:
                lower = cut if lower is None else max(lower,cut)
        y = bet(lower,upper,used)
        assert y is not None
        used.add(y)
        x = -(line[1]*y+line[2])/line[0]
        r = (x,y,Q(1))
        assert all(value(row,r)>0 for row in shape.rows)
        out.update(unfold(profile,u,shape.child,r,line,label))
    return out


def solve_tree(profile,windows,old,root):
    seen,counted = set(),{}
    def compile_node(u,parent):
        assert u not in seen
        seen.add(u)
        options = {}
        for v in sum(profile[u],()):
            if v!=parent:
                if v in old:
                    options[v] = [Target(old[v],windows.get((u,v),()))]
                else:
                    options[v] = [Target(None,piece.rows,piece) for piece in compile_node(v,u)]
        result = compile_return(profile[u],options,parent,first_only=parent is None)
        counted[u] = 1 if isinstance(result,Trace) else len(result)
        return result
    found = compile_node(root,None)
    if not found:
        return None,counted
    lines = old|unfold(profile,root,found)
    assert G["orders_valid"](profile,lines)
    goal = dict(old)
    for u in sorted(seen):
        for k in count(1):
            trial = goal|{u:(Q(1),Q(k),Q(k*k+1))}
            if G["generic"](trial):
                goal = trial
                break
    for k in count(1):
        t = Q(1,2**k)
        trial = old|{u:plus(scale(1-t,lines[u]),scale(t,goal[u])) for u in seen}
        if G["generic"](trial) and G["orders_valid"](profile,trial) and all(
                all(value(row,(*meet(trial,u,v),Q(1)))>0 for row in bounds)
                for (u,v),bounds in windows.items()):
            return trial,counted


def leaf_control():
    line_a,line_b = (Q(0),Q(1),Q(0)),(Q(1),Q(0),Q(0))
    options = {"A":[Target(line_a,((Q(1),Q(0),Q(-1)),))],
               "B":[Target(line_b,((Q(0),Q(1),Q(-1)),))]}
    pieces = compile_return((("Q",),("A","B")),options,"Q")
    left = (Q(-1),Q(5,2),Q(1))
    right = (Q(5,2),Q(-1),Q(1))
    center = (Q(3,4),Q(3,4),Q(1))
    for p in (left,right,center):
        assert any(all(value(row,p)>0 for row in piece.rows) for piece in pieces)==(p!=center)
    boundary = [row for piece in pieces for row in piece.rows]
    boundary += [(Q(1),Q(0),Q(0)),(Q(1),Q(0),Q(-1)),
                 (Q(0),Q(1),Q(0)),(Q(0),Q(1),Q(-1))]
    for x,y in T["affine_samples"]([(c,a,b) for a,b,c in boundary]):
        p = (x,y,Q(1))
        kept = any(all(value(row,p)>0 for row in piece.rows) for piece in pieces)
        assert kept==((x<0 and y>1) or (x>1 and y<0))
    return {"pieces":[p.rows for p in pieces],"outside_returns":[left,right],"false_convex_return":center}



def branching_control(nested=False):
    profile = {"Q":(("I","J"),("K","H"))}
    fixed = {"H":(Q(1),Q(1),Q(-9))}
    windows = {}

    def put_leaf(u,a,b,parent,target,tilt=1):
        for k in count(3):
            e,f = (Q(1),Q(k)),(Q(tilt),Q(k+1))
            o = plus(target,plus(e,scale(Q(-5,2),f)))
            vx,vy = plus(o,e),plus(o,f)
            trial = fixed|{a:G["through"](o,vx),b:G["through"](o,vy)}
            if G["generic"](trial):
                fixed.update(trial)
                break
        for v,d,coord in ((a,e,(Q(-1),Q(0),Q(-1))),(b,f,(Q(-1),Q(-1),Q(0)))):
            windows[u,v] = (T["from_values"](coord,(o,vx,vy)),)
            profile[v] = ((v+"1",),(v+"2",u))
            for index in (1,2):
                label = v+str(index)
                point = plus(o,scale(index,d))
                for m in count(2):
                    candidate = fixed|{label:G["through"](point,(Q(m),Q(m*m+3)))}
                    if G["generic"](candidate):
                        fixed.update(candidate)
                        break
                profile[label] = ((v,),)
        profile[u] = ((parent,),(a,b))

    for j,u in enumerate("IJK"):
        put_leaf(u,"ABC"[j],"DEF"[j],"Q",(Q((0,2,6)[j]),Q(0)))
    if nested:
        put_leaf("L","G","N","K",(Q(6),Q(1)),tilt=2)
        profile["K"] = (("Q","L"),("C","F"))
    profile["H"] = (("Q",),)
    draw,counts = solve_tree(profile,windows,fixed,"Q")
    assert draw is not None
    return {"profile":profile,"fixed":fixed,"lines":draw,"messages":counts,**G["literal"](profile,draw)}


def blocked_transversal():
    fixed = T["point_leaves"]("Q",[Q(1,3)]*3)
    sides = T["SIDES"]
    profile = {v:((sides[i-1],"P"),(sides[(i+1)%3],"Q"+str(i))) for i,v in enumerate(sides)}
    profile |= {"Q"+str(i):((v,),) for i,v in enumerate(sides)}
    profile["P"] = (tuple(sides),)
    windows = {}
    for i,v in enumerate(sides):
        row = tuple(Q(1,3)-int(j==(i+1)%3) for j in range(3))
        windows["P",v] = (T["from_values"](row,T["FRAME"]),)
    rejected,counts = solve_tree(profile,windows,fixed,"P")
    assert rejected is None
    return {"profile":profile,"fixed":fixed,"messages":counts,
            "certificate":"the three cyclic ratios would each have absolute value below one"}


def curved_two_port_control():
    first_lo,first_hi = Q(1,5),Q(1,4)
    second_lo,second_hi = Q(2,3),Q(3,4)
    records = []
    for c in (Q(2,5),Q(1,2),Q(3,5)):
        cut = first_lo*(1-c)/(second_hi-c)
        for b in (cut-Q(1,100),cut,cut+Q(1,100)):
            limit = b*(second_hi-c)-first_lo*(1-c)
            u,v = 1/b,1/(1-c)
            affine = 1-first_lo*u-(1-second_hi)*v
            assert sign(affine)==sign(limit)
            row = {"b":b,"c":c,"boundary":cut,"limiting_expression":limit,
                   "reciprocal_coordinates":[u,v],"linear_slack":affine}
            if limit>0:
                eps = min(first_hi-first_lo,second_hi-second_lo,limit/(b+1-c))/2
                a,d = first_lo+eps,second_hi-eps
                determinant = a*(1-c)+b*(c-d)
                t_left,t_right = (1-c)*(a-d)/determinant,b*(a-d)/determinant
                assert t_left>1 and t_right>1
                row |= {"a":a,"d":d,"mutual_parameters":[t_left,t_right]}
            records.append(row)
    return records

def replay():
    return {"nonconvex":leaf_control(),"branching":branching_control(),
            "nested":branching_control(nested=True),"negative":blocked_transversal(),
            "curved_two_port":curved_two_port_control()}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

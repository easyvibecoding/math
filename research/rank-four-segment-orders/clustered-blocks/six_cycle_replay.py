"""Exact local certificates for the six-step extension of short block cycles."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
import json
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
prior=runpy.run_path(str(HERE/"replay.py"))
contact_carrier,edge,line,literal=(prior[name] for name in ("contact_carrier","edge","line","literal"))
make_generic,orders_valid,read_back=(prior[name] for name in ("make_generic","orders_valid","read_back"))
separated_orders,short_cycle_decision,verify_intersections=(
    prior[name] for name in ("separated_orders","short_cycle_decision","verify_intersections"))
from chord_windows import strict_point


def pairs(walk, closed=True):
    tail = walk[1:] + walk[:1] if closed else walk[1:]
    return {edge(a,b) for a,b in zip(walk,tail)}


def blocks_from_walks(walks):
    blocks=defaultdict(list)
    edges=set()
    for walk,closed in walks:
        used=pairs(walk,closed)
        if edges & used:
            raise ValueError("different blocks reuse a marked edge")
        edges.update(used)
        for i,v in enumerate(walk):
            row=walk[i-1:i] + walk[i+1:i+2]
            if closed and i==0:
                row+=walk[-1]
            if closed and i==len(walk)-1:
                row+=walk[0]
            blocks[v].append(tuple(row))
    return {v:tuple(groups+[()]*(2-len(groups))) for v,groups in blocks.items()},edges


def checked(lines, blocks, edges, fixed=None):
    if not orders_valid(lines,edges,blocks):
        raise ValueError("the frame violates the intended block order")
    # Change chart while selecting generic coefficients, and map back exactly.
    shear=next(s for s in range(len(lines)+1) if all(b-a*s for a,b,_ in lines.values()))
    chart={v:(F(a),F(b-a*shear),F(c)) for v,(a,b,c) in lines.items()}

    def back(values):
        return {v:(a,b+a*shear,c) for v,(a,b,c) in values.items()}

    fixed=fixed or {}
    generic=back(make_generic(chart,lambda x: orders_valid(back(x),edges,blocks),fixed))
    for v,row in fixed.items():
        if generic[v]!=row:
            raise ValueError("a fixed support changed")
    drawing=literal(generic,edges,{v:tuple(g for g in rs if g) for v,rs in blocks.items()})
    return drawing,read_back(drawing)


PATHS = {
    "ACEBD": ((8,-13),(-1,-7),(17,-15),(10,-3),(21,-16)),
    "ADBEC": ((9,-13),(5,-7),(10,-18),(-22,-5),(1,-22)),
    "BDACE": ((8,-13),(-1,-7),(17,-15),(10,-3),(21,-16)),
    "BDAEC": ((9,-13),(5,-7),(10,-18),(-22,-5),(1,-22)),
    "BECAD": ((19,-11),(-20,-8),(-14,-17),(7,-22),(2,-1)),
    "CADBE": ((-14,4),(-13,10),(8,-5),(12,-21),(7,-7)),
    "CAEBD": ((-14,4),(-13,10),(8,-5),(12,-21),(7,-7)),
}
CYCLE_AND_PATH = {
    "ACEBD": ((4,20),(17,-5),(-2,-4),(-19,-6),(22,4)),
    "ADBEC": ((7,18),(2,11),(-7,-1),(20,15),(3,-16)),
    "BDACE": ((18,16),(-3,18),(1,-15),(-24,5),(24,-8)),
    "BECAD": ((-15,-9),(-14,20),(-21,9),(21,-5),(-2,-2)),
    "CADBE": ((-9,4),(23,-9),(-18,6),(-13,-19),(20,-20)),
}


def five_profiles():
    cases={}
    for red_closed,table in ((False,PATHS),(True,CYCLE_AND_PATH)):
        expected={"".join(blue) for blue in permutations("ABCDE") if blue<blue[::-1]
                  and not pairs(blue,False)&pairs("ABCDE",red_closed)}
        if set(table)!=expected:
            raise ValueError("incomplete five-support table")
        for blue,coeffs in sorted(table.items()):
            lines={v:(a,1,c) for v,(a,c) in zip("ABCDE",coeffs,strict=True)}
            red="ABCDE" if red_closed else "ABCDEU"
            axes={"V":(1,0,0)}
            if not red_closed:
                axes["U"]=(0,1,0)
            lines.update(axes)
            hits=verify_intersections(lines)
            ports={"V":[hits["V"][blue[0]][1],hits["V"][blue[-1]][1]]}
            if not red_closed:
                ports["U"]=[hits["U"][a][0] for a in "AE"]
            if not red_closed and not all(x>0 for row in ports.values() for x in row):
                raise ValueError("a boundary mark is outside its positive ray")
            blocks,edges=blocks_from_walks(((red,True),(blue+"V",True)))
            full=literal(lines,edges,{v:tuple(g for g in r if g) for v,r in blocks.items()})
            name=("cycle_" if red_closed else "path_")+blue
            cases[name]={"coefficients":lines,"point_segment_pairs":read_back(full),
                         "boundary_marks": {v:list(map(str,row)) for v,row in ports.items()}}
    return cases


def six_profiles():
    red="ABCDEF"
    rows={}
    for tail in permutations(red[1:]):
        if tail>=tail[::-1]:
            continue
        blue="A"+"".join(tail)
        if pairs(red)&pairs(blue):
            continue
        blocks,edges=contact_carrier((red,blue))
        witness=separated_orders(blocks,edges)
        decision=short_cycle_decision(blocks,edges,max_length=6)
        if not witness["orders"] or not decision["realizable"]:
            raise ValueError("a hexagon profile lacked a separator")
        rows[blue]=witness | {"decision":decision}
    if len(rows)!=3:
        raise ValueError("incorrect hexagon profile count")
    return rows


FRAMES={
    "ACBD": ({"A":(0,1,0),"B":(-1,1,8),"C":(-2,1,8),"D":(-3,1,0)},
             {"A":(50,0),"B":(-50,-58),"C":(50,92),"D":(-50,-150)}),
    "ABCD": ({"A":(-2,1,8),"B":(0,1,0),"C":(-3,1,0),"D":(-1,1,8)},
             {"A":(50,92),"B":(50,0),"C":(-50,-150),"D":(-50,-58)}),
}


def signed_area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def affine_coordinates(a,b,c,p):
    area=signed_area(a,b,c)
    return F(signed_area(p,b,c),area),F(signed_area(a,p,c),area),F(signed_area(a,b,p),area)


def frame_order(target):
    for order in FRAMES:
        corners=[target[v] for v in order]
        turns=[signed_area(corners[i-1],corners[i],corners[(i+1)%4]) for i in range(4)]
        if all(t>0 for t in turns) or all(t<0 for t in turns):
            return order
    return None


def frame_lift(target):
    order=frame_order(target)
    if order is None:
        raise ValueError("frame must be strictly convex with the two pairs adjacent")
    supports,source=FRAMES[order]
    a,b,c,d="ABCD"
    source_frame=[source[v] for v in (a,b,c)]
    target_frame=[target[v] for v in (a,b,c)]
    weights=[v/u for u,v in zip(affine_coordinates(*source_frame,source[d]),
                               affine_coordinates(*target_frame,target[d]),strict=True)]
    if not all(w>0 for w in weights):
        raise ValueError("a projective denominator can vanish in the hull")

    def transform(p):
        coeffs=[v*w for v,w in zip(affine_coordinates(*source_frame,p),weights,strict=True)]
        norm=sum(coeffs)
        if norm<=0:
            raise ValueError("nonpositive denominator on the frame")
        return tuple(sum(v*x for v,x in zip(coeffs,axis,strict=True))/norm
                     for axis in zip(*target_frame,strict=True))

    hits=verify_intersections(supports)
    for a,b in combinations("ABCD",2):
        x=hits[a][b]
        signs=[signed_area(source[u],source[v],x) for u,v in zip(order,order[1:]+order[0])]
        if not (all(s>0 for s in signs) or all(s<0 for s in signs)):
            raise ValueError("a corner escaped the open template hull")
    for a in "ABCD":
        if transform(source[a])!=target[a]:
            raise ValueError("wrong projective frame matching")
    lines={a:line(target[a],transform(hits[a][next(b for b in "ABCD" if a!=b)])) for a in "ABCD"}
    return order,lines


def four_port_lines(target):
    if any(signed_area(*triple)==0 for triple in combinations(target.values(),3)):
        raise ValueError("the four fixed ports need no three collinear")
    if frame_order(target) is not None:
        return frame_lift(target)
    for vertical,slope in (("ACBD","CDAB"),("CDAB","ACBD")):
        direction=strict_point(tuple((F(0),target[b][0]-target[a][0],target[b][1]-target[a][1])
                                     for a,b in zip(vertical,vertical[1:])))
        if direction is not None:
            break
    else:
        raise ValueError("neither of the two separating projections exists")
    return "projection "+vertical,projected_lines(target,vertical,slope,direction)


def projected_lines(target,vertical,slope,direction):
    u,v=map(F,direction)
    x={i:-v*a+u*b for i,(a,b) in target.items()}
    y={i:u*a+v*b for i,(a,b) in target.items()}
    existing=[i for i,v in enumerate(vertical) if v in target]
    for a,b in zip([-1]+existing,existing+[len(vertical)],strict=True):
        lo=y[vertical[a]] if a>=0 else min(y.values())-2
        hi=y[vertical[b]] if b<len(vertical) else max(y.values())+2
        for j in range(a+1,b):
            x[vertical[j]]=F(0)
            y[vertical[j]]=lo+F(j-a,b-a)*(hi-lo)
    order={a:i+1 for i,a in enumerate(slope)}
    radius=max(map(abs,x.values()))+1
    epsilon=min(abs(y[b]-y[a])/(2*(radius*abs(order[a]-order[b])+abs(order[a]*x[a]-order[b]*x[b])))
                for a,b in combinations(vertical,2))
    return {i:(u+epsilon*r*v,v-epsilon*r*u,epsilon*r*x[i]-y[i]) for i,r in order.items()}


def exact_ports(target, supports):
    exact_path_ports(supports,(("ABCD",False),("CADB",False)),
                     {(v,c):target[v] for c,path in enumerate(("ABCD","CADB"))
                      for v in (path[0],path[-1])})


def exact_path_ports(supports, walks, target):
    hits=verify_intersections(supports)
    for (a,_),(x,y) in target.items():
        u,v,w=supports[a]
        if u*x+v*y+w:
            raise ValueError("the output missed a prescribed port")
    for a,(_,v,_) in supports.items():
        axis=0 if v else 1
        rows=[]
        for color,(walk,closed) in enumerate(walks):
            j=walk.index(a)
            if closed:
                adjacent=walk[j-1]+walk[(j+1)%len(walk)]
            else:
                adjacent=walk[max(j-1,0):j]+walk[j+1:j+2]
            row=[hits[a][b][axis] for b in adjacent]
            if (a,color) in target:
                row.append(target[a,color][axis])
            rows.append(row)
        g,h=rows
        if not (max(g)<min(h) or max(h)<min(g)):
            raise ValueError("the fixed ports failed block separation")


def all_port_shapes():
    choices={
        "alternating_hull":{"A":(0,0),"D":(2,2),"C":(0,2),"B":(2,0)},
        "interior_red":{"A":(1,1),"D":(0,0),"C":(4,0),"B":(0,4)},
        "interior_blue":{"B":(1,1),"C":(0,0),"A":(4,0),"D":(0,4)},
    }
    out={}
    for name,target in choices.items():
        method,supports=four_port_lines(target)
        exact_ports(target,supports)
        out[name]={"ports":target,"method":method,
                   "coefficients":{a:list(map(str,row)) for a,row in supports.items()}}
    grid=[(i,j) for i in range(3) for j in range(3)]
    counts=defaultdict(int)
    for shape in combinations(grid,4):
        if any(signed_area(*triple)==0 for triple in combinations(shape,3)):
            continue
        for order in permutations(shape):
            target=dict(zip("ABCD",order,strict=True))
            method,supports=four_port_lines(target)
            # The strict order already holds if an incidental concurrence
            # remains. Choose a small exact pivot about each fixed port.
            supports=generic_port_lines(target,supports)
            exact_ports(target,supports)
            counts[method]+=1
    return out,dict(counts)


def generic_port_lines(target,supports,check=None,fixed=None):
    """Perturb directions around fixed ports inside the strict block orders."""
    if check is None:
        check=lambda lines: exact_ports(target,lines)
    fixed={} if fixed is None else fixed
    anchors=dict(target)
    crossings=verify_intersections(fixed)
    fixed_points={p for values in crossings.values() for p in values.values()}
    if fixed_points.intersection(anchors.values()):
        raise ValueError("a prescribed port is a crossing of retained supports")
    for name,(a,b,c) in supports.items():
        if name in anchors:
            continue
        p,q=(0,F(-c,b)) if b else (F(-c,a),0)
        forbidden=set(anchors.values())|fixed_points
        anchors[name]=next((p+b*i,q-a*i) for i in range(len(forbidden)+1)
                           if (p+b*i,q-a*i) not in forbidden)
    delta=F(1,8)
    # A direction can be forbidden by another port, by a previous line's
    # direction or by the crossing of two previous lines.
    n=len(supports)+len(fixed)-1
    while True:
        chosen=dict(fixed)
        for a, (u,v,_) in supports.items():
            p,q=anchors[a]
            for j in range(1+2*n+n*(n-1)//2):
                r,s=u-delta*j*v,v+delta*j*u
                row=(r,s,-r*p-s*q)
                if any(r*x+s*y+row[2]==0 for b,(x,y) in anchors.items() if a!=b):
                    continue
                try:
                    verify_intersections(chosen|{a:row})
                except ValueError:
                    continue
                chosen[a]=row
                break
        if len(chosen)==len(supports)+len(fixed):
            try:
                check(chosen)
            except ValueError:
                pass
            else:
                return chosen
        delta/=2


def sweep_orders(start, simultaneous=True):
    rank={v:i for i,v in enumerate(start)}

    def visit(current, history):
        history=history+(current,)
        if current==start[::-1]:
            yield history
            return
        forward=[j for j in range(3) if rank[current[j]]<rank[current[j+1]]]
        steps=[(j,) for j in forward]
        if simultaneous and 0 in forward and 2 in forward:
            steps.append((0,2))
        for step in steps:
            row=list(current)
            for j in step:
                row[j],row[j+1]=row[j+1],row[j]
            yield from visit(tuple(row),history)

    return visit(start,())


def five_disjoint_port_sweeps():
    red="ABCDE"
    orders=list(permutations(red))
    red_edges=pairs(red,False)
    out={}
    for blue in sorted(PATHS):
        ports=set(red[::4]+blue[::4])
        if len(ports)!=4:
            continue
        blue_edges=pairs(blue,False)
        frames={}
        for first in orders:
            rank={v:i for i,v in enumerate(first)}
            positive=[tuple(sorted(p,key=rank.__getitem__)) for p in red_edges]
            negative=[tuple(sorted(p,key=rank.__getitem__,reverse=True)) for p in blue_edges]
            for second in orders:
                desired={v:i for i,v in enumerate(second)}
                if all(desired[a]<desired[b] for a,b in positive+negative):
                    projection=tuple(v for v in first if v in ports)
                    frames.setdefault(projection,(first,second))
                    break
        checked=0
        for start in permutations(sorted(ports)):
            for sweep in sweep_orders(start):
                if not any(row in frames for row in sweep):
                    raise ValueError("a projection sweep missed all certified orders")
                checked+=1
        if checked!=672:
            raise ValueError("incorrect number of four-port projection sweeps")
        witnesses=[]
        port_labels=red[::4]+blue[::4]
        for points in (((0,0),(2,2),(0,2),(2,0)), ((0,0),(2,0),(0,2),(2,2)),
                       ((1,1),(0,0),(4,0),(0,4))):
            target=dict(zip(port_labels,points,strict=True))
            for frame,(first,second) in sorted(frames.items()):
                direction=strict_point(tuple((F(0),target[b][0]-target[a][0],target[b][1]-target[a][1])
                                             for a,b in zip(frame,frame[1:])))
                if direction is not None:
                    break
            else:
                raise ValueError("the fixture did not find an admissible projection")
            lines=projected_lines(target,first,second,direction)
            used={(a,c):target[a] for c,walk in enumerate((red,blue)) for a in (walk[0],walk[-1])}
            exact_path_ports(lines,((red,False),(blue,False)),used)
            witnesses.append({"ports":target,"orders":["".join(first),"".join(second)],
                              "lines":{a:list(map(str,row)) for a,row in lines.items()}})
        out[blue]={"port_orders":{"".join(k):["".join(p) for p in value]
                                 for k,value in frames.items()},"sweeps":checked,"fixed_port_controls":witnesses}
    if set(out)!={"BDAEC","BECAD","CAEBD"}:
        raise ValueError("incorrect disjoint five-support profiles")
    return out


def five_shared_and_cycle_ports():
    other_ports={"C":(0,4),"D":(0,3)}
    _,shared=four_port_lines(other_ports|{"A":(-3,0),"B":(3,0)})
    triple=projected_lines({"A":(3,0),"B":(5,0),"C":(0,4),"D":(1,0)},"CDAB","ACBD",(1,0))
    out={}
    for name,lines,cycle,ports in (
        ("shared_end",shared,False,{("A",0):(-4,0),("A",1):(4,0),("D",1):(0,4),("E",0):(0,3)}),
        ("cycle_and_path",triple,True,{("A",1):(7,0),("D",1):(0,4)}),
    ):
        lines={"A":(0,1,0)}|{q:lines[p] for p,q in zip("ABCD","BCDE",strict=True)}
        exact_path_ports(lines,(("ABCDE",cycle),("ACEBD",False)),ports)
        out[name]={"ports":{v+str(color):p for (v,color),p in ports.items()},
                   "lines":{a:list(map(str,row)) for a,row in lines.items()}}
    return out


def four_profiles():
    layouts={
        "two_corners_disjoint": ("UABCDW", "VCADBX", True, True,
            {"U":(-1,1,0),"W":(2,1,0),"V":(-3,1,36),"X":(4,1,-48)},
            {"A":(F(-1,5),F(-1,5)),"D":(F(-1,10),F(1,5)),
             "C":(12+F(1,15),F(1,5)),"B":(12+F(1,20),F(-1,5))}),
        "two_corners_shared_support": ("UABCDW", "VCADBU", True, True,
            {"U":(0,1,0),"W":(-2,1,0),"V":(-3,1,36)},
            {"A":(F(-1,7),0),"D":(F(1,10),F(1,5)),
             "C":(12+F(1,15),F(1,5)),"B":(12+F(1,7),0)}),
        "single_line_disjoint_corner": ("UABCD", "VCADBX", True, True,
            {"U":(1,0,2),"V":(-3,1,36),"X":(4,1,-48)},
            {"A":(-2,F(-1,5)),"D":(-2,F(1,5)),
             "C":(12+F(1,15),F(1,5)),"B":(12+F(1,20),F(-1,5))}),
        "one_mark_with_disjoint_corner": ("UABCD", "VCADBX", False, True,
            {"U":(1,0,2),"V":(-3,1,36),"X":(4,1,-48)},
            {"A":(-2,F(-1,5)),"D":(-2,F(1,5)),
             "C":(12+F(1,15),F(1,5)),"B":(12+F(1,20),F(-1,5))}),
    }
    red,_,_,_,fixed,frame=layouts["two_corners_disjoint"]
    layouts["two_corners_reversed_blue"]=(red,"XCADBV",True,True,fixed,
                                          frame|{"B":frame["C"],"C":frame["B"]})
    out={}
    for name,(red,blue,red_closed,blue_closed,fixed,frame) in layouts.items():
        blocks,edges=blocks_from_walks(((red,red_closed),(blue,blue_closed)))
        order,inside=frame_lift(frame)
        full,count=checked(fixed|inside,blocks,edges,fixed)
        out[name]={"walks":[red,blue],"closed":[red_closed,blue_closed],"frame": order,
                   "fixed":fixed,"full":full,"point_segment_pairs":count}
    axial={"U":(0,1,0),"W":(1,0,0)}
    inside={"A":(-2,1,11),"B":(4,1,8),"C":(-7,1,10),"D":(-5,1,1)}
    for closed in (True,False):
        red,blue="UABCD","WCADBU"
        blocks,edges=blocks_from_walks(((red,closed),(blue,True)))
        hit=verify_intersections(axial|inside)
        if not hit["U"]["B"][0]<0<min(hit["U"][v][0] for v in "AD"):
            raise ValueError("the three-ports-on-one-line template missed its sides")
        full,count=checked(axial|inside,blocks,edges,axial)
        out["shared_single_line" if closed else "shared_one_mark"]={
            "walks":[red,blue],"closed":[closed,True],"fixed":axial,"full":full,"point_segment_pairs":count}
    return out


def repeated_obstruction():
    root=Path(__file__).resolve().parent.parent
    five=runpy.run_path(str(root/"five_lines.py"))
    orders,total=five["wiring_orders"](5)
    red,blue="UABUCD","ACBD"
    blocks,edges=blocks_from_walks(((red,True),(blue,True)))
    labels=sorted(blocks)
    count=0
    for order in orders:
        for perm in permutations(labels):
            named={a:tuple(perm[j] for j in row) for a,row in zip(perm,order,strict=True)}
            if all(five["ordered_split"](named[v],row) for v,row in blocks.items()):
                raise ValueError("repeat obstruction admits a wiring sweep")
            count+=1
    if len(edges)!=10:
        raise ValueError("the repeat control must use all ten marked edges")
    try:
        short_cycle_decision(blocks,edges,max_length=6)
    except ValueError as error:
        excluded=str(error)
    else:
        raise ValueError("a repeated support was incorrectly covered by the no-repeat theorem")
    return {"walks":[red,blue],"wiring_sweeps":total,"labelled_order_tests":count,
            "outside_distinct_support_scope":excluded}


def main():
    examples,counts=all_port_shapes()
    print(json.dumps({"fixed_ports_examples":examples,"fixed_ports_grid":counts,
                      "four_support_frames":four_profiles(),"five_support_profiles":five_profiles(),
                      "disjoint_port_sweeps":five_disjoint_port_sweeps(),
                      "shared_and_cycle_fixed_ports":five_shared_and_cycle_ports(),
                      "six_support_profiles":six_profiles(),"repeated_support_obstruction":repeated_obstruction()},
                     sort_keys=True,indent=2))


if __name__=="__main__":
    main()

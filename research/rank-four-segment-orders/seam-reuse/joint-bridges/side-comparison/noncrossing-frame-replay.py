"""Exact fixed-input extensions of the noncrossing M/M/M frame."""

from fractions import Fraction as Q
from itertools import count
from pathlib import Path
import json
import runpy

HERE=Path(__file__).resolve().parent
T=runpy.run_path(str(HERE/"turn-replay.py"))
relay,side = T["relay"],T["side"]
det,sub = T["det"],T["sub"]


def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))


def scale(t,a):
    return tuple(t*x for x in a)


def on(p,a,b):
    return det(sub(p,a),sub(b,a))==0 and sum(x*y for x,y in zip(sub(p,a),sub(p,b)))<=0


def meet_closed(a,b,c,d):
    if any(on(p,x,y) for p,x,y in ((a,c,d),(b,c,d),(c,a,b),(d,a,b))):
        return True
    ab,cd=sub(b,a),sub(d,c)
    return det(ab,sub(c,a))*det(ab,sub(d,a))<0 and det(cd,sub(a,c))*det(cd,sub(b,c))<0


def central_choice(a,h,b,k):
    """Coordinates of two old fixed endpoints above the bridge axis."""
    if h==0 or k==0:
        return {"outcome":"degenerate"}
    if meet_closed((0,0),(a,h),(1,0),(b,k)):
        return {"outcome":"intersecting"}
    if h<0:
        h,k = -h,-k
    eta = 1+max(h,k)
    if b-k*a/h>0:
        z=eta*a/h
    else:
        z=1+eta*(b-1)/k
    p=(eta*a-h*z)/(eta-h)
    q=(eta*b-k*z)/(eta-k)
    assert max(p,0)<min(q,1)
    return {"outcome":"disjoint","height":eta,"corner_x":z,"p":p,"q":q}


def extend(a,h,b,k):
    a,h,b,k=map(Q,(a,h,b,k))
    old_points={"x0":(a,h),"y0":(Q(0),Q(0)),"x1":(Q(1),Q(0)),"y1":(b,k)}
    rows={"D":[("x0",),("y0",)],"E":[("x1",),("y1",)]}
    lines={name:relay.line(old_points[x],old_points[y]) for name,x,y in
           (("D","x0","y0"),("E","x1","y1"))}
    for ear in rows:
        relay.pin_pair(rows,lines,old_points,ear)
    initial=relay.record_geometry(rows,old_points,lines,(8,4,3,4))
    choice=central_choice(a,h,b,k)
    if choice["outcome"]!="disjoint":
        return choice | {"input":initial}
    reflected=h<0
    v=Q(-1 if reflected else 1)
    p,q=choice["p"],choice["q"]
    # The two free bridge corners vary independently in an open neighbourhood.
    # Enumerate successive rational changes and check the intended exact incidences.
    expanded=rows | {"A":[("c2","y2"),("c0","x0")],
                    "B":[("c0","y0"),("c1","x1")],
                    "C":[("c1","y1"),("c2","x2")],
                    "F":[("x2",),("y2",)]}
    for step in count(2):
        delta=Q(1,2**step)
        for i,j in ((1,2),(1,-2),(-1,2),(-1,-2),(2,1),(2,-1),(-2,1),(-2,-1)):
            r,s=p+i*delta,q+j*delta
            if not max(r,0)<min(s,1):
                continue
            if r==0 or r==1 or s==0 or s==1:
                continue
            points=dict(old_points,c0=(r,Q(0)),c1=(s,Q(0)))
            candidates=lines | {"A":relay.line(points["c0"],points["x0"]),
                                "B":(Q(0),Q(1),Q(0)),
                                "C":relay.line(points["c1"],points["y1"])}
            if not det(candidates["A"][:2],candidates["C"][:2]):
                continue
            corner=side.crossing(candidates,"A","C")
            if not corner[1]*v>max(0,h*v,k*v):
                continue
            points["c2"]=corner
            if any(not side.dot(candidates[w],z) for w in ("A","B","C")
                   for name,z in old_points.items()
                   if name not in set(sum(expanded[w],()))):
                continue
            points["y2"]=add(corner,scale(delta,sub(corner,points["c0"])))
            points["x2"]=add(corner,scale(delta*2,sub(corner,points["c1"])))
            candidates["F"]=relay.line(points["x2"],points["y2"])
            for ear in ("A","B","C","F"):
                try:
                    relay.pin_pair(expanded,candidates,points,ear)
                except ValueError:
                    break
            else:
                try:
                    final=relay.record_geometry(expanded,points,candidates,(21,12,4,0))
                except (ValueError,AssertionError):
                    continue
                T["COMPARISON"]["check_extension"](initial,final)
                assert not any(meet_closed(points[f"x{i}"],points[f"y{i}"],
                                           points[f"x{(i+1)%3}"],points[f"y{(i+1)%3}"])
                               for i in range(3))
                return choice | {"input":initial,"layout":final}


def replay():
    tests = {"first_ends_earlier":(1,1,2,3),"second_ends_earlier":(-1,4,0,1),
             "opposite_sides":(1,1,-2,-1),"reflected_opposite_sides":(1,-1,-2,1),
             "parallel_ears":(0,2,1,3),"coherent_crossing":(2,2,-1,2),
             "shared_endpoint":(2,2,2,2),"collinear_anchor":(-2,0,0,2)}
    # The endpoint control makes the two old ears share a point, so reject
    # it in the closed-segment predicate before constructing a literal input.
    assert central_choice(*map(Q,tests.pop("shared_endpoint")))["outcome"]=="intersecting"
    out = {name:extend(*params) for name,params in tests.items()}
    expected={"coherent_crossing":"intersecting","collinear_anchor":"degenerate"}
    assert all(result["outcome"]==expected.get(name,"disjoint") for name,result in out.items())
    X = ((Q(0),Q(0)),(Q(1),Q(0)),(Q(2),Q(0)))
    Y = ((Q(1,10),Q(1)),(Q(11,10),Q(3,2)),(Q(19,10),Q(1)))
    assert not any(meet_closed(X[i],Y[i],X[(i+1)%3],Y[(i+1)%3]) for i in range(3))
    core = {i:relay.line(X[i],Y[i-1]) for i in range(3)}
    Qs = {i:side.crossing(core,i,(i+1)%3) for i in range(3)}
    params = []
    for i in range(3):
        coordinate = side.axis(core[i])
        p,q = ((Qs[j][coordinate]-X[i][coordinate])/(Y[i-1][coordinate]-X[i][coordinate])
               for j in ((i-1)%3,i))
        params.append((p,q))
    assert params[2][1]>0>params[2][0] and params[2][1]<1
    out["three_disjoint_without_completion"] = {"X":X,"Y":Y,"core_corner_parameters":params}
    return out


if __name__=="__main__":
    print(json.dumps(replay(),default=str,indent=2,sort_keys=True))

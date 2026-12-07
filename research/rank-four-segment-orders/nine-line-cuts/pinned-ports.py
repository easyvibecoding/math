"""Exact fixed-port controls and a forced separated reciprocal chart."""

from fractions import Fraction as Q
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE/"adjacent-quartics.py"))
T,G = A["T"],A["G"]
CH = runpy.run_path(str(HERE/"chord_windows.py"))
Window,solve = CH["Window"],CH["solve"]


def pinned_transversals():
    profile = T["transversal_profile"]()
    fixed = T["TRIANGLE"]
    out = []
    for r,s in ((Q(1,2),Q(2)),(Q(2),Q(1,2)),(Q(2,5),Q(2)),(Q(3,5),Q(2)),(Q(1),Q(1))):
        pins = ("A",(*T["at"](0,r/(1+r)),Q(1))),("B",(*T["at"](1,s/(1+s)),Q(1)))
        drawing,note = A["extend_pinned"](profile,fixed,*pins)
        assert (drawing is not None)==(r>s or r*s!=1)
        result = {"ratios":[r,s],"pins":pins,"lines":drawing,**note}
        if drawing is not None:
            result |= G["literal"](profile,drawing)
        out.append(result)
    return {"profile":profile,"fixed":fixed,"results":out}


def reciprocal_bound(u,v):
    if u<=0 or v<=0:
        return False
    return (v-Q(1,3)<u and
            (3*u<4*v-1 if v<=1 else 2*u<3*v-1))


def with_pin(u,v):
    if u<=0 or v<=0:
        return None
    b,c = 1/u,1-1/v
    rows = Window(Q(-3),Q(-2)),Window(Q(-3),Q(-2))
    if u==v:
        # Recover the bounded anchor choices directly on the m=1 branch,
        # whose Q-order requires c>0.
        a,d = Q(-3)+(1-c)/4,Q(-2)-(1-c)/4
        if c<=0:
            return None
    else:
        # Perturbing a pin across a boundary would change the specification.
        # For fixed pins evaluate the affine branch rows in m,n, then lift
        # a and d through the original reconstructed open bounds.
        m,n = v/u,(1-v)/u
        for _,test,(al,ah),(dl,dh),order,side,*_ in CH["branch_systems"](
                *rows,Window(),Window(),"common","mutual",-1):
            if not all(x+y*m+z*n>0 for x,y,z in test):
                continue
            d = CH["between"](max((e.at(m,n) for e in dl),default=None),
                              min((e.at(m,n) for e in dh),default=None))
            lower,upper = [e.at(m,n) for e in al],[e.at(m,n) for e in ah]
            (lower if order>0 else upper).append(d)
            (lower if side>0 else upper).append(m*d+n)
            a = CH["between"](max(lower,default=None),min(upper,default=None))
            break
        else:
            return None
    tp,tq = CH["parameters"](a,d,b,c)
    assert -3<a<d<-2 and tp>0 and tq>1
    return a,d,b,c


def chart_edges():
    arcs = (((Q(2),Q(-3),Q(1)),Q(2),Q(5,2)),
            ((Q(3),Q(-4),Q(1)),Q(5,8),Q(1,2)),
            ((Q(3),Q(-3),Q(1)),Q(4,3),Q(1)))
    assert G["determinant"](*(row for row,_,_ in arcs))!=0
    observations = []
    for row,v,u in arcs:
        assert A["value"](row,(u,v,Q(1)))==0
        samples = []
        for x in (u-Q(1,192),u,u+Q(1,192)):
            witness = with_pin(x,v)
            assert (witness is not None)==reciprocal_bound(x,v)
            samples.append({"u":x,"v":v,"feasible":witness is not None,"witness":witness})
        assert samples[0]["feasible"]!=samples[-1]["feasible"]
        observations.append({"boundary_line":row,"samples":samples})
    return observations


def offset_receivers():
    local = with_pin(Q(5,4),Q(3,2))
    assert local is not None
    a,d,b,c = local
    X,Y,Z = (Q(0),Q(1),Q(0)),(Q(1),Q(0),Q(0)),(Q(1),Q(1),Q(-1))
    U,V = (Q(-1),Q(1),Q(-2)),(Q(2),Q(1),Q(-5))
    def f(x,y):
        return x,2+x+3*y
    fixed = {"X":X,"Y":Y,"Z":Z,"U":U,"V":V}
    through = G["through"]
    lines = fixed|{"P":through((a,0),(0,b)),"Q":through((d,0),(c,1-c)),
                   "R":through(f(a,0),f(0,b)),"S":through(f(d,0),f(c,1-c))}
    profile = {"X":(("P","Q"),),"Y":(("P","R"),),"Z":(("Q",),),
               "U":(("R","S"),),"V":(("S",),),
               "P":(("X",),("Y","Q")),"Q":(("P",),("X","Z")),
               "R":(("U",),("Y","S")),"S":(("R",),("U","V"))}
    assert G["generic"](lines) and G["orders_valid"](profile,lines)
    assert A["meet"](lines,"Y","X")[1]==0 and A["meet"](lines,"Y","U")[1]==2
    return {"profile":profile,"fixed":fixed,"lines":lines,"shared_receiver_poles":[0,2],
            **G["literal"](profile,lines)}


def replay():
    return {"pure_incidence":pinned_transversals(),"forced_chart":chart_edges(),
            "different_local_poles":offset_receivers()}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

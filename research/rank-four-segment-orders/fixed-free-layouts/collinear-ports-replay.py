"""Reinsert two spanning paths with at least three ports on one free line."""

from fractions import Fraction as F
from itertools import count
from pathlib import Path
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"clustered-blocks"))
from closed_cycle_replay import mixed_example, path_pair_orders, two_path_ends_example
from six_cycle_replay import generic_port_lines, projected_lines
sys.path.pop(0)

U = runpy.run_path(str(HERE/"unfolded-fixed-free.py"))
G = U["G"]
D = U["D"]
dot,meeting = (G[name] for name in ("dot","meeting"))
plus,scaled = G["plus"],G["scaled"]


def return_at_free_receiver(profile, fixed, red, blue, receiver, last=None):
    """The receiver is unsplit. Any port off it is supplied in its receiving window."""
    vertical,slopes = path_pair_orders(red,blue)[0]
    vertices = (*red[:1],*red[-1:],*blue[:1],*blue[-1:])
    assert len(set(vertices))==4
    ends = [v for v in vertical if v in vertices]
    a,b,c = fixed[receiver]
    axis = (b,-a)
    linear = (*axis,0)
    norm2 = a*a+b*b
    center = G["distinct_anchor"]((receiver,),fixed)
    index,reference = (ends.index(last[0]),dot(linear,last[1])) if last else (-1,F(0))
    for step in count(1):
        ports = {v:plus(center,scaled((reference+(i-index)*step-dot(linear,center))/norm2,axis))
                 for i,v in enumerate(ends) if not last or v!=last[0]}
        if all(dot(line,p) for p in ports.values() for u,line in fixed.items() if u!=receiver):
            break
    if last:
        ports[last[0]] = last[1]
    assert all(dot(linear,ports[v])<dot(linear,ports[w]) for v,w in zip(ends[:-1],ends[1:],strict=True))
    initial = projected_lines(ports,vertical,slopes,axis)
    def compare(lines):
        if not G["orders_valid"](profile,lines):
            raise ValueError("a moving support left its assigned block")
    result = generic_port_lines(ports,initial,check=compare,fixed=fixed)
    assert all(dot(result[v],p)==0 for v,p in ports.items())
    assert all(p==meeting(result,receiver,v) for v,p in ports.items() if not last or v!=last[0])
    return result,ports,vertical


def replay():
    out = {}
    for red,blue in (mixed_example(28),two_path_ends_example(32)):
        assert not set(red)-set(blue) and len({red[0],red[-1],blue[0],blue[-1]})==4
        for occupied in (3,4):
            outside = ("X","X","X","Y") if occupied==3 else ("X",)*4
            words = [tuple((outside[i],*row,outside[i+1])) for i,row in ((0,red),(2,blue))]
            # Keep an existing XZ intersection and an unrelated YZ intersection in the three-port control.
            if occupied==3:
                words.extend((("X","Z"),("Y","Z")))
            old_names = set(outside)|({"Z"} if occupied==3 else set())
            profile = D["profile_from_paths"](words,old_names)
            fixed = G["parabola_lines"](sorted(old_names))
            plan = U["recognize"](profile)
            assert plan["realizable"] and len(plan["return_stack"])==1
            assert set(plan["return_stack"][0])==set(red)
            last = (blue[-1],G["distinct_anchor"](("Y",),fixed)) if occupied==3 else None
            drawn,ports,order = return_at_free_receiver(profile,fixed,red,blue,"X",last)
            if last:
                assert meeting(drawn,last[0],"Y")==last[1]
                assert meeting(drawn,"X","Z")==meeting(fixed,"X","Z")
                assert meeting(drawn,"Y","Z")==meeting(fixed,"Y","Z")
            descriptor = f"{len(red)}-support-{occupied}-ports"
            out[descriptor] = {"red":red,"blue":blue,"fixed":fixed,"profile":profile,
                               "ports":ports,"projection_order":order,"lines":drawn,
                               **G["literal"](profile,drawn)}
    return {"fixtures":out,"literal_pairs":sum(case["literal_pairs"] for case in out.values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

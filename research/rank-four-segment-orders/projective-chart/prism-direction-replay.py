"""Replay a slope inequality and a metric obstruction for two glued prisms."""

from fractions import Fraction as Q
from itertools import permutations, count
from pathlib import Path
import argparse
import json
import runpy

HERE = Path(__file__).resolve().parent
PROJECTION = runpy.run_path(str(HERE/"projection-flip-replay.py"))
GEOMETRY = runpy.run_path(str(HERE.parent/"fixed-free-layouts"/"replay.py"))
PRISM = (((3,2),(1,)),((5,),(3,0)),((0,4,5),),
         ((1,4),(0,)),((2,),(5,3)),((4,),(2,1)))
JOINED = (((3,2),(1,)),((5,),(3,0)),((0,4,5,6),),((1,4),(0,)),
          ((2,7),(5,3)),((4,8),(2,1)),((7,),(8,2)),((8,6),(4,)),((6,),(7,5)))
ORDER = (3,1,4,2,0,5)
JOINED_ORDER = (3,1,4,6,2,0,5,7,8)
SLOPES = (6,0,4,-6,3,12)


def direction_values(slopes):
    if len(slopes)!=6 or tuple(sorted(range(6),key=lambda v:slopes[v]))!=ORDER:
        raise ValueError("use the slope order 3,1,4,2,0,5")
    a = slopes[1]-slopes[3]
    b = slopes[4]-slopes[1]
    c = slopes[2]-slopes[4]
    d = slopes[0]-slopes[2]
    e = slopes[5]-slopes[0]
    if min(a,b,c,d,e)<=0:
        raise ValueError("all slopes must be distinct")
    E = a*d-c*(b+c+d)
    B = c*(b+c)*(a+b+c+d)-E*(d+e)
    direct = ((slopes[2]-slopes[1])*(slopes[0]-slopes[3])*(slopes[5]-slopes[4])
              -(slopes[4]-slopes[3])*(slopes[0]-slopes[1])*(slopes[5]-slopes[2]))
    assert B==direct
    return a,b,c,d,e,E,B


def phase_zero(profile, lines):
    meet = GEOMETRY["meeting"]
    return all(meet(lines,i,j)[0]<meet(lines,i,k)[0]
               for i,row in enumerate(profile) if len(row)==2 for j in row[0] for k in row[1])


def construct(slopes):
    slopes = tuple(map(Q,slopes))
    a,b,c,d,e,E,B = direction_values(slopes)
    if B>=0:
        return {"feasible":False,"direction_polynomial":str(B)}
    assert E>0
    Z = min(-B/E,d+e)/2
    Y = Z-(b+c+d+e)
    q2 = Y+b+c
    q4 = Y+b
    low = (b+c+d)*q2/(b+c)
    high = (a+b+c+d)*q4/(a+b)
    assert low<high and q2<0
    intercepts = ((low+high)/2,Q(0),q2,Q(0),q4,Z/2)
    for j in count(5):
        offsets = tuple(v+m*m/2**j for v,m in zip(intercepts,slopes,strict=True))
        lines = {i:(m,Q(-1),q) for i,(m,q) in enumerate(zip(slopes,offsets,strict=True))}
        if GEOMETRY["generic"](lines) and phase_zero(PRISM,lines):
            return {"feasible":True,"direction_polynomial":str(B),"intercepts":offsets,
                    **GEOMETRY["literal"](dict(enumerate(PRISM)),lines)}


def extend(matching):
    rows = list(JOINED)
    for i,j in matching:
        for a,b in ((i,j),(j,i)):
            rows[a] = tuple(row+(b,) if len(row)==1 else row for row in rows[a])
    return tuple(rows)


def verify_layout(profile,slopes,intercepts):
    lines = {v:(Q(a),Q(-1),Q(b)) for v,(a,b) in enumerate(zip(slopes,intercepts,strict=True))}
    assert GEOMETRY["generic"](lines)
    assert GEOMETRY["orders_valid"](dict(enumerate(profile)),lines)
    return {"slopes":slopes,"intercepts":intercepts,
            **GEOMETRY["literal"](dict(enumerate(profile)),lines)}


def replay():
    controls = {}
    for top in (Q(11),Q(12),Q(1201,100),Q(13),Q(20)):
        slopes = (*map(Q,SLOPES[:5]),top)
        controls[str(top)] = construct(slopes)
        assert controls[str(top)]["feasible"]==(top>12)

    wiring = PROJECTION["wiring_with_start"](JOINED,JOINED_ORDER,(0,)*9)
    assert wiring is not None
    glued = verify_layout(JOINED,(0,1,4,2,3,5,6,7,8),
                          ("0","1229/1440","17/30","743/600","679/480","57/32",
                           "1931/600","4987/2400","2"))
    glued["pseudoline_wiring_in_forbidden_order"] = wiring
    glued["forbidden_slope_order"] = JOINED_ORDER

    layouts = (
        ((0,7,2,3,1,4,5,6,8),("0","-157/96","155/24","301/160","659/96","17/6","57/32","67/24","2")),
        ((0,4,1,5,2,3,6,7,8),("0","87/70","1349/160","591/224","-37/280","1247/224","159/56","81/32","2")),
        ((3,8,1,7,6,2,0,4,5),("9/64","-32/7","7267/2240","-8737/2240","-8819/2240","-7377/2240","0","-3/4","25/64")),
        ((6,5,4,3,1,2,7,0,8),("9/16","89/64","47/10","265/64","1475/192","17/16","821/320","-59/5","1")),
        ((0,4,1,5,2,3,6,7,8),("0","187/140","2373/320","2573/1344","-551/1680","2111/448","223/112","113/64","1")),
        ((0,6,2,3,1,4,5,7,8),("0","49/16","547/48","201/64","785/64","27/4","619/192","113/64","1")),
    )
    other_slopes = (0,1,23,2,3,24)
    other_intercepts = ("0","-31/32","89937/5152","-249/184","-945/736","18")
    other_lines = {i:(Q(a),Q(-1),Q(b)) for i,(a,b) in enumerate(zip(other_slopes,other_intercepts,strict=True))}
    assert phase_zero(PRISM,other_lines)
    assert other_slopes[5]-other_slopes[2] < other_slopes[2]-other_slopes[4]
    phase_limit = verify_layout(PRISM,other_slopes,other_intercepts)
    extensions = []
    for matched,(slopes,intercepts) in zip(permutations((6,7,8)),layouts,strict=True):
        same = tuple(zip((0,1,3),matched,strict=True))
        original = extend(same)
        assert not PROJECTION["wiring_with_start"](original,JOINED_ORDER,(0,)*9)
        extensions.append(verify_layout(original,slopes,intercepts)|{"matching":same})
    return {"prism_controls":controls,"glued":glued,"phase_without_chamber":phase_limit,
            "cross_matching_extensions":extensions}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--slopes",type=Q,nargs=6)
    given = cli.parse_args()
    result = construct(tuple(given.slopes)) if given.slopes is not None else replay()
    print(json.dumps(result,default=str,sort_keys=True,indent=2))

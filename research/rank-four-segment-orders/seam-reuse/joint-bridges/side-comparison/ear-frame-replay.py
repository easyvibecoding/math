"""Exact witnesses for two frames on three shared ear supports."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
TURN = runpy.run_path(str(HERE / "turn-replay.py"))
G = TURN["GEOMETRY"]
line = TURN["relay"].line
det, sub, sign = (TURN[key] for key in ("det","sub","sign"))


def frame_orientation(rows, lines, start):
    directions = []
    for v in (start,start+1):
        start_block,end_block = rows[v]
        p,q = (G["meeting"](lines,v,block[0]) for block in (start_block,end_block))
        directions.append(sub(q,p))
    return sign(det(*directions))


def layout(X, Y, other_X, other_Y, odd, flips, drop=None):
    permutation = (0,2,1) if odd else (0,1,2)
    rows, lines = {}, {}
    for j,(x,y) in enumerate(((X,Y),(other_X,other_Y))):
        offset = 3*j
        ears = tuple(i+6 for i in (permutation if j else (0,1,2)))
        for i in range(3):
            lines[offset+i] = line(x[i],y[i-1])
            rows[offset+i] = ((offset+(i-1)%3,ears[i]),(offset+(i+1)%3,ears[i-1]))
    for i in range(3):
        lines[6+i] = line(X[i],Y[i])
        j = permutation.index(i)
        a,b = 3+j,3+(j+1)%3
        if i<flips:
            a,b = b,a
        rows[6+i] = ((i,a),((i+1)%3,b))
    if drop is not None:
        for v,w in (drop,drop[::-1]):
            rows[v] = tuple(tuple(i for i in block if i!=w) for block in rows[v])
    assert G["generic"](lines) and G["orders_valid"](rows,lines)
    ratio = frame_orientation(rows,lines,0)*frame_orientation(rows,lines,3)
    return ratio,G["literal"](rows,lines)


def rational_arrays(raw):
    return [tuple(tuple(map(Q,p)) for p in row) for row in raw]


def replay():
    witnesses = json.loads((HERE/"ear-frame-witnesses.json").read_text())
    expected={(odd,flips,ratio) for odd,flips,ratio in product((0,1),range(4),(-1,1))
              if flips not in (0,3) or ratio==(-1)**odd}
    seen, pairs = set(),0
    for odd,flips,value,*raw in witnesses["paired_frames"]:
        ratio,summary = layout(*rational_arrays(raw),odd,flips)
        assert ratio==value and (odd,flips,value) not in seen
        seen.add((odd,flips,value))
        pairs += summary["literal_pairs"]
    assert seen==expected
    omissions = {}
    for name,contact in (("missing_corner",(0,1)),("missing_ear_contact",(0,6))):
        ratio,detail = layout(*rational_arrays(witnesses[name]),0,0,drop=contact)
        assert ratio==-1
        omissions[name] = {"turn_ratio":ratio,**detail}
    return {"paired_outcomes":sorted(seen),"literal_pairs":pairs,
            "one_contact_omitted":omissions}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True))

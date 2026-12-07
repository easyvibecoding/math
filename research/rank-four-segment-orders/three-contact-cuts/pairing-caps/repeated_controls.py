"""Rational gluing controls with two repeated receivers on the moving shore."""

from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
RAYS = runpy.run_path(str(HERE.parent / "ray-glue-replay.py"))
GEO = RAYS["LAYOUT"]
at, add, scale, sub = (RAYS[k] for k in ("at","add","scale","subtract"))
contact = RAYS["contact"]
affine = runpy.run_path(str(HERE.parent / "glue.py"))["affine_transport"]

LEFT = {
    "A": ((0,0),(1,0)), "B": ((0,0),(0,1)),
    "C": ((0,1),(1,1)), "D": ((0,3),(1,2)),
}
RIGHT = {"U": ((0,0),(1,0)), "V": ((0,0),(0,1)), "W": ((0,1),(1,1))}
MATCH = (("A","U"),("B","U"),("C","V"),("D","V"))


def finish(moving, tag, inputs):
    merged = LEFT | moving
    assert RAYS["generic"](merged.values())
    edges = list(combinations(LEFT,2)) + list(combinations(RIGHT,2)) + list(MATCH)
    profile = {}
    for u,line in merged.items():
        neighbors = [b if u==a else a for a,b in edges if u in (a,b)]
        ordered = sorted(neighbors,key=lambda w:contact(line,merged[w])[0])
        if u == "W":
            profile[u] = (tuple(ordered),)
        else:
            assert len(ordered) == 4
            profile[u] = (tuple(ordered[:2]), tuple(ordered[2:]))
    assert any({"B","U"}==set(part) for part in profile["A"])
    assert any({"A","U"}==set(part) for part in profile["B"])
    assert any({"A","B"}==set(part) for part in profile["U"])
    together = any({"C","D"}==set(part) for part in profile["V"])
    assert together == (tag == "same_same")
    rows = {u:GEO["through"](p,add(p,d)) for u,(p,d) in merged.items()}
    assert GEO["generic"](rows) and GEO["orders_valid"](profile,rows)
    literal = GEO["literal"](profile, rows)
    return {
        "profile":profile,
        "line_equations":{u:list(map(str,coeff)) for u,coeff in rows.items()},
        "inputs":inputs,
        **literal,
    }


def same_same():
    c,d = (2,3),(1,5)
    o = (-1,9)
    p = (Q(1,100),0)
    assert RAYS["area"]((o,c,d)) == 0
    move = affine(((0,0),(1,0),(0,1)),
                  (o,add(o,scale(Q(1,100),sub(p,o))),add(o,scale(Q(1,100),sub(d,o)))))
    mapped = {u:move(line) for u,line in RIGHT.items()}
    slots = [contact(mapped[b],LEFT[a])[0] for a,b in MATCH]
    assert all(t>1 for t in slots)
    positions = [tuple(map(str,at(mapped[b],t))) for (_,b),t in zip(MATCH,slots,strict=True)]
    return finish(mapped,"same_same",{"contacts":positions})


def same_opposite():
    c,d = (2,3),(1,5)
    source_unit = ((3,0),(9,0),(0,-7),(0,8))
    target = ((Q(1,50),0),(0,Q(-1,20)),c,d)
    assert RAYS["point_type"](source_unit) == RAYS["point_type"](target) == ("interior",0)
    source = tuple(scale(100,p) for p in source_unit)
    move, denominator_weights = RAYS["projectivity"](source,target)
    assert all(move(q)==p for q,p in zip(source,target,strict=True))
    candidates = RAYS["old_points"](RIGHT)
    chart = [sum(x*y for x,y in zip(RAYS["barycentric"](source[:3],p),denominator_weights,strict=True))
             for p in candidates]
    assert min(chart)>0
    placed = {}
    for u,(p,direction) in RIGHT.items():
        new = move(p)
        placed[u] = new,sub(move(add(p,direction)),new)
    return finish(placed,"same_opposite",{
        "source_contacts":source,"target_contacts":[tuple(map(str,p)) for p in target],
        "minimum_source_chart_denominator":str(min(chart)),
    })


if __name__ == "__main__":
    print(json.dumps({"same_same":same_same(),"same_opposite":same_opposite()},sort_keys=True,indent=2))

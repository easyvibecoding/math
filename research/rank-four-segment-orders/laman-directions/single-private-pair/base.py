"""Finite rational base test for two trails each with one private support."""
from itertools import permutations
from fractions import Fraction as Q
import json
import runpy
from pathlib import Path

COMPANION = Path(__file__).resolve().parent.parent / "two-closed-separation"
BASE = runpy.run_path(str(COMPANION / "replay.py"))
MANY = runpy.run_path(str(COMPANION / "many_cycles_replay.py"))

def profiles(m):
    for length in range(2,m//2+1):
        red=(m,*range(length),m,*range(length,m))
        pool={}
        for h in range(2,m//2+1):
            for order in permutations(range(m)):
                blue=(m+1,*order[:h],m+1,*order[h:])
                result=BASE["input_profile"](red,blue)
                if result is None:
                    continue
                profile,shared=result
                key=tuple(tuple(sorted(tuple(sorted(row)) for row in profile[u])) for u in profile)
                pool[key]=red,blue
        yield from sorted(pool.items())

def rank_options(m, rows):
    out=[]
    for perm in permutations(range(m)):
        order={u:Q(i) for i,u in enumerate(perm)}
        if BASE["color_rows_valid"]({m:rows},{m},order,{}):
            out.append(order)
    return out

def static(m, words, red_rows, blue_rows):
    p_orders, q_orders=rank_options(m,red_rows),rank_options(m,blue_rows)
    shared=set(range(m))
    groups=((words[0],),(words[1],))
    red=MANY["shared_edges"](groups[0],shared)
    blue=MANY["shared_edges"](groups[1],shared)
    for p in p_orders:
        for q in q_orders:
            if (all(abs(p[u]-p[v])<=abs(q[u]-q[v]) for u,v in red) and
                    all(abs(p[u]-p[v])>=abs(q[u]-q[v]) for u,v in blue) and
                    BASE["shared_coefficients"](words,p,q) is not None):
                profile,_=BASE["input_profile"](*words)
                lines,info=BASE["construct_two_sides"](
                    profile,groups,shared,((p,{},{"route":"ranks"}),(q,{},{"route":"ranks"})))
                return {"coefficients":{u:list(map(str,vec)) for u,vec in lines.items()},
                        "literal":BASE["CORE"]["compact_record"](profile,lines,{})}
    return None

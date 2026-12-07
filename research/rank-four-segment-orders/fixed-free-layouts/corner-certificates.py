"""Exact table for a corner with at least three participating groups and no digon."""

from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
SHAPES = {
    "path_three":((0,1),(1,2)),
    "path_four":((0,1),(1,2),(2,3)),
    "two_edges":((0,1),(2,3)),
    "triangle":((0,1),(1,2),(2,0)),
    "quadrilateral":((0,1),(1,2),(2,3),(3,0)),
}
HEIGHTS = (-8,-5,-4,-3,-2,-1,1,2,3,4,5,8)


def signatures(edges):
    unused = sorted(set(range(4))-{a for a,_ in edges})
    for targets in product(*[[None]+[j for j in range(4) if j!=i] for i in unused]):
        yield edges+tuple((i,j) for i,j in zip(unused,targets,strict=True) if j is not None)


def cases():
    for name,common in SHAPES.items():
        reverse = tuple((b,a) for a,b in common)
        for a,b in product(signatures(common),signatures(reverse)):
            yield name,common,a,b


def allowed(h,arcs):
    return all(h[a]*h[b]<0 or abs(h[a])<abs(h[b]) for a,b in arcs)


def crossing(h,i,j):
    return Fraction(h[i],h[i]-h[j])


def generate():
    signs = tuple(product(HEIGHTS,repeat=4))

    @cache
    def suitable(edges,common,left):
        scores = {}
        for row in signs:
            if allowed(row,edges):
                t = (crossing(row,i,j) for i,j in common)
                score = tuple(max(0,x) if left else min(1,x) for x in t)
                scores.setdefault(score,row)
        best = []
        for new,row in sorted(scores.items(),reverse=not left):
            if not any(all(a<=b if left else b<=a for a,b in zip(old,new,strict=True))
                       for old,_ in best):
                best.append((new,row))
        return best

    output = []
    for name,common,left,right in cases():
        table_a = suitable(left,common,True)
        table_b = suitable(right,common,False)
        match = next(((u,v) for lt,u in table_a for rt,v in table_b
                      if all(a<b for a,b in zip(lt,rt,strict=True))),None)
        if match is None:
            raise ValueError(f"missing corner certificate for {name}: {left}, {right}")
        output.append(match)
    return output


def load():
    rows = json.loads((HERE/"corner-certificates.json").read_text())
    result = {}
    for (name,common,left,right),(u,v) in zip(cases(),rows,strict=True):
        assert len(u)==len(v)==4 and all(u) and all(v)
        assert allowed(u,left) and allowed(v,right)
        assert all(crossing(u,i,j)<crossing(v,i,j) for i,j in common)
        result[name,frozenset(left),frozenset(right)] = u,v
    assert len(result)==545
    return result


def lean_data(rows):
    symbols = {v:chr(ord("A")+i) for i,v in enumerate(HEIGHTS)}
    packed = "".join(symbols[v] for row in rows for half in row for v in half)
    return 'private def packedCertificates : String := "'+packed+'"'


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate",action="store_true")
    parser.add_argument("--lean-data",action="store_true")
    args=parser.parse_args()
    if args.generate:
        print(json.dumps(generate(),separators=(",",":")))
    elif args.lean_data:
        rows=json.loads((HERE/"corner-certificates.json").read_text())
        load()
        print(lean_data(rows))
    else:
        print(f"Verified {len(load())} exact corner assignments")

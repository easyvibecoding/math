"""A combinatorial test for the single-guide obstruction at four ports."""

from itertools import combinations
from fractions import Fraction as F
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
L = runpy.run_path(str(HERE/"signed-localization.py"))


def component(vertices, edges, start):
    current = {start}
    queue = [start]
    neighbors = {v:set() for v in vertices}
    for a,b in edges:
        if a in neighbors and b in neighbors:
            neighbors[a].add(b)
            neighbors[b].add(a)
    for u in queue:
        seen = sorted(neighbors[u]-current)
        current.update(seen)
        queue.extend(seen)
    return current


def common_guide_core(types,near,far,ports):
    """Largest part whose near components each join their ports and whose far graph joins all four."""
    keep = set.union(*map(set,types))
    targets = set.union(*map(set,ports))
    while True:
        own = [component(keep&set(types[i]),near[i],ports[i][0]) for i in (0,1)]
        shared = component(keep,far,ports[0][0])
        if any(not set(required)<=part for required,part in zip(ports,own,strict=True)) or not targets<=shared:
            return None
        new = set.union(*own)&shared
        if new==keep:
            return sorted(new)
        keep = new


def test_controls():
    results = {}
    for n,m in ((2,2),(2,3),(3,3),(3,4)):
        types = (tuple(range(n)),tuple(range(n,n+m)))
        ports = ((0,n-1),(n,n+m-1))
        near = [list(zip(row[:-1],row[1:],strict=True)) for row in types]
        inner = near[0]+near[1]
        options = [e for e in combinations(range(n+m),2) if e not in inner]
        triples = 0
        exact = 0
        stopped = 0
        for size in range(len(options)+1):
            for far in combinations(options,size):
                if any(sum(v in e for e in far)>2 for v in range(n+m)):
                    continue
                # Exclude cores already failing ordinary two-color localization.
                if any(ordinary_core(T,red,far) for T,red in zip(types,near,strict=True)):
                    continue
                block = common_guide_core(types,near,far,ports)
                outcomes = []
                for a,b in ((F(-2),F(-1)),(F(-2),F(1,2))):
                    eq = {e:p for row,p in zip([*near,far],[a,b,F(2)],strict=True) for e in row}
                    R,S,P,width = L["line_constraints"](range(n+m),eq,(ports[0][0],ports[1][0]),
                                                                    (ports[0][1],ports[1][1]))
                    _,cert = L["signed_peel"](R,S,P,width)
                    outcomes.append("stages" in cert)
                assert any(outcomes)==(block is None),(types,far,outcomes,block)
                triples+=1
                exact+=sum(outcomes)
                stopped+=block is not None
        results[f"{n}+{m}"]={"far_graphs":triples,"sign_options_accepted":exact,"cores":stopped}
    return results


def ordinary_core(labels,near,far):
    # Enumerate direct induced double connectivity, independently of the peeling.
    return any(len(component(set(row),near,row[0]))==len(row)
               and len(component(set(row),far,row[0]))==len(row)
               for n in range(2,len(labels)+1) for row in combinations(labels,n))


if __name__=="__main__":
    print(json.dumps(test_controls(),indent=2,sort_keys=True))

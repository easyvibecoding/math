"""Certificate-only verification of all bounded inverse moves at an even obstruction."""

from collections import Counter
from itertools import pairwise, product
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE/'one-blocked-replay.py'))
edge, is_even_rewired, check_orders = (
    prior[k] for k in ('edge','is_even_rewired','check_orders')
)
TEMPLATES = prior['prior']['CLOSED']['TEMPLATES']
ROWS = json.loads((HERE/'one-blocked-expansion-orders.json').read_text())


def template_edges(walks):
    return {edge(a,b) for walk in walks for a,b in pairwise(walk)}


def blue_cycle(graph,n):
    nb=[[] for _ in range(n)]
    for a,b in graph:
        nb[a].append(b)
        nb[b].append(a)
    if any(len(v)!=2 for v in nb):
        return None
    order=[0,nb[0][0]]
    while len(order)<n:
        w=next(v for v in nb[order[-1]] if v!=order[-2])
        if w in order:
            return None
        order.append(w)
    return tuple(order) if 0 in nb[order[-1]] else None


def assignments(m,anchors,after,red,blue):
    colors=(red,blue)
    requirements={v:tuple((c,b if a==v else a) for c,pairs in enumerate(after)
                    for a,b in pairs if v in (a,b)) for v in anchors}
    used=set()
    matching={}
    def process():
        if len(matching)==len(anchors):
            yield tuple(matching[v] for v in anchors)
            return
        v=max((q for q in anchors if q not in matching),
              key=lambda q:sum(w in matching for c,w in requirements[q]))
        for a in range(m):
            if a in used or not all(w not in matching or edge(a,matching[w]) in colors[c]
                                    for c,w in requirements[v]):
                continue
            matching[v]=a
            used.add(a)
            yield from process()
            used.remove(a)
            del matching[v]
    yield from process()


def template_cases(m):
    groups=((0,1),edge(m-1,2))
    inner=edge(*groups[0])
    red={edge(i,(i+2)%m) for i in range(1,m-1)}|{inner}
    blue={edge(i,(i+1)%m) for i in range(m)}-{inner}
    for name,(labels,anchors,before0,before1,after0,after1) in TEMPLATES.items():
        for flip,p,o in ((False,red,blue),(True,blue,red)):
            after=template_edges(after0),template_edges(after1)
            for port in assignments(m,anchors,after,p,o):
                if port>tuple((1-v)%m for v in port):
                    continue
                witness=dict(zip(anchors,port,strict=True))
                map_after=lambda walk: {edge(witness[a],witness[b]) for a,b in walk}
                rdel,bdel=map_after(after[0]),map_after(after[1])
                if inner in rdel|bdel:
                    continue
                witness.update({v:m+i for i,v in enumerate(v for v in labels if v not in anchors)})
                pp=p-rdel|map_after(template_edges(before0))
                qq=o-bdel|map_after(template_edges(before1))
                switched,sblue=(qq,pp) if flip else (pp,qq)
                if switched&sblue or inner not in switched:
                    raise ValueError('invalid template expansion')
                n=len(witness)-len(anchors)+m
                ordinary=switched-{inner}
                cycle_edges=sblue|{inner}
                walk=blue_cycle(cycle_edges,n)
                if walk is None:
                    raise ValueError('inverse template did not preserve one blue cycle')
                if blue_cycle(switched|{edge(*groups[1])},n) is None:
                    raise ValueError('inverse template did not preserve two red paths')
                yield f'{name}/{int(flip)}/'+','.join(map(str,port)),n,groups,ordinary,cycle_edges,walk



def point_cases(m):
    groups = ((0,1),edge(m-1,2))
    blue = {edge(i,(i+1)%m) for i in range(m)}
    red = {edge(i,(i+2)%m) for i in range(1,m-1)}
    retained = edge(*groups[0])
    for a,b in product(sorted(red),sorted(blue-{retained})):
        if set(a) & set(b):
            continue
        reflected = tuple(edge(*((1-v)%m for v in e)) for e in (a,b))
        if (a,b) > reflected:
            continue
        r = red-{a} | {edge(v,m) for v in a}
        q = blue-{b} | {edge(v,m) for v in b}
        cycle = blue_cycle(q,m+1)
        if cycle is None or blue_cycle(r|set(groups),m+1) is None:
            raise ValueError('inverse point did not preserve the two-path and cycle structure')
        tag = 'point/'+','.join(map(str,a+b))
        yield tag,m+1,groups,r,q,cycle


def verify():
    report = {}
    if set(ROWS)!={str(n) for n in range(6,25,2)}:
        raise ValueError('the order table must cover exactly the even cores from six to 24')
    for m in range(6,25,2):
        verified = set()
        counts = Counter()
        orders = ROWS[str(m)]
        for candidates in (point_cases(m),template_cases(m)):
            for key,n,groups,red,blue,cycle in candidates:
                if red & blue or not set(groups[:1]) <= blue or groups[1] in blue:
                    raise ValueError(f'{m}/{key} violates the original incidence conditions')
                if key in verified:
                    raise ValueError(f'{m}/{key} occurs twice')
                verified.add(key)
                record = orders[key]
                if record=='even':
                    if not is_even_rewired(cycle,groups,red):
                        raise ValueError(f'{m}/{key} is not an even obstruction')
                    suffix = 'even'
                else:
                    first,second = record
                    if len(first)!=n or len(second)!=n:
                        raise ValueError(f'{m}/{key} omits a restored support')
                    check_orders(groups,red,blue,first,second)
                    suffix = 'orders'
                kind = key.split('/')[0]
                counts[f'{kind}_{suffix}'] += 1
        if verified != set(orders):
            raise ValueError(f'even core {m} has extra certificates')
        report[str(m)] = dict(counts)
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__=='__main__':
    verify()

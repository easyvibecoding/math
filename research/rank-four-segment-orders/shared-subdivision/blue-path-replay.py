"""Exact order witnesses for opening near cycles at one marked contact."""

from collections import Counter
from itertools import pairwise, permutations
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE/'double-blocked-replay.py'))
edge, literal_layout, Move, local_certificates, lift_orders, check_orders = (
    prior[k] for k in ('edge','literal_layout','Move','local_certificates','lift_orders','check_orders')
)
ORDERS = json.loads((HERE/'blue-path-orders.json').read_text())
NONCLOSABLE = json.loads((HERE/'nonclosable-path-orders.json').read_text())


def even_open(n, missing):
    pairs = ((0,1),edge(n-1,2))
    blue = {edge(i,(i+1)%n) for i in range(n)}
    red = {edge(i,(i+2)%n) for i in range(1,n-1)}
    if missing==(0,1) or missing not in blue:
        raise ValueError('the retained inner contact and one removed blue edge must be distinct')
    return pairs,red,blue-{missing}


def lifted(n, missing, tables):
    protected = {(v+d)%n for v in (0,1,2,n-1,*missing) for d in range(-2,3)}
    ring = tuple(range(n))
    trace = []
    while len(ring)>16:
        scan = ring+ring[:5]
        for i in range(len(ring)):
            a,b,c,d,e,f = scan[i:i+6]
            if c not in protected and d not in protected:
                trace.append(Move('run',True,(a,b,c,d,e,f),(c,d)))
                ring = tuple(v for v in ring if v not in (c,d))
                break
        else:
            raise ValueError('two-neighborhoods left no consecutive unprotected pair')
    a,b = edge(*(ring.index(v) for v in missing))
    first,second = (tuple(ring[v] for v in seq) for seq in ORDERS[f'{len(ring)}/{a}-{b}'])
    return (*lift_orders(first,second,trace,tables),len(trace))


def nonclosable_profiles(n):
    for cut in range(2,n//2+1):
        groups = ((cut-1,cut),(0,n-1))
        red = {edge(u,v) for u,v in pairwise(range(n)) if v!=cut}
        for a,b in sorted(red):
            interior = tuple(v for v in range(n) if v not in (a,b))
            for order in permutations(interior):
                walk = (a,*order,b)
                blue = {edge(u,v) for u,v in pairwise(walk)}
                if not (red & blue) and (set(groups) & blue):
                    yield cut,walk,groups,red,blue


def check_nonclosable():
    result = {}
    seen = set()
    for n in range(4,10):
        counts = Counter()
        first_drawing = None
        for cut,walk,groups,red,blue in nonclosable_profiles(n):
            key = f'{n}/{cut}/' + ''.join(map(str,walk))
            first,second = NONCLOSABLE[key]
            check_orders(groups,red,blue,first,second)
            if len(first)!=n:
                raise ValueError('a nonclosable order certificate skipped old supports')
            if first_drawing is None:
                first_drawing = literal_layout(groups,red,blue,first,second,blue_path=True)
            counts[len(set(groups) & blue)] += 1
            seen.add(key)
        result[str(n)] = {'counts':dict(counts),'first_drawing':first_drawing}
    if seen!=set(NONCLOSABLE):
        raise ValueError('the nonclosable-path table has missing or extra cases')
    return result


def verify():
    records = {}
    blue = {(0,2),(1,2),(1,3),(0,3)}
    red = {(0,1),(2,3)}
    groups = ((1,2),(0,3))
    for missing in ((0,2),(1,3)):
        key = f'4/{missing[0]}-{missing[1]}'
        records[key] = literal_layout(groups,red,blue-{missing},*ORDERS[key],blue_path=True)

    for n in range(6,17,2):
        missing_edges = {edge(v,(v+1)%n) for v in range(n)}-{(0,1)}
        for a,b in sorted(missing_edges):
            key = f'{n}/{a}-{b}'
            records[key] = literal_layout(*even_open(n,(a,b)),*ORDERS[key],blue_path=True)
    if set(records)!=set(ORDERS):
        raise ValueError('the blue-path order table has missing or extra cases')

    tables = local_certificates()
    raised = {}
    for n,missing in ((18,(1,2)),(20,(10,11)),(24,(0,23))):
        first,second,steps = lifted(n,missing,tables)
        raised[f'{n}/{missing[0]}-{missing[1]}'] = {'shortenings':steps,
            **literal_layout(*even_open(n,missing),first,second,blue_path=True)}
    print(json.dumps({'base':records,'lifted':raised,'nonclosable':check_nonclosable()},
                     sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    verify()

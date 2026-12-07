"""Exact protected-shortening controls for red-adjacent blue ends."""

from collections import Counter
from itertools import pairwise
from random import Random
from pathlib import Path
import json
import runpy

src=Path(__file__).resolve().parent
core=runpy.run_path(str(src/'blue-path-replay.py'))
closed=core['prior']['CLOSED']
edge=closed['edge']
pe=core['prior']['path_edges']
compatible=core['check_orders']
certificates=core['NONCLOSABLE']
long_certificates=json.loads((src/'nonclosable-long-terminal-orders.json').read_text())
tables=core['local_certificates']()


def splice(walk,pair,segment):
    i=next(i for i,(a,b) in enumerate(pairwise(walk)) if edge(a,b)==pair)
    part=segment if walk[i]==pair[0] else segment[::-1]
    return (*walk[:i+1],*part,*walk[i+1:])


def endpoints_open(walk,removed):
    i=next(i for i,(a,b) in enumerate(pairwise(walk)) if edge(a,b)==removed)
    return walk[i+1:]+walk[:i+1]


def compress(n,cut,blue):
    z=n
    a,b,c,d=n+1,n+2,n+3,n+4
    switch=(cut-1,cut)
    other=(0,n-1)
    ends=edge(blue[0],blue[-1])
    r=(z,*splice(tuple(range(n)),ends,(a,b,c,d)))
    s=(z,*splice(endpoints_open(blue,switch),ends,(c,a,d,b)))
    protected={z,a,b,c,d,*switch,*other,*ends}
    aux={z,a,b,c,d}
    trace=[]
    while (move:=closed['next_move'](r,s,protected)) is not None:
        if set(move.labels)&aux:
            raise ValueError('an auxiliary point became a local anchor')
        r,s=(tuple(v for v in order if v not in move.removed) for order in (r,s))
        if any(ends in pe((*order,order[0])) for order in (r,s)):
            raise ValueError('a protected temporary cycle closed into a proper one')
        trace.append(move)
    r,s=(tuple(v for v in walk if v not in aux) for walk in (r,s))
    oldred=pe(r)-{switch}
    oldblue=endpoints_open(s,ends)
    if ends not in oldred:
        raise ValueError('the disappearing double edge did not regain its red color')
    oldblue_marks=pe(oldblue)
    remains=len(r)
    if len(r)>13*len(protected)-len(aux):
        raise ValueError('the terminal crossed the proved bound')

    inner=1+min(r.index(v) for v in switch)
    if 2*inner>remains:
        r=r[::-1]
        inner=remains-inner
    ids={v:i for i,v in enumerate(r)}
    bpath=tuple(ids[v] for v in oldblue)
    if bpath[0]>bpath[-1]:
        bpath=bpath[::-1]
    detail = {'remaining':remains,'moves':dict(Counter(m.kind for m in trace)),
              'terminal_blue':bpath,'terminal_cut':inner,
              'terminal_marked_count':len({switch,other}&oldblue_marks)}
    if remains<=9:
        key = f'{remains}/{inner}/'+''.join(map(str,bpath))
        orders = certificates[key]
    else:
        key = f'{remains}/{inner}/'+','.join(map(str,bpath))
        orders = long_certificates[key]
        detail['long_certificate'] = key
    first,second = (tuple(r[v] for v in seq) for seq in orders)
    first,second = core['lift_orders'](first,second,trace,tables)
    compatible((switch,other),pe(range(n))-{switch},pe(blue),first,second)
    detail['verified_full_orders'] = (first,second)
    return detail


def runs(n,cut,count,seed):
    rng=Random(seed)
    red=pe(range(n))-{(cut-1,cut)}
    objects=[(cut-1,cut),*((v,) for v in range(n) if v not in (2,3,cut-1,cut))]
    out=[]
    while len(out)<count:
        rng.shuffle(objects)
        blue=(2,*(v for part in objects for v in part),3)
        if red&pe(blue):
            continue
        out.append({'input_blue':blue,**compress(n,cut,blue)})
    return out


if __name__=='__main__':
    data={f'{n}/{cut}':runs(n,cut,32,99) for n,cut in ((17,5),(25,8),(60,11))}
    seen={row['long_certificate'] for rows in data.values() for row in rows if 'long_certificate' in row}
    if seen!=set(long_certificates):
        raise ValueError('an extra long terminal certificate did not match the replay')
    print(json.dumps(data,sort_keys=True,separators=(',',':')))

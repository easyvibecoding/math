"""Rebuild 46 abstract basis types, certify all slot counts and the cyclic collision argument."""
import hashlib,itertools,json,sys
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import comb
import sphere_overlap as area
from ten_bases import overlaps_as_graphs,graph6
def need(ok,what):
    if not ok:raise ValueError(what)
def frames(token):
    bits=''.join(f'{ord(c)-63:06b}' for c in token[1:])
    need(ord(token[0])-63==35,'order')
    return [set(v for v in range(25) if bits[j*(j-1)//2+v]=='1') for j in range(25,35)]
def shape(bases):
    adj={v:set() for v in range(35)}
    for b,B in enumerate(bases,25):
        need(len(B)==3,'basis size')
        for v in B:adj[v].add(b);adj[b].add(v)
    need(all(adj.values()),'all covered')
    todo=set(adj);parts=[];cycle=None
    while todo:
        q=[min(todo)];seen={q[0]}
        for v in q:
            for w in sorted(adj[v]-seen):q.append(w);seen.add(w)
        todo-=seen
        edges=sum(len(adj[v]) for v in seen)//2
        if edges==len(seen)-1:
            def encode(v,p):
                return ('R' if v<25 else 'B')+'('+''.join(sorted(encode(w,v) for w in adj[v] if w!=p))+')'
            parts.append(min(encode(v,-1) for v in seen))
        else:
            need(cycle is None and edges==len(seen),'unicyclic')
            core={v for v in seen if v>=25 or len(adj[v])>1}
            need(len(seen)==15 and len(core)==10 and all(len(adj[v]&core)==2 for v in core),'five cyclic bases')
            ring=[v-25 for v in core if v>=25]
            private=[next(u for u in bases[i] if len(adj[u])==1) for i in ring]
            occupied=sum(len(bases[i]&bases[j]) for i,j in itertools.combinations(ring,2))
            need(occupied==5 and len(set(private))==5,'cyclic private vertices')
            cycle='cycle';parts.append(cycle)
    return tuple(sorted(parts)),cycle is not None

def counts(bases):
    signature,cyclic=shape(bases);m=Counter(v for B in bases for v in B)
    shadow={tuple(sorted((u,v))) for B in bases for u,v in itertools.combinations(B,2)}
    need(len(shadow)==30,'unique basis edges')
    S=sum(m[u]>1 and m[v]>1 for u,v in shadow)
    L=sum(comb(d,2) for d in m.values())
    W=sum((m[u]-1)*(m[v]-1) for u,v in shadow)
    common=fixed=free=0
    for B,D in itertools.combinations(bases,2):
        if B&D:common+=1;continue
        cross=sum(tuple(sorted((u,v))) in shadow for u in B for v in D)
        need(cross<=1,'two fixed cross edges')
        if cross:fixed+=1
        else:free+=1
    need((common,fixed,free)==(L,W,45-L-W),'capacity definitions disagree')
    lower=(70 if cyclic else 71)-30-S
    if cyclic:
        need((S,L,W,free,lower)==(5,5,5,35,35),'cyclic equality')
    else:need(lower>free,'forest not excluded')
    return signature,dict(kind='cycle' if cyclic else 'forest',S=S,L=L,W=W,optional_lower=lower,optional_upper=free)
def main():
    area.check_pi_bounds()
    spherical=[]
    for t,c,a,h in [(Fraction(1893,4000),69,4,0),(Fraction(951,2000),70,5,4)]:
        val,q,s,r=area.upper_bound(t,c,a,h)
        need(val<1,'sphere margin')
        spherical.append(dict(t=str(t),ceiling=c,upper=area.decimal_out(val,upward=True)))
    t=Fraction(57,125)
    p11=11*(3*area.root_ceil(t)-2)+63*area.pair_upper(t)
    need(p11<Fraction(996,1000),'eleven bases')
    table=Path(__file__).with_name('ten.g6').read_bytes()
    need(hashlib.sha256(table).hexdigest()=='8c6e0831c96120a43319c3f91a088b71b9e9153c91f717af46f65cd871e29f99','table digest')
    rows=[counts(frames(l)) for l in table.decode().splitlines()]
    sizes,supports=overlaps_as_graphs()
    other={shape(frames(graph6(h)))[0] for h in supports}
    need(len(rows)==len(supports)==len(other)==46 and {sig for sig,_ in rows}==other,'complete isomorphism check')
    bins=[sum(d*(d-1)//2 for d in Counter(a).values()) for a in itertools.product(range(3),repeat=5)]
    need(len(bins)==243 and min(bins)==2 and 5*min(bins)>comb(5,2)-5,'cyclic packing')
    print(json.dumps(dict(sphere=spherical,b11_failure_upper=area.decimal_out(p11,upward=True),forest_shapes=45,cycle_shape=20,tree_types=sizes,collision_maps=len(bins),minimum_pair_collisions=min(bins),rows=[r for _,r in rows]),indent=2))
if __name__=='__main__':main()

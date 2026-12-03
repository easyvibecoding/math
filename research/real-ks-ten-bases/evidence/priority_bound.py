"""Count the optional basis-pair capacity and the private-first-loss improvement on supplied skeletons."""
import itertools,collections,sys,json
from pathlib import Path
def frames(s,n):
    N=ord(s[0])-63
    bits=''.join(f'{ord(c)-63:06b}' for c in s[1:])
    return [tuple(i for i in range(n) if bits[j*(j-1)//2+i]=='1') for j in range(n,N)]
def profile(f,n):
    deg=collections.Counter(x for b in f for x in b)
    owner={x:[i for i,b in enumerate(f) if x in b] for x in range(n)}
    e={p for b in f for p in itertools.combinations(b,2)}
    assert len(e)==3*len(f) and all(deg[x] for x in range(n))
    private=sum(deg[x]==deg[y]==1 for x,y in e)
    blocked=sum(min(deg[x],deg[y])==1 for x,y in e)
    neigh=[{v for v in range(n) if tuple(sorted((u,v))) in e} for u in range(n)]
    slots=set();candidates=[]
    for x in range(n):
        near={x}
        for _ in range(3):near|=set.union(set(),*(neigh[v] for v in near))
        for y in range(x+1,n):
            if y in near:continue
            labels={tuple(sorted((i,j))) for i in owner[x] for j in owner[y]}
            assert all(not(set(f[i])&set(f[j])) for i,j in labels)
            candidates.append(labels);slots.add(min(labels))
    # greedily choose a smaller hitting set for all admissible optional edges' possible frame pairs.
    left=list(candidates);cover=[]
    while left:
        freq=collections.Counter(z for L in left for z in L)
        z=min(freq,key=lambda z:(-freq[z],z));cover.append(z);left=[L for L in left if z not in L]
    cover=list(slots) if len(slots)<len(cover) else cover
    assert all(set(cover)&L for L in candidates)
    visited=set();cc=0
    def bfs(i):
        visited.add(i)
        for j in range(len(f)):
            if j not in visited and set(f[i])&set(f[j]):bfs(j)
    for i in range(len(f)):
        if i not in visited:bfs(i);cc+=1
    return dict(old_private=private,blocked=blocked,components=cc,old_slots=len(slots),cover=sorted(cover),optional_upper=len(cover))
def main(p,n,b):
    r=[]
    for l in p.read_text().splitlines():
        f=frames(l,n);assert len(f)==b
        s=profile(f,n)
        C= (71 if s['components']==5 else 70) if b==10 else 64
        s['optional_lower']=C-6*b+s['blocked'];s['excluded']=s['optional_lower']>s['optional_upper']
        r.append(s)
    print(json.dumps(dict(order=n,b=b,structures=len(r),excluded=sum(s['excluded'] for s in r),rows=r),separators=(',',':')))
if __name__=='__main__':main(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))

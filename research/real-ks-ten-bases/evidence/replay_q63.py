"""Independent replay of the published q63 transversal and its twenty-cube cover."""
from itertools import combinations
from collections import deque
from pathlib import Path
import hashlib,json
def need(ok,label):
    if not ok:raise ValueError(label)
def main():
    data=Path('q63.cert').read_bytes()
    need(hashlib.sha256(data).hexdigest()=='a453227d9c98fe108f88372fff79c7da066eb73f8170c44b83cf23890c0c3947','publication manifest')
    lines=data.decode().splitlines()
    bases=[tuple(map(int,s.split(','))) for s in lines[0].split()[2:]]
    mask=int(lines[1].split()[1],16)
    ones=[u for u in range(24) if mask>>u&1]
    need(len(bases)==18 and all(len(set(fr)&set(ones))==1 for fr in bases),'transversal')
    edges={p for f in bases for p in combinations(f,2)}
    paths=[]
    for i,j in combinations(ones,2):
        q=deque([[i]])
        while q:
            path=q.popleft()
            if path[-1]==j:break
            if len(path)<=3:
                q.extend(path+[w] for w in range(24) if w not in path and tuple(sorted((path[-1],w))) in edges)
        else:raise ValueError('unblocked pair')
        need(len(path) in (3,4),'not a triangle or square')
        if len(path)==3:need(tuple(sorted(path)) not in bases,'prescribed triangle')
        paths.append(path)
    ks=[list(map(int,line.split()[1:])) for line in lines[2:-1]]
    piv=[x[-1] for x in ks[:-1]]
    need(len(ks)==20 and len(set(piv))==len(piv) and all(j>0 for j in piv),'pivot list')
    need(ks[:-1]==[[-z for z in piv[:i]]+[k] for i,k in enumerate(piv)] and ks[-1]==[-z for z in piv],'partition')
    print(json.dumps(dict(transversal=ones,bases=len(bases),pairs=len(paths),blocked_by_triangles=sum(len(p)==3 for p in paths),blocked_by_squares=sum(len(p)==4 for p in paths),paths=paths,cubes=len(ks),verdict='single transversal colors every allowed completion'),indent=2))
if __name__=='__main__':main()

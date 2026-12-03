"""Independently rebuild the public cyclic edge-completion CNF from the fixed incidence row."""
import argparse,hashlib,itertools
from collections import Counter
from itertools import combinations
from pathlib import Path
def require(ok,why):
    if not ok:raise ValueError(why)
def pair(i,j):return tuple(sorted((i,j)))
def formula(bases, n=25):
    shadow = {p for b in bases for p in itertools.combinations(b, 2)}
    incompatible = [{v for u, v in shadow if u == i} |
                    {u for u, v in shadow if v == i} for i in range(n)]
    optional = []
    for u in range(n):
        near = {u}
        for _ in range(3):
            near |= set().union(*(incompatible[v] for v in near))
        optional.extend((u, v) for v in range(u + 1, n) if v not in near)
    names = {p: i + 1 for i, p in enumerate(sorted(shadow) + optional)}
    base_set = set(bases)
    clauses = [[names[p]] for p in sorted(shadow)]

    def no_cycle(walk):
        needed = [tuple(sorted((i, j))) for i, j in zip(walk, walk[1:] + walk[:1])]
        if all(p in names for p in needed):
            return [-names[p] for p in needed]
        return None

    for triangle in itertools.combinations(range(n), 3):
        if triangle not in base_set:
            clause = no_cycle(triangle)
            if clause is not None:
                clauses.append(clause)
    for a, b, c, d in itertools.combinations(range(n), 4):
        for cycle in [(a, b, c, d), (a, b, d, c), (a, c, b, d)]:
            clause = no_cycle(cycle)
            if clause is not None:
                clauses.append(clause)

    for vertex in range(n):
        fixed_degree = sum(vertex in p for p in shadow)
        if fixed_degree < 2:
            raise ValueError("every ray must lie in a basis")
        if fixed_degree == 2:
            clauses.append([names[p] for p in optional if vertex in p])
    transversals = set()

    def visit(ones, ruled_out):
        pending = [set(b) - ruled_out for b in bases if not (ones & set(b))]
        if not pending:
            transversals.add(tuple(sorted(ones)))
            return
        choices = min(pending, key=len)
        for v in sorted(choices):
            visit(ones | {v}, ruled_out | incompatible[v])

    visit(set(), set())
    for ones in sorted(transversals):
        clauses.append([names[p] for p in itertools.combinations(ones, 2) if p in names])
    return len(names), clauses


def main(out):
    here=Path(__file__).resolve().parent
    record=here/'generators20.txt'
    table=(here.parent/'ten.g6').read_bytes()
    require(hashlib.sha256(table).hexdigest()=='8c6e0831c96120a43319c3f91a088b71b9e9153c91f717af46f65cd871e29f99','table')
    ln=table.decode().splitlines()[20]
    bits=''.join(f'{ord(c)-63:06b}' for c in ln[1:])
    bases=sorted(tuple(v for v in range(25) if bits[b*(b-1)//2+v]=='1') for b in range(25,35))
    shadow={p for b in bases for p in combinations(b,2)}
    neighbors=[{w for u,w in shadow if u==i}|{u for u,w in shadow if w==i} for i in range(25)]
    optional=[]
    for i in range(25):
        near={i}
        for _ in range(3):near|=set().union(*(neighbors[v] for v in near))
        optional.extend((i,j) for j in range(i+1,25) if j not in near)
    offset=len(shadow);oid={p:i+1 for i,p in enumerate(optional)}
    width,clauses=formula(bases)
    require(width==len(optional)+offset,"base width")
    for line in record.read_text().splitlines():
        typ,*tail=line.split()
        require(typ=='gen','unexpected receipt')
        if typ=='gen':
            p=list(map(int,tail))
            require(sorted(p)==list(range(25)) and {tuple(sorted(p[u] for u in B)) for B in bases}==set(bases),"basis automorphism")
            gen=[0]+[oid[pair(p[u],p[v])] for u,v in optional]
            # If current bit vector is lexicographically minimal in its finite orbit,
            # all these one-sided prefix implications have a consistent extension.
            prefix=0
            for i,j in enumerate(gen[1:],1):
                if i==j:continue
                x,y=offset+i,offset+j
                width+=1
                if prefix:
                    clauses.extend(([-prefix,-x,y],[-prefix,x,y,width],[-prefix,-x,-y,width]))
                else:clauses.extend(([-x,y],[x,y,width],[-x,-y,width]))
                prefix=width

    # Check the incidence-forest hypothesis by edge-by-edge union-find.
    uf=list(range(35))
    def rep(i):
        while uf[i]!=i:i=uf[i]
        return i
    cycle=False
    for b,fr in enumerate(bases,25):
        for v in fr:
            a,c=rep(b),rep(v)
            if a==c:cycle=True
            else:uf[a]=c
    m=Counter(v for fr in bases for v in fr)
    private=sum(min(m[i],m[j])==1 for i,j in shadow)
    required=private+(10 if cycle else 11)
    # Keep the input labels of bases; encode a partition of the optional pairs.
    bits=''.join(f'{ord(c)-63:06b}' for c in ln[1:])
    frames=[[v for v in range(25) if bits[b*(b-1)//2+v]=='1'] for b in range(25,35)]
    require(set(tuple(f) for f in frames)==set(bases),'frame order')
    groups={}
    for i,(u,v) in enumerate(optional,1):
        labels=[tuple(sorted((b,c))) for b,f in enumerate(frames) if u in f for c,g in enumerate(frames) if v in g]
        chosen=min(labels)
        require(chosen[0]!=chosen[1] and not (set(frames[chosen[0]]) & set(frames[chosen[1]])),'slots require disjoint frames')
        groups.setdefault(chosen,[]).append(i)
    slots=[]
    for label,eds in sorted(groups.items()):
        width+=1
        clauses.append([-width]+[offset+edge for edge in eds])
        # Cross pairs between disjoint frames form a clique of incompatible edge selectors.
        # Verify the mathematical reason for each pair in this specific partition.
        f,g=(set(frames[j]) for j in label)
        for x,y in combinations(eds,2):
            e1,e2=optional[x-1],optional[y-1]
            l1,r1=next(z for z in e1 if z in f),next(z for z in e1 if z in g)
            l2,r2=next(z for z in e2 if z in f),next(z for z in e2 if z in g)
            if l1==l2:require(tuple(sorted((l1,r1,r2))) not in bases,'extra triangle')
            elif r1==r2:require(tuple(sorted((r1,l1,l2))) not in bases,'extra triangle')
            else:require(len({l1,l2,r1,r2})==4,'square')
        slots.append(width)
    previous={}
    for i,x in enumerate(slots,1):
        current={}
        for j in range(1,min(i,required)+1):
            width+=1;current[j]=width
            base=[-width]+([previous[j]] if j in previous else [])
            clauses.append(base+[x])
            if j>1:clauses.append(base+[previous[j-1]])
        previous=current
    clauses.append([previous[required]])
    with out.open('w') as f:
        f.write(f'p cnf {width} {len(clauses)}\n')
        for cl in clauses:f.write(' '.join(map(str,cl+[0]))+'\n')
    digest=hashlib.sha256(out.read_bytes()).hexdigest()
    require(digest=='0829d613856162d2fed9c42925678f985c69603e0dcca82b9708a58192887355','changed formula')
    print(digest)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('output',type=Path);main(ap.parse_args().output)

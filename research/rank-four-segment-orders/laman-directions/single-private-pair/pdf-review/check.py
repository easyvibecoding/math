from itertools import combinations, permutations, product
from fractions import Fraction
from collections import deque
from random import Random
from math import comb


def color(word, length):
    A, B = word[:length], word[length:]
    edges = frozenset(tuple(sorted((x,y))) for block in (A,B) for x,y in zip(block,block[1:]))
    blocks = tuple(sorted(tuple(sorted(b)) for b in ((A[-1],B[0]),(B[-1],A[0]))))
    return edges, blocks


def ringcases(n):
    for rlength in range(2,n//2+1):
        R=color(tuple(range(n)),rlength)
        yield R, sorted({B for blength in range(2,n//2+1) for P in permutations(range(n)) if not (R[0] & (B:=color(P,blength))[0])}, key=lambda B:(sorted(B[0]),B[1]))


def strictframe(n,R,B,flip_r,flip_b):
    for Xorder in permutations(range(n)):
        N=4*n; offsets=2*n
        adj=[[] for _ in range(N)]; deg=[0]*N
        rank = {k:i for i,k in enumerate(Xorder)}
        def opposite(x): return (x+offsets)%N
        def push(x,y):
            adj[x].append(y);deg[y]+=1
        def link(x,y):
            push(x,y);push(opposite(y),opposite(x))
        for u,v in zip(Xorder,Xorder[1:]): link(u,v)
        for edges, reverse in [(R[0],False),(B[0],True)]:
            for u,v in edges:
                if (rank[u]>rank[v])^reverse: u,v=v,u
                link(u+n,v+n)
        for i in R[1][flip_r]: link(i,n+i)
        for i in R[1][1-flip_r]: link(n+i,i)
        for i in B[1][flip_b]: link(i,opposite(n+i))
        for i in B[1][1-flip_b]: link(opposite(n+i),i)
        ends=deque(i for i in range(N) if not deg[i]); topo=[]
        while ends:
            u=ends.popleft();topo.append(u)
            for v in adj[u]:
                deg[v]-=1
                if deg[v]==0: ends.append(v)
        if len(topo)<N: continue
        rr={k:i for i,k in enumerate(topo)}
        vals=[rr[i]-rr[opposite(i)] for i in range(offsets)]
        X,Y=vals[:n],vals[n:]
        p=[a-b for a,b in zip(X,Y)];q=[a+b for a,b in zip(X,Y)]
        assert all(abs(p[u]-p[v])<abs(q[u]-q[v]) for u,v in R[0])
        assert all(abs(p[u]-p[v])>abs(q[u]-q[v]) for u,v in B[0])
        for values,profile,f in [(p,R,flip_r),(q,B,flip_b)]:
            assert max(values[i] for i in profile[1][f])<0<min(values[i] for i in profile[1][1-f])
        return p,q


def rows(n,R,B):
    U=n; V=n+1
    data={i:[[],[]] for i in range(n+2)}
    for pos,(edges,blocks) in enumerate((R,B)):
        w=n+pos
        for u,v in edges:
            data[u][pos].append(v); data[v][pos].append(u)
        for k,block in enumerate(blocks):
            for i in block:
                data[i][pos].append(w); data[w][k].append(i)
    assert all(len(a)==len(b)==2 for a,b in data.values())
    return data


def parity_consistent(n,R,B):
    data=rows(n,R,B); N=n+2
    triangles={t:i for i,t in enumerate(combinations(range(N+1),3))}
    m=len(triangles); pivots={}
    for i,(A,B) in data.items():
        for a,b in product(A,B):
            kinds=(tuple(sorted((i,a,b))),tuple(sorted((i,a,N))),tuple(sorted((i,b,N))))
            row=sum(1<<triangles[k] for k in kinds) + (1<<(m+i))
            rhs=(a>b)
            while row:
                k=row.bit_length()-1
                if k not in pivots:
                    pivots[k]=row,rhs;break
                prior,val=pivots[k];row^=prior;rhs^=val
            if not row and rhs: return False
    return True


def valid_lines(lines,data):
    intersections={}
    js=range(len(lines))
    for v,w in combinations(js,2):
        M,C=lines[v];m,c=lines[w]
        if M==m: return False
        intersections[v,w]=intersections[w,v]=Fraction(c-C,M-m)
    for i,(A,B) in data.items():
        if len({intersections[i,h] for h in js if h!=i})!=len(js)-1: return False
        a,b=([intersections[i,h] for h in l] for l in (A,B))
        if not (max(a)<min(b) or max(b)<min(a)): return False
    return True


def concrete_frame(n,R,B,p,q):
    # Enumerate deterministically very small integer jitters of the exact strict point.
    # Strict constraints persist. Vertical U,V are made finite-slope with abscissa
    # x=±1+eps*y, then all affine lines undergo x'=x+eps*y to give unequal slopes.
    rng=Random(6473)
    data=rows(n,R,B)
    for D in (1009,10007,100003):
        for _ in range(40):
            P=[D*x+rng.randrange(-5,6) for x in p]
            Q=[D*x+rng.randrange(-5,6) for x in q]
            base=[(Q[i]-P[i],P[i]+Q[i],2*D) for i in range(n)] # ay=mx+c
            # x=±1+eps*y: choose different tilts. y=D*(x+1) or y=2D*(x-1).
            base.extend([(D,D,1),(2*D,-2*D,1)])
            # Avoid denominator issues by taking out the rational divisors and cross-products.
            lin=[(Fraction(m,a), Fraction(c,a)) for m,c,a in base]
            if len({x for x,_ in lin})!=len(lin): continue
            allint={}
            for i,j in combinations(range(n+2),2):
                a,b=lin[i];c,d=lin[j]
                allint[i,j]=allint[j,i]=(d-b)/(a-c)
            if any(len({allint[i,j] for j in range(n+2) if i!=j}) != n+1 for i in range(n+2)): continue
            for i,(A,B) in data.items():
                a,b=([allint[i,j] for j in P] for P in (A,B))
                if not (max(a)<min(b) or max(b)<min(a)): break
            else:
                return lin
    return None


def go():
    for n in (4,5):
        count=0; frames_by_orientation=[]; not_parity=0
        for R,Bs in ringcases(n):
            for B in Bs:
                count+=1
                frames={o:f for o in product(range(2),repeat=2) if (f:=strictframe(n,R,B,*o))}
                parity=parity_consistent(n,R,B)
                not_parity+=not parity
                if n==4:
                    print('n=4 pos',count,'blue',sorted(B[0]),B[1],'parity consistent',parity,'good orientations',list(frames),'p,q',next(iter(frames.values()),None))
                    if parity and not frames:
                        rng=Random(29); data=rows(n,R,B)
                        for step in range(10000):
                            lines=list(zip(rng.sample(range(-9,10),n+2),rng.sample(range(-11,12),n+2)))
                            if valid_lines(lines,data):
                                print('explicit n=4 lines y=mx+b',lines);break
                        else: print('No generic n4 sample found')
                if n==5:
                    assert frames
                    assert concrete_frame(n,R,B,*next(iter(frames.values())))
                frames_by_orientation.append(len(frames))
        print('n',n,'canonical',count,'parity inconsistent',not_parity,'good orientations per profile',frames_by_orientation)
    XX,YY,AA,BB,ZZ,WW=range(6)
    n=6
    for fr,fb in product(range(2),repeat=2):
        R=color((XX,YY,WW,AA,ZZ,BB) if not fr else (YY,XX,WW,AA,ZZ,BB),2)
        B=color((AA,BB,ZZ,XX,WW,YY) if not fb else (BB,AA,ZZ,XX,WW,YY),2)
        frames={o:f for o in product(range(2),repeat=2) if (f:=strictframe(n,R,B,*o))}
        print('six no-gap relative endpoint matchings',fr,fb,'good orientations',list(frames),'p,q',next(iter(frames.values()),None))
        assert frames and concrete_frame(n,R,B,*next(iter(frames.values())))

if __name__=='__main__': go()

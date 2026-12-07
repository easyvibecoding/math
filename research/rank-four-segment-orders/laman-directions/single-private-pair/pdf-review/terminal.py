from itertools import permutations,combinations
from collections import Counter


def edges(paths):
    return {frozenset((a,b)) for path in paths for a,b in zip(path,path[1:])}


def bpaths(n):
    allv=set(range(n))
    for l in range(2,n//2+1):
        for A in combinations(range(n),l):
            if l*2==n and 0 not in A: continue
            for p in permutations(A):
                if p[0]>p[-1]:continue
                for q in permutations(sorted(allv-set(A))):
                    if q[0]<q[-1]:yield (p,q)


def graphpath(paths,private):
    ns={i:set() for seq in paths for i in seq}
    for seq in paths:
        for a,b in zip((private,)+seq,seq+(private,)):
            if a in ns:ns[a].add(b)
            if b in ns:ns[b].add(a)
    return ns,{frozenset((i,j)) for i in ns for j in ns[i]}


def quartets(paths,opposite_edges):
    return [frozenset((a,b,c,d)) for path in paths for a,b,c,d in zip(path,path[1:],path[2:],path[3:])
            if all(frozenset(pair) in opposite_edges for pair in ((c,a),(a,d),(d,b)))]


def short_and_centers(paths,opposite_paths):
    short={frozenset(path) for path in paths if len(path)==2}
    tris={b for path in opposite_paths for a,b,c in zip(path,path[1:],path[2:]) if frozenset((a,c)) in short}
    return short,tris


def one(n,R,B):
    nr,er=graphpath(R,n);nb,eb=graphpath(B,n+1)
    if er&eb:return None
    if any(nr[i] not in er|eb and nb[i] not in er|eb for i in range(n)):return None
    tiles=quartets(R,eb);tilesB=quartets(B,er)
    shR,trB=short_and_centers(R,B);shB,trR=short_and_centers(B,R)
    sh=set().union(*shR,*shB)
    tr=trR|trB
    assert set(tiles)==set(tilesB) and len(tiles)==len(set(tiles))
    used=set()
    for T in tiles:
        assert not used&T, (n,R,B,tiles)
        used.update(T)
    assert not used&sh and not used&tr and not sh&tr
    assert used|sh|tr==set(range(n)) and len(sh|tr)<=6, (n,R,B,tiles,sh,tr)
    distinction='shared-center' if trR&trB else 'distinct-centers' if trR and trB else 'one-center' if tr else 'no-center'
    return len(tiles),len(sh),distinction


def go():
    for n in range(5,10):
        tally=Counter()
        for B in bpaths(n):
            Be=edges(B)
            for l in range(2,n//2+1):
                R=tuple(range(l)),tuple(range(l,n))
                if edges(R)&Be:continue
                h=one(n,R,B)
                if h:tally[h]+=1
        print(n,'blue pairs ignoring private matching',sum(tally.values()),'labeled with two choices',sum(tally.values())*2,dict(tally),flush=True)
    # An explicit ten-support terminal with a red interior gap not present below ten.
    R=((0,1),(5,6,7,8,9,2,4,3));B=((2,3),(4,0,5,1,8,6,9,7))
    assert one(10,R,B)==(1,4,'distinct-centers')
    print('n=10 explicit red-gap control:',R,B)

if __name__=='__main__':go()

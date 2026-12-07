from check import color,rows,valid_lines,concrete_frame,strictframe
from terminal import bpaths,one
from itertools import combinations,product
from fractions import Fraction as F


def literal(lines,data):
    assert valid_lines(lines,data)
    N=len(lines)
    def point(i,x):
        m,c=lines[i];return x,m*x+c
    def abscissa(i,j):
        a,b=lines[i];c,d=lines[j];return F(d-b,a-c)
    P={}; segments={}
    for i,(A,B) in data.items():
        marks=[{tuple(sorted((i,j))):abscissa(i,j) for j in block} for block in (A,B)]
        lo,hi=sorted((min(f.values()),max(f.values())) for f in marks)
        assert lo[1] < hi[0]
        allx={abscissa(i,j) for j in range(N) if j!=i}
        add=[lo[1]+(hi[0]-lo[1])*F(k,3*N) for k in range(1,3*N)]
        add=[x for x in add if x not in allx][:2]
        extras={(-1,i,j):x for j,x in enumerate(add)}
        assert len(extras)==2
        for j,F_ in enumerate(marks):
            F_=F_|extras
            for k,x in F_.items():
                y=point(i,x)
                if k in P:assert y==P[k]
                P[k]=y
            segments[i,j]=min(F_.values()),max(F_.values()),set(F_)
    assert len(set(P.values()))==len(P)
    assert all(sum(k in F_ for _,_,F_ in segments.values())==2 for k in P)
    assert all(len(F_)==4 for _,_,F_ in segments.values())
    for (i,_),(lo,hi,F_) in segments.items():
        for k,(x,y) in P.items():assert (lo<=x<=hi and y==point(i,x)[1]) == (k in F_)
    return len(P),len(segments),len(P)*len(segments)


def check_frame(p,q,R,B):
    n=len(p)
    for xy,zi,co in ((p,q,R),(q,p,B)):
        assert all(abs(xy[i]-xy[j])<abs(zi[i]-zi[j]) for i,j in co[0])
        for a,b in co[1]:assert xy[a]*xy[b]>0
        assert xy[co[1][0][0]]*xy[co[1][1][0]]<0
    lines=concrete_frame(n,R,B,p,q); assert lines
    print('n=',n,'layout',literal(lines,rows(n,R,B)),'lines [m,b]',[[str(t) for t in L] for L in lines])


def colors(p1,p2,low):
    R=color(p1+p2,len(p1))
    if tuple(sorted(low)) not in R[1]:
        R=color(p1[::-1]+p2,len(p1))
    assert tuple(sorted(low)) in R[1]
    return R


def go():
    print('four-support base exact positive',literal([(-7,5),(-8,-2),(-1,1),(2,4),(7,6),(8,-10)],rows(4,color((0,1,2,3),2),color((0,3,2,1),2))))
    print('8: two full-blue-path tiles with opposite local endpoint signs')
    R=colors((0,1,2,3),(4,5,6,7),(0,4));B=colors((2,0,3,1),(6,4,7,5),(2,5))
    check_frame([-30,-10,10,30]*2,[-28,12,-12,28,-7,-29,29,7],R,B)
    print('10: two triangles distinct, red gap and asymmetric blue a-port adjustment')
    R=colors((0,1),(5,6,7,8,9,2,4,3),(0,5));B=colors((2,3),(4,0,5,1,8,6,9,7),(2,4))
    p=(-1,1,-10,10,0,-1000,F(-2401,2),F(-3213,8),-400,F(1601,2)); q=(-100,20,-1,1,-100,0,F(1599,2),F(1,8),2,F(-2399,2))
    check_frame([8*x for x in p],[8*x for x in q],R,B)

if __name__=='__main__':go()

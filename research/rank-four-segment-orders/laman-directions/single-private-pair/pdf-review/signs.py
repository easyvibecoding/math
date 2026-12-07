from check import rows, ringcases, valid_lines
from itertools import combinations, product

def rref_row(K,mask,val):
    while mask:
        k=mask.bit_length()-1
        if k not in K: break
        row,b=K[k]; mask^=row;val^=b
    return mask,val

def add(K,mask,val):
    mask,val=rref_row(K,mask,val)
    if mask: K[mask.bit_length()-1]=(mask,val)
    return mask != 0 or val == 0

def norm_form(K,mask,val):
    # Reduce through every pivot, including ones below an unconstrained coefficient.
    for k in sorted(K,reverse=True):
        if (mask>>k)&1:
            m,b=K[k];mask^=m;val^=b
    return mask,val


def refutation(K,clauses):
    step=0; branches=0
    def rec(K,clauses):
        nonlocal step,branches
        choice=None; pending=[]
        for l,r in clauses:
            x,y=norm_form(K,*l),norm_form(K,*r)
            if x==(0,1) or y==(0,1): continue
            if x==(0,0) or y==(0,0) or x==y:
                m,b=max(x,y)
                if not add(K,m,1^b):return False
                step+=1
                return rec(K,clauses)
            if x[0]==y[0] and x[1]!=y[1]: continue # opposite signs
            pending.append((l,r))
            if choice is None or x[0].bit_count()<choice[0].bit_count():choice=x
        if choice is None:return True
        branches+=1
        m,b=choice
        J=K.copy()
        if add(J,m,1^b) and rec(J,pending): return True
        J=K.copy()
        return add(J,m,b) and rec(J,pending)
    return rec(K,clauses),branches,step


def go():
    n=4; N=n+2
    tris={t:i for i,t in enumerate(combinations(range(N+1),3))}
    m=len(tris)
    def chi(*w):
        return 1<<tris[tuple(sorted(w))], sum(a>b for a,b in combinations(w,2))%2
    cl=[]
    for i in range(N+1):
        for a,b,c,d in combinations(set(range(N+1))-{i},4):
            p,pv=chi(i,a,b); q,qv=chi(i,c,d); P=p^q,pv^qv
            p,pv=chi(i,a,c); q,qv=chi(i,b,d); Q=p^q,pv^qv^1
            p,pv=chi(i,a,d); q,qv=chi(i,b,c); R=p^q,pv^qv
            cl.append(((P[0]^Q[0],P[1]^Q[1]),(P[0]^R[0],P[1]^R[1])))
    for red,blues in ringcases(n):
        for ind,blue in enumerate(blues,1):
            data=rows(n,red,blue); pivots={}
            for i,(A,B) in data.items():
                for a,b in product(A,B):
                    mask= ((1<<m+i) ^ chi(i,a,b)[0] ^ chi(i,a,N)[0] ^ chi(i,b,N)[0])
                    assert add(pivots,mask,(a>b))
            print('base',ind,'comparison rank',len(pivots),'three-term clauses',len(cl),'sat, branch, force =',refutation(pivots,cl))
            if ind==3:
                lines=[(-7,5),(-8,-2),(-1,1),(2,4),(7,6),(8,-10)]
                assert valid_lines(lines,data)
                vecs=[(s,-1,c) for s,c in lines]+[(0,0,1)]
                def det(i,j,k):
                    a,b,c=vecs[i];d,e,f=vecs[j];g,h,t=vecs[k];return(a*(e*t-f*h)-b*(d*t-f*g)+c*(d*h-e*g))
                assert min(abs(det(*t)) for t in tris)>0
                z=sum((det(*t)<0)<<i for t,i in tris.items())
                for i,(A,B) in data.items():
                    a,b=A[0],B[0]
                    low=(a>b)^(((chi(i,a,b)[0] ^ chi(i,a,N)[0] ^ chi(i,b,N)[0])&z).bit_count()&1)
                    z|=low<<(m+i)
                for mask,val in pivots.values(): assert ((mask&z).bit_count()&1)==val
                for (p,pv),(q,qv) in cl: assert (((p&z).bit_count()&1)^pv) or (((q&z).bit_count()&1)^qv)

if __name__=='__main__': go()

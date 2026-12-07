"""Exact common-pole witnesses and free-layout controls for other core splits."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
F = runpy.run_path(str(HERE/"frame-network-replay.py"))
G,det = F["G"],F["det"]
line = F["EAR"]["line"]
BALANCED = ((1,0),(0,1),(-1,-1))
UNBALANCED = ((1,0),(1,1),(1,2))
BALANCED_BANK = {"TTT":(1,1,1,1,1,1),"TCC":(1,1,2,3,1,1),"TCM":(1,1,3,4,2,3),
                 "MCC":(2,1,5,7,1,8),"TMC":(2,3,3,5,1,1)}
UNBALANCED_BANK = {"MTT":(1,1,1,1,1,1),"CTM":(1,1,1,1,1,4),"CTC":(1,3,1,4,1,4),
                   "CMC":(1,7,1,6,8,8),"CMT":(2,3,1,1,1,1),"CCT":(2,3,2,1,5,1),
                   "CCM":(5,6,8,1,8,1)}


def profile(word):
    rows = {}
    for i,s in enumerate(word):
        p,q,x,y = (i-1)%3,(i+1)%3,i+3,(i-1)%3+3
        rows[i] = {"T":((p,x),(q,y)),"M":((q,x),(p,y)),"C":((p,q),(x,y))}[s]
        rows[i+3] = ((i,),((i+1)%3,))
    return rows


def from_ends(X, Y):
    lines = {i:line(X[i],Y[i-1]) for i in range(3)}
    lines.update({i+3:line(X[i],Y[i]) for i in range(3)})
    return lines


def positions(a,b,arcs):
    directions = [det(arcs[i],arcs[(i+1)%3]) for i in range(3)]
    K = [a[i]*a[(i+1)%3]*directions[i]-b[i-1]*a[(i+1)%3]*directions[(i+1)%3]
         +b[i-1]*b[i]*directions[i-1] for i in range(3)]
    inc,out = [],[]
    for i in range(3):
        inc.append(1-Q((a[i-1]+b[i-1])*b[(i-2)%3]*directions[(i-2)%3],K[i-1]))
        out.append(Q((a[i]+b[i])*a[(i+1)%3]*directions[i],K[i]))
    return inc,out


def pole_witness(word,scales,arcs):
    a,b = scales[:3],scales[3:]
    X,Y = [F["scale"](-m,u) for m,u in zip(a,arcs,strict=True)],[
           F["scale"](m,u) for m,u in zip(b,arcs,strict=True)]
    lines = from_ends(X,Y)
    for i,(p,q) in enumerate(zip(*positions(a,b,arcs),strict=True)):
        step = F["sub"](Y[i-1],X[i])
        j = 0 if step[0] else 1
        assert all((G["meeting"](lines,i,k)[j]-X[i][j])/step[j]==t
                   for k,t in (((i-1)%3,p),((i+1)%3,q)))

    def signs_preserved(layout):
        for i,v in enumerate(arcs):
            A,B = (G["meeting"](layout,i+3,j) for j in (i,(i+1)%3))
            idx = 0 if v[0] else 1
            if not A[idx]*v[idx]<0<B[idx]*v[idx]:
                return False
        return True

    return F["regular_layout"](lines,profile(word),{i+3:lines[i+3] for i in range(3)},
                               signs_preserved)


def free_witness(word):
    corners = ((Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1)))
    u = [F["sub"](corners[i],corners[i-1]) for i in range(3)]
    options={"T":(Q(3,4),Q(3,4)),"M":(Q(1,4),Q(1,4)),"C":(Q(2),Q(-1,2))}
    def shift(p,d,h):
        return tuple(x+h*y for x,y in zip(p,d,strict=True))
    X=[shift(corners[i],u[i],-options[letter][0]) for i,letter in enumerate(word)]
    Y=[shift(corners[i],u[(i+1)%3],options[word[(i+1)%3]][1]) for i in range(3)]
    lines = from_ends(X,Y)
    return F["regular_layout"](lines,profile(word),{})


def rotated(word):
    return {word[i:]+word[:i] for i in range(3)}


def replay():
    results = {"representatives":{}}
    for category,bank,arcs in (("balanced",BALANCED_BANK,BALANCED),
                               ("ordered_halfplane",UNBALANCED_BANK,UNBALANCED)):
        results["representatives"][category] = {word:pole_witness(word,scales,arcs)
                                                 for word,scales in bank.items()}
    words = sorted(set().union(*(rotated(w) for w in (*BALANCED_BANK,*UNBALANCED_BANK))))
    free = {''.join(w):free_witness(w) for w in product("TMC",repeat=3)}
    assert len(words)==16 and len(free)==27
    return {**results,"common_pole_words":words,
            "without_common_pole":sorted(free.keys()-set(words)),
            "free_layouts":len(free),"free_literal_pairs":sum(x["literal_pairs"] for x in free.values())}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True))

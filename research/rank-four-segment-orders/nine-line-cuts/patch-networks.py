"""Replay exact one-contact propagation across chains of two-line patches."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import count
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
CH = runpy.run_path(str(HERE/"chord_windows.py"))
T = runpy.run_path(str(HERE.parent/"single-block-cycle"/"triangle-interfaces-replay.py"))
G = T["G"]
Window,between,project = (CH[v] for v in ("Window","between","remote_choices"))
meet,through,plus,scale=(G[v] for v in ("meeting","through","plus","scaled"))


def order_key(w):
    return w.lower is not None,w.lower or 0,w.upper is None,w.upper or 0


def intersection(*windows):
    lo = max((w.lower for w in windows if w.lower is not None),default=None)
    hi = min((w.upper for w in windows if w.upper is not None),default=None)
    return Window(lo,hi) if lo is None or hi is None or lo<hi else None


def any_value(windows,avoid=()):
    for w in sorted(set(windows),key=order_key):
        z = between(w.lower,w.upper,avoid=avoid)
        if z is not None:
            return z
    return None


def leftmost(windows):
    # Returns None for the infimum at minus infinity; input is nonempty.
    return None if any(w.lower is None for w in windows) else min(w.lower for w in windows)


def affine(w,base,factor):
    values = tuple(None if p is None else base+factor*p for p in (w.lower,w.upper))
    return Window(*(values if factor>0 else values[::-1]))


def fixed_c(Aw,Dw,Bw,c,p_single,q_single):
    if c in (0,1):
        return None
    for _,rows,(al,ah),(dl,dh),order,side,*_ in CH["branch_systems"](
            Aw,Dw,Bw,Window(),p_single,q_single,None):
        solution = CH["strict_point"]([(k,u-v*c,Q(0)) for k,u,v in rows])
        if solution is None:
            continue
        m,_ = solution
        n = -m*c
        d = between(max((w.at(m,n) for w in dl),default=None),
                    min((w.at(m,n) for w in dh),default=None),avoid=(0,1))
        lo,hi = [w.at(m,n) for w in al],[w.at(m,n) for w in ah]
        (lo if order>0 else hi).append(d)
        (lo if side>0 else hi).append(m*d+n)
        a = between(max(lo,default=None),min(hi,default=None),avoid=(0,1))
        b = m+n
        assert Bw.contains(b) and Aw.contains(a) and Dw.contains(d)
        return a,d,b,c
    return None


@dataclass(frozen=True)
class Patch:
    p: str
    q: str
    left: str
    right: str
    zero: tuple
    along_x: tuple
    along_y: tuple
    b_frame: tuple
    c_frame: tuple
    single_p: str
    single_q: str

    def b_window(self,w):
        offset,factor = self.b_frame
        return affine(w,-offset/factor,1/factor)

    def outputs(self,inputs):
        result = set()
        for w in inputs:
            intervals = project(Window(),Window(),self.b_window(w),Window(),
                                self.single_p,self.single_q,port="c")
            result |= {affine(z,*self.c_frame) for z in intervals}
        return sorted(result,key=order_key)

    def install(self,inputs,out):
        offset,factor = self.c_frame
        c = (out-offset)/factor
        for w in inputs:
            ans = fixed_c(Window(),Window(),self.b_window(w),c,self.single_p,self.single_q)
            if ans is None:
                continue
            a,d,b,c = ans
            def at(x,y):
                return plus(self.zero,plus(scale(x,self.along_x),scale(y,self.along_y)))
            p = through(at(a,0),at(0,b))
            q = through(at(d,0),at(c,1-c))
            u,h = self.b_frame
            return {self.p:p,self.q:q},u+h*b
        raise AssertionError("a projected port could not be reconstructed")


def forward(patches,gates,first):
    current,stages = [first],[]
    for i,patch in enumerate(patches):
        reachable = patch.outputs(current)
        stages.append((current,reachable))
        if not reachable:
            return None,stages
        if i==len(gates):
            return reachable,stages
        old_left,old_right = gates[i]
        allowed = [w for x in reachable if (w:=intersection(x,Window(upper=old_right)))]
        if not allowed:
            return None,stages
        bound = leftmost(allowed)
        current = [Window(lower=old_left if bound is None else max(old_left,bound))]
    raise AssertionError("closed scan syntax")


def restore(patches,gates,stages,finish,avoid):
    actual,positions = {},[]
    for i in reversed(range(len(patches))):
        patch = patches[i]
        lines,begin = patch.install(stages[i][0],finish)
        actual.update(lines)
        positions.append((begin,finish))
        if i:
            limit = min(begin,gates[i-1][1])
            candidates = [w for o in stages[i-1][1] if (w:=intersection(o,Window(upper=limit)))]
            finish = any_value(candidates,avoid[patch.left])
            assert finish is not None
    return actual,list(reversed(positions))


def genericize(lines,fixed,profile):
    target = dict(fixed)
    for name in sorted(lines.keys()-fixed.keys()):
        for k in count(1):
            candidate = target|{name:(Q(k),Q(-1),Q(k*k+5))}
            if G["generic"](candidate):
                target = candidate
                break
    for k in count(1):
        t = Q(1,2**k)
        draw = {v:plus(scale(1-t,p),scale(t,target[v])) for v,p in lines.items()}
        if G["generic"](draw) and G["orders_valid"](profile,draw):
            return draw


def example(size,ring):
    remotes = [f"R{i}" for i in range(size if ring else size+1)]
    source = G["parabola_lines"](remotes+[f"{u}{i}" for i in range(size) for u in "XPQ"])
    profile,patches,gates,orientations = {},[],[],{}
    cut = None
    def xmark(u,v,orientation=1):
        return orientation*meet(source,u,v)[0]
    for j,l in enumerate(remotes):
        prev = f"Q{(j-1)%size}"
        nxt = f"P{j%size}"
        if not ring and j in (0,size):
            profile[l] = ((nxt if j==0 else prev,),)
            orientations[l] = 1
            continue
        orientation = 1 if xmark(l,prev)<xmark(l,nxt) else -1
        lo,hi = xmark(l,prev,orientation),xmark(l,nxt,orientation)
        mid = (lo+hi)/2
        on_line = {xmark(l,name,orientation) for name in source if l!=name}
        pins = between(lo,mid,on_line),between(mid,hi,on_line)
        if j==0:
            cut = pins[0],pins[1],mid
        else:
            gates.append(pins)
        guards = f"L{j}",f"H{j}"
        for v,position in zip(guards,pins,strict=True):
            x = position*orientation
            a,b,c = source[l]
            p = x,-(a*x+c)/b
            for k in count(1):
                case = source|{v:through(p,(Q(k),Q(k*k+31)))}
                if G["generic"](case):
                    source = case
                    break
            profile[v] = ((l,),)
        profile[l] = ((prev,guards[0]),(nxt,guards[1]))
        orientations[l] = orientation
    for i in range(size):
        x,p,q = (f"{v}{i}" for v in "XPQ")
        y,z = remotes[i],remotes[(i+1)%len(remotes)]
        zero,XZ,YZ = (meet(source,u,v) for u,v in ((x,y),(x,z),(y,z)))
        dx,dy = (tuple(a-b for a,b in zip(p,zero,strict=True)) for p in (XZ,YZ))
        br=(zero[0]*orientations[y],dy[0]*orientations[y])
        cr=(YZ[0]*orientations[z],(XZ[0]-YZ[0])*orientations[z])
        profile[x] = ((p,q),)
        singles=[]
        for line,nbs,reverse in ((p,(x,y,q),False),(q,(x,z,p),True)):
            role=sorted(range(3),key=lambda j:xmark(line,nbs[j]),reverse=reverse)[0]
            singles.append(("common","remote","mutual")[role])
            profile[line] = ((nbs[role],),tuple(u for u in nbs if u!=nbs[role]))
        patches.append(Patch(p,q,y,z,zero,dx,dy,br,cr,*singles))
    assert G["orders_valid"](profile,source)
    old = {k:v for k,v in source.items() if not k.startswith(("P","Q"))}
    avoid = {name:{orientations[name]*meet(old,name,v)[0] for v in old if v!=name}
             for name in remotes}
    first = Window(lower=max(cut[0],cut[2])) if ring else Window()
    possible,stages = forward(patches,gates,first)
    assert possible
    if ring:
        possible = [w for a in possible if (w:=intersection(a,Window(upper=min(cut[1],cut[2]))))]
    finish = any_value(possible,avoid[patches[-1].right])
    assert finish is not None
    solution,positions = restore(patches,gates,stages,finish,avoid)
    layout = genericize(old|solution,old,profile)
    return {"pairs":size,"profile":profile,"fixed":old,"layout":layout,"cut":cut,
            "layer_interval_counts":[len(s[1]) for s in stages],"remote_positions":positions,
            **G["literal"](profile,layout)}


def replay():
    return {"chain_4":example(4,False),"chain_7":example(7,False),"ring_4":example(4,True)}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

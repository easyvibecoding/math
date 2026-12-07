"""Exact local line lifting with prescribed signs of linear observations."""

from fractions import Fraction as F
from itertools import combinations, count, permutations
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
A = runpy.run_path(str(HERE.parent/"shared-subdivision"/"anchored-smoothing-replay.py"))
G = runpy.run_path(str(HERE/"replay.py"))
reduce_rows,row_expansion,kernel_direction = (A[name] for name in
    ("reduce_rows","row_expansion","kernel_direction"))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def row_sum(rows,weights,n):
    return [sum(w*r[i] for r,w in zip(rows,weights,strict=True)) for i in range(n)]


def solve(equations,values,n):
    mat = [list(row)+[b] for row,b in zip(equations,values,strict=True)]
    if not mat:
        return [F(0)]*n,[]
    reduced = reduce_rows(mat)
    if n in reduced:
        return None,[]
    sol = [F(0)]*n
    for i,(row,_) in reduced.items():
        sol[i] = row[-1]
    return sol,list(reduced)


def basis_of_kernel(rows,n):
    reduced = reduce_rows(rows) if rows else {}
    vectors = []
    for j in range(n):
        if j not in reduced:
            b = [F(i==j) for i in range(n)]
            for i,(row,_) in reduced.items():
                b[i] = -row[j]
            vectors.append(b)
    return vectors


def simplex_part(equations,n):
    """Vertices of the intersection of a linear subspace with a simplex."""
    if n==0:
        return ()
    unit = [[F(i==j) for i in range(n)] for j in range(n)]
    vertices = set()
    for size in range(n):
        for zero in combinations(unit,size):
            solution,pivots = solve([*equations,*zero,[F(1)]*n],
                                     [F(0)]*(len(equations)+size)+[F(1)],n)
            if solution is not None and len(pivots)==n and min(solution)>=0:
                vertices.add(tuple(solution))
    return tuple(sorted(vertices))


def cone_data(equalities,observations,n):
    basis = basis_of_kernel(equalities,n)
    q = len(observations)
    image = [[dot(row,v) for row in observations] for v in basis]
    image_equations = basis_of_kernel(image,q)
    vertices = simplex_part(image_equations,q)
    value = [sum(v[j] for v in vertices) for j in range(q)]
    forced = [j for j in range(q) if value[j]==0]
    span = equalities+[observations[j] for j in forced]
    if span:
        pivots = reduce_rows(span)
    else:
        pivots = {}
    return value,forced,pivots,image


def obstruction(equalities,slopes,observations,image,n):
    q = len(observations)
    multipliers = simplex_part(image,q)
    nonnegative = [sum(v[j] for v in multipliers) for j in range(q)]
    assert all(a>0 for a in nonnegative)
    pivots_R = reduce_rows(equalities) if equalities else {}
    functional = row_sum(observations,nonnegative,n)
    weights = row_expansion(functional,pivots_R,len(equalities))
    assert weights is not None and row_sum(equalities,weights,n)==functional
    scale = sum(map(abs,weights))
    combined = equalities+observations
    combined_pivots = reduce_rows(combined) if combined else {}
    slope_rows = [row_expansion(s,combined_pivots,len(combined)) for s in slopes]
    assert all(v is not None for v in slope_rows)
    C = F(0)
    for s,w in zip(slopes,slope_rows,strict=True):
        assert row_sum(combined,w,n)==s
        part,tail = w[:len(equalities)],w[len(equalities):]
        C = max(C,sum(map(abs,part))+sum(abs(x)*scale/y for x,y in zip(tail,nonnegative,strict=True)))
    return {"positive_dual":nonnegative,"dual_in_anchor_span":weights,"slope_expansions":slope_rows,
            "min_radius":1/C if C else None}


def signed_peel(anchors,slopes,observations,n):
    """Find a multiscale lift or certify a strictly positive lower bound on radius."""
    edges = list(range(len(anchors)))
    tracked = list(range(len(observations)))
    vectors,steps = [],[]
    while edges or tracked:
        R = [anchors[e] for e in edges]
        P = [observations[j] for j in tracked]
        values,forced,pivots,image = cone_data(R,P,n)
        release = [e for e in edges if row_expansion(slopes[e],pivots,len(R)+len(forced)) is None]
        signals = [j for j,v in zip(tracked,values,strict=True) if v>0]
        if not release and not signals:
            cert = obstruction(R,[slopes[e] for e in edges],P,image,n)
            return vectors,{"terminal_edges":edges,"terminal_observations":tracked,
                            "prior_steps":steps,**cert}
        v,_ = solve(R+P,[F(0)]*len(R)+values,n)
        assert v is not None
        if release:
            w = kernel_direction(pivots,[slopes[e] for e in release],n)
            for j in count(2):
                t = F(1,2**j)
                x = [a+t*b for a,b in zip(v,w,strict=True)]
                if all(dot(slopes[e],x) for e in release) and all(dot(observations[j],x)>0 for j in signals):
                    v = x
                    break
        assert all(dot(anchors[e],v)==0 for e in edges)
        assert all(dot(observations[j],v)>=0 for j in tracked)
        vectors.append(v)
        steps.append({"edges":release,"observations":signals})
        edges = [e for e in edges if e not in release]
        tracked = [j for j in tracked if j not in signals]
    return vectors,{"stages":steps}


def line_constraints(labels, positions, low, high):
    assert not set(low)&set(high)
    ids = {v:i for i,v in enumerate(labels)}
    n = 2*len(labels)
    def diff(u,v,i):
        row = [F(0)]*n
        row[2*ids[u]+i],row[2*ids[v]+i] = F(1),F(-1)
        return row
    e = sorted(positions)
    slopes = [diff(u,v,0) for u,v in e]
    anchors = [[positions[u,v]*a+b for a,b in zip(diff(u,v,0),diff(u,v,1),strict=True)]
               for u,v in e]
    obs = [diff(v,u,1) for u in low for v in high]
    return anchors,slopes,obs,n


def coefficients(vectors,t):
    return row_sum(vectors,[t**i for i in range(1,len(vectors)+1)],len(vectors[0]))


def evaluation(labels,positions,low,high,radius):
    R,S,P,n = line_constraints(labels,positions,low,high)
    vec,cert = signed_peel(R,S,P,n)
    if "stages" not in cert:
        return cert
    for k in count(2):
        coeff = coefficients(vec,F(1,2**k))
        denom = [dot(row,coeff) for row in S]
        if all(denom):
            residuals = [abs(dot(row,coeff)/s) for row,s in zip(R,denom,strict=True)]
            if max(residuals+[F(0)])<radius and all(dot(row,coeff)>0 for row in P):
                break
    return {"coefficients":coeff,"radius":max(residuals+[F(0)]),**cert}


def four_support_controls():
    labels = ("A","B","C","D")
    profile = {
        "A":(("B","Z"),("C",)), "B":(("A","Z"),("C","D")),
        "C":(("D","Z"),("A","B")), "D":(("C","Z"),("B",)),
        "Z":(("A","C"),("B","D")),
    }
    positions = {("A","B"):F(-2),("C","D"):F(-1),
                 ("A","C"):F(2),("B","C"):F(2),("B","D"):F(2)}
    low,high = ("A","C"),("B","D")
    anchor,slopes,observations,n = line_constraints(labels,positions,low,high)
    _,unsigned = signed_peel(anchor,slopes,[],n)
    assert "stages" in unsigned
    blocked = evaluation(labels,positions,low,high,F(1,100))
    assert blocked["min_radius"]>0
    # The ordinary arrangement has the same rank-four hypergraph.
    exact = {"Z":(F(1),F(0),F(0))}
    for below in permutations((-2,-1)):
        for above in permutations((1,2)):
            heights = dict(zip(low+high,below+above,strict=True))
            for order in permutations(range(-2,3),4):
                drawing = exact|{u:(F(m),F(-1),F(heights[u]))
                                 for u,m in zip(labels,order,strict=True)}
                if G["orders_valid"](profile,drawing) and G["generic"](drawing):
                    return {"signed_rejection":blocked,"unsigned":unsigned,"profile":profile,
                            "ordinary_layout":drawing,**G["literal"](profile,drawing)}
    raise AssertionError("the four-support negative template requires an ordinary drawing")


def replay():
    coords = {("A","B"):F(-2),("C","D"):F(-1),("A","C"):F(2)}
    local = evaluation(tuple("ABCD"),coords,("A","C"),("B","D"),F(1,2**18))
    assert "stages" in local and local["radius"]<F(1,2**18)
    _,unconstrained_failure = signed_peel([],[],[[F(1)],[F(-1)]],1)
    assert "stages" not in unconstrained_failure and unconstrained_failure["min_radius"] is None
    R = [[F(0),F(1),F(0)],[F(0),F(0),F(1)]]
    S = [[F(1),F(0),F(0)],[F(0),F(1),F(0)]]
    vectors,stages = signed_peel(R,S,[[F(0),F(0),F(1)]],3)
    assert stages=={"stages":[{"edges":[0],"observations":[]},{"edges":[1],"observations":[]},
                              {"edges":[],"observations":[0]}]}
    t = F(1,65536)
    sample = coefficients(vectors,t)
    ratios = [abs(dot(a,sample)/dot(b,sample)) for a,b in zip(R,S,strict=True)]
    assert max(ratios)<F(1,2**10) and sample[2]>0
    return {"accepting":local,"signature_only_rejection":unconstrained_failure,
            "three_stages":{"sample":sample,"ratios":ratios,**stages},
            "local_failure_but_realization":four_support_controls()}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True,default=str))

"""Exact necessary test from rotating projections of marked contacts."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import runpy

HERE = Path(__file__).resolve().parent
PARITY = runpy.run_path(str(HERE/"parity-replay.py"))
BASE = PARITY["ORDERS"]


def topological_ranks(outgoing):
    remaining = (1 << len(outgoing))-1
    ranks = [0]*len(outgoing)
    rank = 0
    while remaining:
        unseen = remaining
        heads = 0
        while unseen:
            bit = unseen & -unseen
            unseen ^= bit
            heads |= outgoing[bit.bit_length()-1]
        ready = remaining & ~heads
        if not ready:
            return None
        remaining ^= ready
        while ready:
            bit = ready & -ready
            ready ^= bit
            ranks[bit.bit_length()-1] = rank
        rank += 1
    return ranks


def comparison_model(profile):
    blocks = {v:{w:i for i,row in enumerate(rows) for w in row} for v,rows in enumerate(profile)}
    for v,rows in enumerate(profile):
        ns = tuple(w for row in rows for w in row)
        if (len(rows)>2 or any(not 1<=len(row)<=(4 if len(rows)==1 else 2) for row in rows)
                or len(set(ns))!=len(ns) or any(w==v or w not in blocks or v not in blocks[w] for w in ns)):
            raise ValueError(f"invalid carrier at row {v}")
    marks = [(v,w) for v,ns in blocks.items() for w in sorted(ns) if v<w]
    name = {pair:j for j,pair in enumerate(marks)}
    indexed = tuple(tuple(tuple(name[min(v,w),max(v,w)] for w in row) for row in rows)
                    for v,rows in enumerate(profile))
    return marks,indexed


def verify_projection_path(profile, witness):
    marks,indexed = comparison_model(profile)
    state = list(witness["initial"])
    assert len(state)==len(profile) and all(bit in (0,1) for bit in state)
    seen = []
    for v,ranks in witness["events"]:
        assert 0<=v<len(profile) and len(ranks)==len(marks)
        assert len({ranks[e] for row in indexed[v] for e in row})<=1
        for w,rows in enumerate(indexed):
            if w!=v and len(rows)==2:
                assert all(ranks[a]<ranks[b] for a,b in product(rows[state[w]],rows[1-state[w]]))
        state[v] ^= 1
        seen.append(v)
    assert sorted(seen)==list(range(len(profile)))
    assert list(witness["initial"])==[1-bit for bit in state]


def projection_path(profile):
    marks,indexed = comparison_model(profile)
    n = len(profile)
    if not n:
        return {"initial":[],"events":[]},0
    complete = (1<<n)-1
    names = tuple(range(len(marks)))
    arcs = [tuple(product(*rows)) if len(rows)==2 else () for rows in indexed]
    contractions = []
    for rows in indexed:
        tied = {v for row in rows for v in row}
        contractions.append(tuple(min(tied) if j in tied else j for j in names))

    @lru_cache(maxsize=None)
    def ranks_at(state,v):
        representative = contractions[v]
        graph = [0]*len(marks)
        for w,pairs in enumerate(arcs):
            if v == w:
                continue
            for a,b in pairs:
                if state>>w & 1:
                    a,b = b,a
                graph[representative[a]] |= 1<<representative[b]
        ranks = topological_ranks(graph)
        if ranks is None:
            return None
        return tuple(ranks[i] for i in representative)

    def can_flip(state,v):
        untouched = complete ^ (1<<v)
        return ranks_at(min(state & untouched,~state & untouched),v) is not None

    @lru_cache(maxsize=None)
    def extend(state,remaining):
        if not remaining:
            return ()
        choices = remaining
        while choices:
            bit = choices & -choices
            choices ^= bit
            v = bit.bit_length()-1
            if can_flip(state,v):
                tail = extend(state^bit,remaining^bit)
                if tail is not None:
                    return (v,*tail)
        return None

    starts = 0
    for state in range(0,1<<n,2):
        if not can_flip(state,0):
            continue
        starts += 1
        tail = extend(state^1,complete^1)
        if tail is None:
            continue
        witness = {"initial":[(state>>v)&1 for v in range(n)],"events":[]}
        for v in (0,*tail):
            witness["events"].append((v,ranks_at(state,v)))
            state ^= 1<<v
        verify_projection_path(profile,witness)
        return witness,starts
    return None,starts


def first_order_exists(profile):
    marks,indexed = comparison_model(profile)
    for phases in product((0,1),repeat=len(profile)):
        graph = [0]*len(marks)
        for phase,rows in zip(phases,indexed,strict=True):
            if len(rows)==2:
                for a,b in product(rows[phase],rows[1-phase]):
                    graph[a] |= 1<<b
        if topological_ranks(graph) is not None:
            return True
    return False


def square(word):
    n = len(word)
    blocks = []
    for v,s in enumerate(word):
        a,b,c,d = ((v+k)%n for k in (-2,-1,1,2))
        blocks.append({"N":((a,d),(b,c)), "S":((a,b),(c,d)), "X":((a,c),(b,d))}[s])
    return tuple(blocks)


def propagated_graph(profile, slope_order, phase):
    marks,indexed = comparison_model(profile)
    vertices = list(combinations(range(len(profile)),2))
    labels = {v:i for i,v in enumerate(vertices)}
    requested = {}
    for v,rows in enumerate(indexed):
        if len(rows)!=2:
            continue
        for i,j in product(rows[phase[v]],rows[1-phase[v]]):
            key = frozenset((*marks[i],*marks[j]))
            requested.setdefault(key,[]).append((marks[i],marks[j]))
    arcs = [0]*len(vertices)

    def edge(a,b):
        return tuple(sorted((a,b)))

    for i,j,k in combinations(slope_order,3):
        wanted = requested.get(frozenset((i,j,k)),[])
        if not wanted:
            continue
        chain = (edge(i,j),edge(i,k),edge(j,k))
        for move in (chain,chain[::-1]):
            if all(move.index(a)<move.index(b) for a,b in wanted):
                for a,b in zip(move,move[1:]):
                    arcs[labels[a]] |= 1<<labels[b]
                break
        else:
            return None
    return vertices,arcs


def verify_wiring(slope_order, crossings):
    active = list(slope_order)
    seen = set()
    for a,b in crossings:
        pair = tuple(sorted((a,b)))
        assert a!=b and pair not in seen
        left,right = sorted((active.index(a),active.index(b)))
        assert right==left+1
        active[left],active[right] = active[right],active[left]
        seen.add(pair)
    assert len(seen)==len(active)*(len(active)-1)//2 and active==list(reversed(slope_order))


def wiring_with_start(profile, slope_order, phase=None):
    """Exact pseudoline test for one order of slopes, optionally one phase."""
    comparison_model(profile)
    if sorted(slope_order)!=list(range(len(profile))):
        raise ValueError("the slope order must be a permutation of the supports")
    if phase is not None and (len(phase)!=len(profile) or any(c not in (0,1) for c in phase)):
        raise ValueError("the phase must give one bit per support")
    goal = tuple(reversed(slope_order))
    rank = {v:i for i,v in enumerate(slope_order)}
    slots = [{w:i for i,row in enumerate(rows) for w in row} for rows in profile]

    @lru_cache(maxsize=None)
    def visit(permutation):
        if permutation==goal:
            return ()
        now = {v:i for i,v in enumerate(permutation)}

        def permitted(v,w):
            if len(profile[v])!=2 or w not in slots[v]:
                return True
            slot = slots[v][w]
            other = profile[v][1-slot]
            seen = sum((rank[v]<rank[x])!=(now[v]<now[x]) for x in other)
            if phase is None:
                return seen in (0,len(other))
            return slot==phase[v] or seen==len(other)

        for i,(v,w) in enumerate(zip(permutation,permutation[1:])):
            if rank[v]>rank[w] or not permitted(v,w) or not permitted(w,v):
                continue
            changed = permutation[:i]+(w,v)+permutation[i+2:]
            tail = visit(changed)
            if tail is not None:
                return ((v,w),*tail)
        return None

    result = visit(tuple(slope_order))
    if result is not None:
        verify_wiring(slope_order,result)
        positions = {tuple(sorted(pair)):i for i,pair in enumerate(result)}
        for v,rows in enumerate(profile):
            if len(rows)!=2:
                continue
            lower = [positions[tuple(sorted((v,w)))] for w in rows[0]]
            upper = [positions[tuple(sorted((v,w)))] for w in rows[1]]
            if phase is None:
                assert max(lower)<min(upper) or max(upper)<min(lower)
            elif phase[v]:
                assert max(upper)<min(lower)
            else:
                assert max(lower)<min(upper)
    return result


def refine_counterexample():
    profile = (((2,3),(4,5)),((2,4),(3,5)),((0,1),(4,5)),
               ((0,5),(1,4)),((0,2),(1,3)),((0,2),(1,3)))
    witness,_ = projection_path(profile)
    order = tuple(v for v,_ in witness["events"])
    assert order==(0,2,1,3,4,5) and all(x==0 for x in witness["initial"])
    vertices,arcs = propagated_graph(profile,order,witness["initial"])
    assert topological_ranks(arcs) is None
    assert wiring_with_start(profile,order,witness["initial"]) is None
    cycle = ((3,5),(1,5),(4,5),(3,5))
    for first,last in zip(cycle,cycle[1:]):
        reached = 1<<vertices.index(first)
        while True:
            current = reached
            for i,neighbors in enumerate(arcs):
                if (reached>>i)&1:
                    reached |= neighbors
            if current==reached:
                break
        assert (reached>>vertices.index(last))&1

    data = json.loads((HERE/"octahedral-witnesses.json").read_text())
    for row in data:
        directions,offsets = row["slopes"],row["intercepts"]
        original = BASE["line_orders"](directions,offsets)
        this = PARITY["relative_blocks"](original,tuple(i^1 for i in range(6)))
        for move in PARITY["matching_automorphisms"]():
            if PARITY["relabel_blocks"](this,move)==profile:
                slopes = BASE["relabel"](directions,move)
                intercepts = BASE["relabel"](offsets,move)
                break
        else:
            continue
        break
    else:
        raise AssertionError("expected rational comparison layout")
    actual = BASE["line_orders"](slopes,intercepts)
    assert actual is not None
    starting = [int(next(w for w in actual[v] if w!=v^1) not in rows[0])
                for v,rows in enumerate(profile)]
    measured = tuple(sorted(range(6),key=lambda v:slopes[v]))
    crossing_order = sorted(combinations(range(6),2),key=lambda ab:
                            Fraction(intercepts[ab[1]]-intercepts[ab[0]],slopes[ab[0]]-slopes[ab[1]]))
    verify_wiring(measured,crossing_order)
    assert wiring_with_start(profile,measured,starting) is not None
    positive = propagated_graph(profile,measured,starting)
    assert positive is not None and topological_ranks(positive[1]) is not None
    return {"profile":profile,"invalid_direction_witness":witness,"strict_cycle":cycle,
            "actual_slopes":slopes,"actual_intercepts":intercepts,
            "actual_phase":starting,"actual_flip_order":measured,"actual_crossing_order":crossing_order}


def catalogue(size, admissible):
    adjacent = [[j for j in range(size) if i!=j and (size==5 or j!=i^1)] for i in range(size)]
    counts = Counter()
    stronger = None
    for profile in PARITY["profiles"](adjacent):
        result,_ = projection_path(profile)
        actual = profile in admissible
        assert bool(result)==actual
        if actual:
            counts["rational_yes"]+=1
            continue
        assert first_order_exists(profile)
        _,contradiction = PARITY["parity"](PARITY["equations"](profile)[0])
        if contradiction:
            counts["also_excluded_by_parity"]+=1
        else:
            counts["passes_parity"]+=1
            stronger = profile
    return {"counts":dict(counts),"stronger_negative_control":stronger}


def matching_counterexample():
    profile = tuple((((v+1)%5,(v+2)%5),((v+3)%5,(v+4)%5)) for v in range(5))
    slopes = 0,3,1,4,2
    intercepts = 0,-8,-8,0,-5
    ordered = BASE["line_orders"](slopes,intercepts)
    assert all(BASE["ordered_split"](row,blocks) for row,blocks in zip(ordered,profile,strict=True))
    macros = runpy.run_path(str(HERE.parent/"fixed-free-layouts"/"replay.py"))
    lines = {v:(Fraction(a),Fraction(-1),Fraction(b))
             for v,(a,b) in enumerate(zip(slopes,intercepts,strict=True))}
    assert macros["generic"](lines)
    mismatch_counts = Counter()
    for t in product((0,1),repeat=5):
        assert max(t.count(0),t.count(1))>=3
        mismatch_counts[sum(t[u]==t[v] for u in range(5) for v in range(u))]+=1
    result,_ = projection_path(profile)
    assert result
    return {"profile":profile,"slopes":slopes,"intercepts":intercepts,
            "mismatch_counts":dict(mismatch_counts),"flip_witness":result,
            **macros["literal"](dict(enumerate(profile)),lines)}


def replay():
    fixed = BASE["labelled_catalogue"](BASE["rational_catalogue"](5))
    five = {tuple(BASE["split"](row[:2],row[2:]) for row in order) for order in fixed}
    fives = catalogue(5,five)
    sixes = catalogue(6,PARITY["six_rational_profiles"]())
    assert fives["counts"]=={"rational_yes":147,"also_excluded_by_parity":96}
    assert sixes["counts"]=={"rational_yes":595,"also_excluded_by_parity":116,"passes_parity":18}
    squares = {}
    for n in (7,8,9,10,11,12,13):
        for letter in ("N","S","X"):
            word = letter+"N"*(n-1)
            profile = square(word)
            outcome,starts = projection_path(profile)
            assert (outcome is not None) == (letter=="S" or (n-(letter=="X"))%2==0)
            squares[word] = {"has_projection_path":outcome is not None, "start_states_examined":starts,
                             "single_projection_exists":first_order_exists(profile)}
    return {"complete_five":fives,"octahedral":sixes,"cycle_squares":squares,
            "one_separator_counterexample":matching_counterexample(),
            "invalid_direction_witness":refine_counterexample()}


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--profile",type=Path)
    cli.add_argument("--slope-order",type=int,nargs="+")
    args = cli.parse_args()
    if args.profile:
        profile = json.loads(args.profile.read_text())
        outcome,starts = projection_path(profile)
        answer = {"projection_path":outcome,"start_states_examined":starts}
        if args.slope_order is not None:
            answer["pseudoline_wiring"] = wiring_with_start(profile,args.slope_order)
    else:
        answer = replay()
    print(json.dumps(answer,sort_keys=True,indent=2))

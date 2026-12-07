"""Exact recursive realizations of single-block-cycle prescriptions on cycle squares."""

from collections import Counter
from fractions import Fraction as F
from itertools import count, product
from functools import lru_cache
from pathlib import Path
import gzip
import json
import runpy

HERE = Path(__file__).resolve().parent
CORE = runpy.run_path(str(HERE/"replay.py"))
CATALOGUE = runpy.run_path(str(HERE/"quartic-catalogue.py"))
LAYOUT = CORE["LAYOUT"]
MEET = LAYOUT["meeting"]
STEPS = {
    "S": ((-2,-1),(1,2)),
    "N": ((-1,1),(-2,2)),
    "X": ((-2,1),(-1,2)),
}


def square_profile(order, choices):
    n = len(order)
    return {v: tuple(tuple(order[(i+j)%n] for j in block) for block in STEPS[choices[v]])
            for i,v in enumerate(order)}


def normalize(blocks):
    return tuple(sorted(tuple(sorted(block)) for block in blocks))


def block_count(profile):
    owner = {(v,w):(v,b) for v,row in profile.items() for b,part in enumerate(row) for w in part}
    graph = {occurrence:set() for occurrence in owner.values()}
    for (v,w),i in owner.items():
        graph[i].add(owner[w,v])
    unseen = set(graph)
    cycles = 0
    while unseen:
        pending = [unseen.pop()]
        while pending:
            update = graph[pending.pop()] & unseen
            unseen -= update
            pending.extend(update)
        cycles += 1
    return cycles


def predicted_cycles(word):
    side = [i for i,c in enumerate(word) if c=="S"]
    n = len(word)
    if not side:
        return 2 + (n%2 == 0)
    return 1 + sum((b-a-1)%2 for a,b in zip(side,side[1:]+[side[0]+n],strict=True))


@lru_cache(maxsize=2)
def archived_base(n, type_word):
    canonical = tuple(range(n))
    profile = square_profile(canonical,dict(enumerate(type_word)))
    with gzip.open(HERE/"quartic-witnesses.json.gz","rt") as file:
        [[key,records]] = json.load(file)[str(n)]
    archived = CATALOGUE["carrier"](key,n)
    options = list(map(CATALOGUE["splits"],archived))
    neighbors = [{w for part in profile[v] for w in part} for v in canonical]
    for mapping in CATALOGUE["isomorphisms"](archived,neighbors):
        for index,*raw in records:
            witness = CATALOGUE["split_profile"](options,index)
            if any(normalize(tuple(tuple(mapping[w] for w in part) for part in row))
                   != normalize(profile[mapping[v]]) for v,row in enumerate(witness)):
                continue
            placed = {mapping[v]:(F(m),F(-1),F(b)) for v,(m,b) in
                      enumerate(zip(raw[:n],raw[n:],strict=True))}
            assert LAYOUT["generic"](placed) and LAYOUT["orders_valid"](profile,placed)
            return tuple(placed[i] for i in canonical)
    raise ValueError("archive does not cover the base carrier")


def choose_gauge(layout, owner, far, common, profile):
    center = MEET(layout,owner,far)
    pivot = MEET(layout,owner,common)
    line = layout[owner]
    axis = LAYOUT["SIDE"].axis(line)
    direction = line[1],-line[0]
    old = {v:MEET(layout,owner,v) for v in layout if v!=owner}
    for k in count(2):
        proposal = LAYOUT["plus"](center,LAYOUT["scaled"](F(1,2**k),direction))
        if (proposal not in old.values()
                and (proposal[axis]-pivot[axis])*(center[axis]-pivot[axis]) > 0
                and LAYOUT["separate"](old|{far:proposal},profile[owner],axis)):
            return proposal


def insert_near_far_pair(layout, old_profile, target, A, B, Cprime, Bprime, C, D):
    p = choose_gauge(layout,B,D,C,old_profile)
    q = choose_gauge(layout,C,A,B,old_profile)
    def tilt(line, gauge, epsilon):
        a,b,_ = line
        offset = -b*gauge[0]+a*gauge[1]
        return LAYOUT["plus"](line,LAYOUT["scaled"](epsilon,(b,-a,offset)))
    for power in count(4):
        epsilon = F(1,2**power)
        trial = {Bprime:tilt(layout[B],p,epsilon), Cprime:tilt(layout[C],q,epsilon)}
        if LAYOUT["orders_valid"](target,layout|trial):
            break
    placed = dict(layout)
    for v,limit in trial.items():
        placed[v] = LAYOUT["regular_near"](
            limit,placed,lambda test: LAYOUT["orders_valid"](target,trial|placed|{v:test}))
    assert LAYOUT["generic"](placed) and LAYOUT["orders_valid"](target,placed)
    return placed


def realize(order, profile, stages):
    assert block_count(profile)==1
    choices = {}
    for symbol in STEPS:
        by = square_profile(order,dict.fromkeys(order,symbol))
        for v in order:
            if normalize(profile[v])==normalize(by[v]):
                choices[v]=symbol
    assert len(choices)==len(order)
    n = len(order)
    crossed = [i for i,v in enumerate(order) if choices[v]=="X"]
    if n<=6:
        lines = archived_base(n,tuple(choices[v] for v in order))
        return dict(zip(order,lines,strict=True))
    if crossed:
        v = order[crossed[0]]
        shorter = tuple(u for u in order if u!=v)
        pairs = {a:b for a,b in profile[v]} | {b:a for a,b in profile[v]}
        reduced = {u:tuple(tuple(pairs[u] if w==v else w for w in B) for B in profile[u])
                   for u in shorter}
        placed = realize(shorter,reduced,stages)
        P,Q = (MEET(placed,*block) for block in profile[v])
        line = LAYOUT["regular_near"](
            LAYOUT["through"](P,Q),placed,
            lambda test:LAYOUT["orders_valid"](profile,placed|{v:test}))
        stages["crossed_supports_smoothed"] += 1
        return placed | {v:line}
    if all(x=="S" for x in choices.values()):
        _, standard = CORE["tangent_layout"](n)
        return {v:standard[i] for i,v in enumerate(order)}
    word = tuple(choices[v] for v in order)
    assert predicted_cycles(word)==1
    first = next(i for i in range(n) if word[i]==word[(i+1)%n]=="N")
    A,B,Cprime,Bprime,C,D = (order[(first+j)%n] for j in range(-2,4))
    shorter = tuple(v for v in order if v not in (Bprime,Cprime))
    reduced = square_profile(shorter,choices)
    placed = realize(shorter,reduced,stages)
    stages["near_far_pairs_reinserted"] += 1
    stages[f"pair_endpoints_{choices[B]}{choices[C]}"] += 1
    return insert_near_far_pair(placed,reduced,profile,A,B,Cprime,Bprime,C,D)


def parity_replay():
    exact = 0
    for n in range(5,12):
        order = tuple(range(n))
        for types in product("SN",repeat=n):
            profile = square_profile(order,dict(enumerate(types)))
            assert block_count(profile)==predicted_cycles(types)
            exact += 1
    return exact


def main():
    results = {}
    fixtures = (
        "XNSSNNSXNXXXNSS",
        "NNSSSSSSSSNNSSSNNNNNNS",
        "NXXXXSXNXNXSSSXXNXNSNNXSSXNXXSNX",
    )
    for word in fixtures:
        order = tuple(range(len(word)))
        profile = square_profile(order,dict(enumerate(word)))
        counts = Counter()
        lines = realize(order,profile,counts)
        assert LAYOUT["generic"](lines) and LAYOUT["orders_valid"](profile,lines)
        results[word] = dict(counts) | LAYOUT["literal"](profile,lines)
    word = fixtures[0]
    original = tuple(range(len(word)))
    old_choices = dict(enumerate(word))
    old_profile = square_profile(original,old_choices)
    old = realize(original,old_profile,Counter())
    i = next(i for i in range(len(word)-1) if word[i]==word[i+1]=="X")
    A,B,C,D = (original[(i+j)%len(word)] for j in (-1,0,1,2))
    Cprime,Bprime = len(word),len(word)+1
    expanded = original[:i+1]+(Cprime,Bprime)+original[i+1:]
    expanded_profile = square_profile(expanded,old_choices|{Cprime:"N",Bprime:"N"})
    lifted = insert_near_far_pair(old,old_profile,expanded_profile,A,B,Cprime,Bprime,C,D)
    assert all(lifted[v]==line for v,line in old.items())
    control = LAYOUT["literal"](expanded_profile,lifted)
    print(json.dumps({"gap_checks":parity_replay(),"literal_controls":results,
                      "crossed_endpoint_insertion":control},indent=2,sort_keys=True))


if __name__=="__main__":
    main()

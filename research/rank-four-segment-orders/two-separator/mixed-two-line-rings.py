"""Realize cyclic layers with at most three layers containing same-neighbor blocks."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import count, permutations, product
import argparse
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SQUARE = runpy.run_path(str(ROOT/"single-block-cycle"/"cycle-square-classification.py"))
G = SQUARE["L"]
compact = SQUARE["compact"]
meet, through = G["meeting"],G["through"]

PARTS = tuple(frozenset((frozenset((0,a)),frozenset({1,2,3}-{a}))) for a in range(1,4))


def part(blocks):
    return frozenset(frozenset(row) for row in blocks)


def ring_profile(layers, types):
    return {v: (prev,succ) if types[v]==2 else
                tuple((prev[i],succ[i^types[v]]) for i in (0,1))
            for k,layer in enumerate(layers)
            for prev,succ in ((layers[k-1],layers[(k+1)%len(layers)]),) for v in layer}


def type_lookup(layers, profile):
    by = {t:ring_profile(layers,dict.fromkeys(profile,t)) for t in (0,1,2)}
    return {v: next(t for t in (0,1,2) if part(profile[v])==part(by[t][v])) for v in profile}


def bipartition_profile(code, left, right):
    return {v: tuple(tuple(other[j] for j in sorted(row)) for row in sorted(PARTS[t],key=min))
            for labels,other,signs in ((left,right,code[:4]),(right,left,code[4:]))
            for v,t in zip(labels,signs,strict=True)}


def bipartition_word(profile, left, right):
    return tuple(PARTS.index(part(tuple(tuple(other.index(j) for j in row) for row in profile[v])))
                 for labels,other in ((left,right),(right,left)) for v in labels)


def bipartite_permutations():
    perms = tuple(permutations(range(4)))
    remap = {perm: [PARTS.index(part(tuple(tuple(perm[j] for j in row) for row in old)))
                    for old in PARTS] for perm in perms}
    for p,q in product(perms,repeat=2):
        for swap in (False,True):
            label = tuple(p[i]+(4 if swap else 0) for i in range(4)) + tuple(
                          q[i]+(0 if swap else 4) for i in range(4))
            yield label,remap[q],remap[p]


def apply_bipartite_permutation(code, label, first, second):
    result = [None]*8
    for i,j in enumerate(label):
        result[j] = (first if i<4 else second)[code[i]]
    return tuple(result)


@lru_cache(maxsize=1)
def complete_bipartite_bank():
    witnesses = json.loads((HERE/"complete-bipartite-witnesses.json").read_text())
    label_moves = tuple(bipartite_permutations())
    bank, orbit_sizes, literal_checks = {},[],0
    left,right = tuple(range(4)),tuple(range(4,8))
    for key,(code,slopes,intercepts) in witnesses.items():
        lines = {i:(Q(m),Q(-1),Q(b)) for i,(m,b) in enumerate(zip(slopes,intercepts,strict=True))}
        marked = bipartition_profile(code,left,right)
        assert G["generic"](lines) and G["orders_valid"](marked,lines)
        literal_checks += G["literal"](marked,lines)["literal_pairs"]
        orbit = {}
        for labels,first,second in label_moves:
            moved = apply_bipartite_permutation(code,labels,first,second)
            orbit.setdefault(moved,{labels[i]:line for i,line in lines.items()})
        assert not orbit.keys()&bank.keys()
        assert min(orbit)==tuple(map(int,key))
        bank.update(orbit)
        orbit_sizes.append(len(orbit))
    assert bank.keys()==set(product(range(3),repeat=8))
    return bank,orbit_sizes,literal_checks


def four_layer_layout(layers, marked):
    left,right = layers[0]+layers[2], layers[1]+layers[3]
    code = bipartition_word(marked,left,right)
    names = left+right
    return {names[i]:line for i,line in complete_bipartite_bank()[0][code].items()}


def relabel_layers(layers, flags):
    return tuple((a,b) if not f else (b,a) for (a,b),f in zip(layers,flags,strict=True))


def phase_relabels(source,target):
    size = len(source)
    assert len(target)==size
    phase = {}
    for start in range(size):
        if start in phase:
            continue
        phase[start] = 0
        j = start
        while True:
            mid,next = (j+1)%size,(j+2)%size
            needed = phase[j]^source[mid]^target[mid]
            if next in phase:
                assert phase[next]==needed
                break
            phase[next] = needed
            j = next
    return tuple(phase[i] for i in range(size))


def moved_word(word, turns, swaps):
    n = len(turns)
    moved = []
    indices = []
    for i in turns:
        phase = swaps[(i-1)%n]^swaps[(i+1)%n]
        for j in (0,1):
            source = 2*i+(j^swaps[i])
            indices.append(source)
            kind = word[source]
            moved.append(kind if kind==2 else kind^phase)
    return tuple(moved),tuple(indices)


@lru_cache(maxsize=2)
def layer_moves(size):
    index = tuple(range(size))
    turns = tuple(v[i:]+v[:i] for v in (index,index[::-1]) for i in index)
    return tuple(product(turns,tuple(product((0,1),repeat=size))))


@lru_cache(maxsize=2)
def small_ring_bank(size):
    filename = {5:"five-layer-witnesses.json",6:"six-layer-witnesses.json"}[size]
    return json.loads((HERE/filename).read_text())


def small_ring_layout(layers, marked):
    size=len(layers)
    moves=layer_moves(size)
    types = type_lookup(layers,marked)
    names = sum(layers,())
    word = tuple(types[v] for v in names)
    key = min(moved_word(word,turns,swaps)[0] for turns,swaps in moves)
    source,slopes,intercepts = small_ring_bank(size)["".join(map(str,key))]
    indices = next(order for turns,swaps in moves
                   for moved,order in (moved_word(source,turns,swaps),) if moved==word)
    return {v:(Q(slopes[i]),Q(-1),Q(intercepts[i])) for v,i in zip(names,indices,strict=True)}


def encode(word):
    val = 0
    for t in word:
        val = 3*val+t
    return val


def small_ring_replay(size):
    layers = tuple((i,i+1) for i in range(0,2*size,2))
    covered = set()
    count = 0
    for key,(word,slopes,intercepts) in small_ring_bank(size).items():
        orbit = {encode(moved_word(word,turns,swaps)[0]) for turns,swaps in layer_moves(size)}
        assert min(orbit)==encode(map(int,key)) and not (covered&orbit)
        covered.update(orbit)
        lines = {i:(Q(a),Q(-1),Q(c)) for i,(a,c) in enumerate(zip(slopes,intercepts,strict=True))}
        target = ring_profile(layers,dict(enumerate(word)))
        assert G["generic"](lines) and G["orders_valid"](target,lines)
        count += G["literal"](target,lines)["literal_pairs"]
    assert len(covered)==3**(2*size)
    return {"orbit_count":len(small_ring_bank(size)),"labelled_splits":len(covered),
            "literal_pairs":count}


def smooth_layer(layers, at, marked):
    removed = layers[at]
    virtual = {(v,w):row[1-k] for w in removed for row in marked[w] for k,v in enumerate(row)}
    new_layers = layers[:at]+layers[at+1:]
    new_profile = {v: tuple(tuple(virtual.get((v,w),w) for w in row) for row in blocks)
                   for v,blocks in marked.items() if v not in removed}
    return new_layers,new_profile


def restore_smoothed(layers, at, old, marked):
    missing = layers[at]
    seed = old|{v:through(*(meet(old,*row) for row in marked[v])) for v in missing}
    assert G["orders_valid"](marked,seed)
    placed = dict(old)
    for v in missing:
        placed[v] = G["regular_near"](seed[v],placed,lambda u:
                                      G["orders_valid"](marked,seed|placed|{v:u}))
    return compact(placed,marked)


def straight_insertion(layers, old, marked, at):
    size = len(layers)
    u,p,q,v = (layers[(at+i)%size] for i in (-1,0,1,2))
    seed = old|{b:old[a] for a,b in zip(v+u,p+q,strict=True)}
    assert G["orders_valid"](marked,seed)
    placed = dict(old)
    for fresh in p+q:
        placed[fresh]=G["regular_near"](seed[fresh],placed,lambda d:
                                        G["orders_valid"](marked,seed|placed|{fresh:d}))
    return compact(placed,marked)


def straight_reduction(layers, types, stages):
    size = len(layers)
    old_tags = [next((types[v] for v in layer if types[v]!=2),0) for layer in layers]
    exceptional = {i for i,row in enumerate(layers) if any(types[v]==2 for v in row)}
    canonical = [0]*size
    classes = (tuple(range(size)),) if size%2 else (tuple(range(0,size,2)),tuple(range(1,size,2)))
    for same_parity in classes:
        twist = next((j for j in same_parity if j in exceptional),same_parity[0])
        canonical[twist]=sum(old_tags[j] for j in same_parity)%2
    phase = phase_relabels(old_tags,canonical)
    # Changing the rail labels moves each old split with its actual support.
    new_layers = relabel_layers(layers,phase)
    marks = {v:2 if types[v]==2 else canonical[i] for i,layer in enumerate(new_layers) for v in layer}
    base = 5 if size%2 else 6
    removed = []
    kept = new_layers
    while len(kept)>base:
        n=len(kept)
        at = next(i for i in range(n) if all(marks[v]==0 for v in kept[i]+kept[(i+1)%n]))
        skip = {at,(at+1)%n}
        removed.append((kept,at))
        kept = tuple(row for j,row in enumerate(kept) if j not in skip)
    target = ring_profile(kept,marks)
    layout = small_ring_layout(kept,target)
    stages[f"{len(kept)}_layer_base"] += 1
    for parent,at in reversed(removed):
        layout = straight_insertion(parent,layout,ring_profile(parent,marks),at)
        stages["straight_bundle_pair_insertions"] += 1
    return layout


def construct(layers, marked, stages):
    if len(layers)==4:
        stages["complete_bipartite_base"] += 1
        return four_layer_layout(layers,marked)
    if len(layers) in (5,6):
        stages[f"{len(layers)}_layer_base"] += 1
        return small_ring_layout(layers,marked)
    types = type_lookup(layers,marked)
    split = next((i for i,(a,b) in enumerate(layers) if {types[a],types[b]}=={0,1}),None)
    if split is None:
        return straight_reduction(layers,types,stages)
    reduced,new_profile = smooth_layer(layers,split,marked)
    old = construct(reduced,new_profile,stages)
    stages["opposite_mixed_bundle_smoothing"] += 1
    return restore_smoothed(layers,split,old,marked)


def solve(word):
    if len(word)<8 or len(word)%2 or set(word)-{"0","1","T"}:
        raise ValueError("give two split choices (0, 1 or T) per layer, at least four layers")
    layers = tuple((i,i+1) for i in range(0,len(word),2))
    if len(layers)>6 and sum("T" in word[i:i+2] for i,_ in layers)>3:
        raise ValueError("beyond six layers, this construction supports up to three layers containing T")
    marked = ring_profile(layers,dict(enumerate(map(int,word.replace("T","2")))))
    stages = Counter()
    layout = construct(layers,marked,stages)
    assert G["generic"](layout) and G["orders_valid"](marked,layout)
    return {"word":word,"profile":marked,"layout":layout,"stages":dict(stages),
            **G["literal"](marked,layout)}


def twin_control(required):
    names = tuple(f"r{i}" for i in range(4))
    guards = tuple(f"g{i}" for i in range(4))
    old = {"a":(Q(0),Q(1),Q(0))}
    target = {v: (("a",),("b",g)) for v,g in zip(names,guards,strict=True)}
    target |= {g: ((v,),) for v,g in zip(names,guards,strict=True)}
    target |= {"a":(names[:2],names[2:]),"b":(names[:2],names[2:])}
    for i,v in enumerate(names):
        direction=(Q(i*i+1),Q(1))
        mark=(Q(i),Q(0))
        old[v]=through(mark,G["plus"](mark,direction))
    for i,g in enumerate(guards):
        mark=G["plus"]((Q(i),Q(0)),G["scaled"](Q(required[i],10),(Q(i*i+1),Q(1))))
        for j in count(2):
            line=through(mark,(Q(j),Q(j*j+7)))
            if G["generic"](old|{g:line}):
                old[g]=line
                break
    assert G["generic"](old)
    for i,v in enumerate(names):
        assert required[i]*meet(old,v,guards[i])[1]>0
    switches = sum(s!=t for s,t in zip(required,required[1:]))
    if switches>1:
        return {"required_sides":required,"side_changes":switches,"fixed_layout":old,
                "has_arbitrarily_close_copy":False}
    # y=(3/2-x)/k has the supported pattern of signs.
    for k in count(32):
        trial=old|{"b":(Q(1,k),Q(1),Q(-3,2*k))}
        if G["generic"](trial) and G["orders_valid"](target,trial):
            return {"required_sides":required, "has_arbitrarily_close_copy":True,
                    "profile":target,"layout":trial,**G["literal"](target,trial)}


def crown_replay():
    bank=json.loads((HERE/"crown-witnesses.json").read_text())
    choices={}
    for i in range(10):
        same = i%5
        opposite = (1-i//5)*5
        neighbors = tuple(opposite+j for j in range(5) if j!=same)
        choices[i]=[part(((neighbors[0],neighbors[j]),
                          tuple(neighbors[k] for k in range(1,4) if k!=j))) for j in range(1,4)]
    moves=[]
    for order,flip in product(permutations(range(5)),(0,1)):
        image=tuple(order[i%5]+5*((i//5)^flip) for i in range(10))
        maps=tuple(tuple(choices[image[i]].index(part(tuple(tuple(image[j] for j in row) for row in option)))
                         for option in choices[i]) for i in range(10))
        moves.append((image,maps))
    covered=set()
    checks=0
    for key,(word,slopes,intercepts) in bank.items():
        orbit=set()
        for image,maps in moves:
            out=[None]*10
            for i,v in enumerate(word):
                out[image[i]]=maps[i][v]
            orbit.add(encode(out))
        assert min(orbit)==encode(map(int,key)) and not covered&orbit
        covered.update(orbit)
        marked={i:tuple(tuple(sorted(g)) for g in sorted(choices[i][v],key=min))
                for i,v in enumerate(word)}
        lines={i:(Q(a),Q(-1),Q(c)) for i,(a,c) in enumerate(zip(slopes,intercepts,strict=True))}
        assert G["generic"](lines) and G["orders_valid"](marked,lines)
        checks += G["literal"](marked,lines)["literal_pairs"]
    assert len(covered)==3**10
    return {"orbit_count":len(bank),"labelled_splits":len(covered),"literal_pairs":checks}


def replay():
    bank,orbit_sizes,base_checks=complete_bipartite_bank()
    cases = (
        "00"*5, "11"+"00"*4, "11"+"00"*5, "11"*2+"00"*6,
        "11"+"00"*8, "00"*10, "01001001110100100111",
        "0111010111111100000110010111", "T0"+"11"+"11"+"00"+"00"+"0T"+"00",
        "TT"+"11"+"TT"+"11"+"00"+"00", "T1"+"00"+"1T"+"01"+"00"+"10"+"00"+"00"+"11",
        "T01T10TTT0", "TT"+"00"+"T1"+"00"+"TT"+"11"+"00"+"00",
        "T1"+"00"+"TT"+"01"+"1T"+"11"+"00"+"00"+"00",
        "T1"+"00"+"TT"+"11"+"0T"+"00"+"00",
    )
    return {"complete_bipartite_labelled_splits":len(bank),
            "orbit_size_histogram":dict(sorted(Counter(orbit_sizes).items())),
            "complete_bipartite_literal_pairs":base_checks,
            "five_layer_replay":small_ring_replay(5),"six_layer_replay":small_ring_replay(6),
            "crown_replay":crown_replay(),"rings":[solve(word) for word in cases],
            "separated_twin_slots": {"accept":twin_control((1,1,-1,-1)),
                                     "reject_near":twin_control((1,-1,1,1))}}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--word")
    args=cli.parse_args()
    print(json.dumps(solve(args.word) if args.word is not None else replay(),
                     default=str,indent=2,sort_keys=True))

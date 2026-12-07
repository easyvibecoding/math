"""Classify every split on a cycle square with at least seven supports."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import count, product
import argparse
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
LIFT = runpy.run_path(str(HERE / "square-lifting-replay.py"))
OCT = runpy.run_path(str(HERE.parent / "projective-chart" / "parity-replay.py"))
L = LIFT["LAYOUT"]
profile = LIFT["square_profile"]
meet, through, generic = (L[k] for k in ("meeting", "through", "generic"))

GAPS = {
    (1, False): [-1, 1],
    (2, False): [-1, 0, 1],
    (3, False): [-1, Q(-1, 3), Q(1, 3), 1],
    (2, True): [-1, 2, -1],
    (3, True): [-1, Q(7, 3), Q(-1, 3), -1],
}


def can_realize(word):
    return "S" in word or word.count("N") % 2 == 0


def dihedral(order):
    for v in (order, order[::-1]):
        for k in range(len(v)):
            yield v[k:] + v[:k]


def orientation(word):
    return min(dihedral(word))


@lru_cache(maxsize=1)
def seven_bank():
    return json.loads((HERE / "square-seven-witnesses.json").read_text())


def base_seven(order, kinds):
    key, names = min(("".join(kinds[v] for v in ids), ids) for ids in dihedral(order))
    slopes, intercepts = seven_bank()[key]
    return {v: (Q(m), Q(-1), Q(b)) for v, m, b in zip(names, slopes, intercepts, strict=True)}


@lru_cache(maxsize=1)
def deletion_bank():
    return json.loads((HERE / "square-seven-deletion-witnesses.json").read_text())


def deletion_key(order, kinds, missing):
    key, pair, names = min(("".join(kinds[v] for v in ix),
                            tuple(sorted(ix.index(v) for v in missing)),ix)
                           for ix in dihedral(order))
    return key + ":" + ",".join(map(str,pair)), names


@lru_cache(maxsize=1)
def six_bank():
    source = HERE.parent / "projective-chart" / "octahedral-witnesses.json"
    canonical = (0, 2, 4, 1, 3, 5)  # mates on the six-cycle are opposite
    bank = {}
    for item in json.loads(source.read_text()):
        slopes, intercepts = item["slopes"], item["intercepts"]
        for perm in OCT["matching_automorphisms"]():
            lines = {v: (Q(slopes[perm[i]]), Q(-1), Q(intercepts[perm[i]]))
                     for v, i in enumerate(canonical)}
            label = []
            for v in lines:
                for t in "SN":
                    split = profile(tuple(lines), dict.fromkeys(lines, t))[v]
                    if L["orders_valid"]({v: split}, lines):
                        label.append(t)
                        break
                else:
                    break
            if len(label) == 6:
                bank.setdefault("".join(label), tuple(lines.values()))
    assert bank.keys() == {"".join(w) for w in product("SN", repeat=6)}
    return bank


def even_near_far(order):
    lines = {}
    for i, v in enumerate(order):
        t = Q(1+i, 16*len(order))
        lines[v] = (Q(-t), Q(1), -t*t) if i % 2 == 0 else (Q(1), -t, -1+t-t*t)
    return lines


def rational_pi(tol):
    def atan(inv):
        z, val = Q(1, inv), Q(0)
        term = z
        for k in count():
            val += term/(2*k+1)
            term *= -z*z
            if abs(term)/(2*k+3) < tol/32:
                return val

    return 16*atan(5)-4*atan(239)


def small_rotation(size, full_turn, bits):
    unit = 2**bits
    tol = Q(1, 16*unit)
    angle = (2 if full_turn else 1)*rational_pi(tol)/size

    def series(start, degree):
        value, term = Q(0), start
        for k in count(degree, 2):
            value += term
            term *= -angle*angle/((k+1)*(k+2))
            if abs(term)<tol:
                return Q(round(value*unit),unit)

    return series(Q(1), 0), series(angle, 1)


def regularize(trial, target):
    placed = {}
    for v, line in trial.items():
        placed[v] = L["regular_near"](line, placed, lambda u:
                                     L["orders_valid"](target, trial | placed | {v: u}))
    return placed


def compact(layout, target):
    scaled = {v: tuple(x/max(map(abs,row)) for x in row) for v,row in layout.items()}
    for bits in count(14, 6):
        denominator = 2**bits
        trial = {v: tuple(Q(round(x*denominator),denominator) for x in row)
                 for v,row in scaled.items()}
        if generic(trial) and L["orders_valid"](target, trial):
            return trial


def angular_layout(order, kinds, stages):
    size = len(order)
    first = next(i for i, v in enumerate(order) if kinds[v]=="N")
    order = order[first:] + order[:first]
    sites = [i for i,v in enumerate(order) if kinds[v]=="N"]
    gaps = [j-i-1 for i,j in zip(sites, sites[1:]+[size], strict=True)]
    assert gaps and set(gaps) <= {1, 2, 3}
    stable = next((i for i,k in enumerate(gaps) if k>1), None)
    full = stable is None and len(gaps)%2==0
    same = stable if not full and len(gaps)%2==0 else None
    differences, sign = [], 1
    for i, k in enumerate(gaps):
        differences += [sign*d for d in GAPS[k, i==same]]
        if i!=same:
            sign = -sign
    assert sign==(1 if full else -1)
    heights, total = [], Q(0)
    for value in differences:
        heights.append(total)
        total += value
    assert total==0 and len(heights)==size
    stages["angular_full_turn" if full else "angular_half_turn"] += 1
    if same is not None:
        stages[f"angular_same_sign_gap_{gaps[same]}"] += 1
    target = profile(order, kinds)
    for bits in count(14, 3):
        c, s = small_rotation(size, full, bits)
        unit = 2**bits
        u, v = Q(1), Q(0)
        trial = {}
        for name, h in zip(order, heights, strict=True):
            trial[name] = (u, v, -h)
            u,v = Q(round((c*u-s*v)*unit),unit), Q(round((s*u+c*v)*unit),unit)
        if L["orders_valid"](target, trial):
            return compact(regularize(trial, target), target)


def insert_same_side(order, fresh, kinds, old, target):
    m = order.index(fresh)
    left, pivot, right, _ = (order[(m+j)%len(order)] for j in (-2,-1,1,2))
    assert all(kinds[v]=="S" for v in (left, pivot, fresh, right))
    old_order = tuple(v for v in order if v!=fresh)
    blocks = profile(old_order, kinds)[pivot]
    axis = L["SIDE"].axis(old[pivot])
    marks = [[meet(old,pivot,v) for v in block] for block in blocks]
    by_axis = lambda p: p[axis]
    if by_axis(marks[0][0])>by_axis(marks[1][0]):
        marks.reverse()
    low,high = max(marks[0],key=by_axis),min(marks[1],key=by_axis)
    other = {meet(old,pivot,v) for v in old if v!=pivot}
    for k in count(2):
        gauge = L["plus"](low,L["scaled"](Q(1,k),tuple(y-x for x,y in zip(low,high))))
        if gauge not in other:
            break
    a,b,_ = old[pivot]
    perturbation = b,-a,-b*gauge[0]+a*gauge[1]
    for k in count(4):
        limit = L["plus"](old[pivot],L["scaled"](Q(1,2**k),perturbation))
        if L["orders_valid"](target, old | {fresh:limit}):
            return L["regular_near"](limit, old,
                                     lambda u: L["orders_valid"](target, old | {fresh:u}))


def restricted(target, missing):
    return {v: tuple(tuple(w for w in row if frozenset((v,w))!=missing) for row in blocks)
            for v,blocks in target.items()}


def remove_crossed(order, kinds, at):
    fresh = order[at]
    remain = tuple(v for v in order if v!=fresh)
    reduced_kinds = dict(kinds)
    for v in (order[at-1], order[(at+1)%len(order)]):
        reduced_kinds[v] = {"N":"X","X":"N","S":"S"}[kinds[v]]
    return fresh, remain, reduced_kinds


def add_crossed(old, fresh, target):
    reduced_marks = []
    for block in target[fresh]:
        if len(block)==2:
            reduced_marks.append(meet(old,*block))
            continue
        receiver, = block
        buddy, = (v for row in target[receiver] if fresh in row for v in row if v!=fresh)
        point = meet(old,receiver,buddy)
        a,b,_ = old[receiver]
        direction = b,-a
        avoided = {meet(old,receiver,v) for v in old if v!=receiver}
        for k in count(4):
            trial = L["plus"](point,L["scaled"](Q(1,2**k),direction))
            if trial in avoided:
                continue
            other = meet(old,*next(row for row in target[fresh] if len(row)==2))
            if L["orders_valid"](target,old | {fresh:through(other,trial)}):
                reduced_marks.append(trial)
                break
    candidate = L["regular_near"](through(*reduced_marks),old,
                                  lambda u: L["orders_valid"](target,old | {fresh:u}))
    return compact(old | {fresh:candidate},target)


def construct_deleted(order, kinds, missing, stages):
    size = len(order)
    word = "".join(kinds[v] for v in order)
    if can_realize(word):
        return construct(order,kinds,stages)
    if size==7:
        key,names = deletion_key(order,kinds,missing)
        slopes, intercepts = deletion_bank()[key]
        stages["seven_deletion_base"] += 1
        return {v: (Q(m),Q(-1),Q(b)) for v,m,b in zip(names,slopes,intercepts,strict=True)}
    full = profile(order,kinds)
    target = restricted(full,missing)
    if "X" in word:
        fresh, remain, reduced_kinds = remove_crossed(order,kinds,word.index("X"))
        next_missing = missing
        if fresh in missing:
            lost, = missing-{fresh}
            next_missing = frozenset(next(row for row in full[fresh] if lost in row))
        old = construct_deleted(remain,reduced_kinds,next_missing,stages)
        stages["crossed_with_deleted_contact" if fresh in missing else "crossed_away_from_deletion"] += 1
        return add_crossed(old,fresh,target)
    # Protect the current deletion at steps 0 and 1 or 2 and insert after step 3.
    order = next(names for names in dihedral(order)
                 if any(frozenset((names[0],names[j]))==missing for j in (1,2)))
    A,B,Cp,Bp,C,D = order[2:8]
    remain = tuple(v for v in order if v not in (Cp,Bp))
    old = construct_deleted(remain,kinds,missing,stages)
    stages["pair_insertion_away_from_deletion"] += 1
    return compact(LIFT["insert_near_far_pair"](
        old,restricted(profile(remain,kinds),missing),target,A,B,Cp,Bp,C,D),target)


def construct(order, kinds, stages):
    size = len(order)
    word = "".join(kinds[v] for v in order)
    if size==6:
        stages["six_binary_base"] += 1
        return dict(zip(order,six_bank()[word],strict=True))
    if size==7:
        stages["seven_base"] += 1
        return base_seven(order,kinds)

    target = profile(order,kinds)
    if "X" in word:
        fresh, remain, reduced_kinds = remove_crossed(order,kinds,word.index("X"))
        old = construct(remain,reduced_kinds,stages)
        stages["crossed_smoothing"] += 1
        return add_crossed(old,fresh,target)
    if "S" not in word:
        stages["even_near_far"] += 1
        return even_near_far(order)
    if "N" not in word:
        stages["all_same_side"] += 1
        _, standard = LIFT["CORE"]["tangent_layout"](size)
        return {v:standard[i] for i,v in enumerate(order)}
    for i in range(size):
        if word[i]==word[(i+1)%size]=="N":
            A,B,Cp,Bp,C,D = (order[(i+j)%size] for j in range(-2,4))
            remain = tuple(v for v in order if v not in (Cp,Bp))
            old = construct(remain,kinds,stages)
            stages["near_far_pair_insertion"] += 1
            return compact(LIFT["insert_near_far_pair"](
                old,profile(remain,kinds),target,A,B,Cp,Bp,C,D), target)

    # Shrink long runs of same-side vertices, retaining the stable base
    # for a single N and using the angular construction on smaller mixed words.
    removed = []
    core = order
    while len(core)>7:
        n = len(core)
        i = next((j for j in range(n) if all(kinds[core[(j+k)%n]]=="S" for k in (-2,-1,0,1))),None)
        if i is None:
            break
        removed.append((core, core[i]))
        core = core[:i]+core[i+1:]
    if len(core)==7:
        old = base_seven(core,kinds)
        stages["seven_base"] += 1
    else:
        old = angular_layout(core,kinds,stages)
    for parent,v in reversed(removed):
        target = profile(parent,kinds)
        old[v] = insert_same_side(parent,v,kinds,old,target)
        old = compact(old,target)
        stages["same_side_insertion"] += 1
    return old


def split_support(target, layout, opened):
    # The two split halves now share only one point and can be transverse.
    new = len(layout)
    first, second = target[opened]
    lifted = {}
    for v,row in target.items():
        if v==opened:
            lifted[v] = ((*first,new),)
        elif v in second:
            lifted[v] = tuple(tuple(new if w==opened else w for w in block) for block in row)
        else:
            lifted[v] = row
    lifted[new] = ((*second,opened),)
    added = L["regular_near"](layout[opened],layout,
                              lambda u: L["orders_valid"](lifted,layout | {new:u}))
    final = compact(layout | {new:added},lifted)
    return lifted,final


def decide(word, missing=None, opened=None):
    if len(word)<7 or set(word) - {"N", "S", "X", "F"}:
        raise ValueError("use at least seven symbols N/S/X, or F for a free support")
    order = tuple(range(len(word)))
    if opened is not None and (opened not in order or word[opened]=="F" or missing is not None):
        raise ValueError("open one split row by itself")
    fixed = word.replace("F","S")
    working_word = fixed if opened is None else fixed[:opened]+"S"+fixed[opened+1:]
    kinds = dict(zip(order,working_word,strict=True))
    completed = profile(order,kinds)
    stages = Counter()
    constraints = completed
    if missing is not None:
        if len(missing)!=2 or not missing <= set(order):
            raise ValueError("supply two distinct cycle labels")
        u,v = sorted(missing)
        if v not in sum(completed[u],()):
            raise ValueError("the two labels must have cyclic distance one or two")
        constraints = restricted(completed,missing)
        layout = construct_deleted(order,kinds,missing,stages)
    elif can_realize(working_word):
        layout = construct(order,kinds,stages)
    else:
        return {"word":word,"realizable":False,"near_far_count":fixed.count("N")}
    assert generic(layout) and L["orders_valid"](constraints,layout)
    original = {v: (sum(row,()),) if word[v]=="F" else row for v,row in constraints.items()}
    if opened is not None:
        declared = profile(order,dict(zip(order,fixed,strict=True)))
        declared = {v: (sum(row,()),) if word[v]=="F" else row for v,row in declared.items()}
        original,layout = split_support(declared,layout,opened)
        stages["one_private_point_deleted"] += 1
    return {"word":word,"realizable":True,"profile":original,"layout":layout,
            "deleted_contact":sorted(missing) if missing is not None else None,
            "opened_split":opened,"stages":dict(stages),**L["literal"](original,layout)}


def gap_checks():
    count = 0
    c0 = Q(4,5)
    for d in GAPS.values():
        pad=[d[0],*d,d[-1]]
        for i in range(1,len(d)):
            h=sum(d[:i])
            sign=1 if d[i]>d[i-1] else -1
            left=((0,2*(d[i-1]-h),2*h),(pad[i-1]+pad[i]-2*h,0,2*h))
            right=((0,2*(d[i]+h),-2*h),(pad[i+1]+pad[i+2]+2*h,0,-2*h))
            for a,b in product(left,right):
                q0,q1,q2=(sign*(y-x) for x,y in zip(a,b,strict=True))
                assert q2>=0 and q1+2*c0*q2>=0 and q0+c0*q1+c0*c0*q2>0
                count += 1
    return count


def replay():
    base = {orientation("".join(w)) for w in product("SNX",repeat=7)}
    allowed = {w for w in base if can_realize(w)}
    assert allowed==seven_bank().keys()
    seven_literal = sum(decide(w)["literal_pairs"] for w in sorted(allowed))
    binary_six = six_bank()
    assert all(generic(dict(enumerate(rows)))
               and L["orders_valid"](profile(tuple(range(6)),dict(enumerate(w))),dict(enumerate(rows)))
               for w,rows in binary_six.items())
    samples = (
        "SNNNSSNN", "NXNXNSNXNNX", "NNNXNNXNNXNXN", "NX"*10,
        "N"*12, "S"*13, "NS"*6, "NS"*5, "NSS"*4, "NSS"*5, "NSSS"*4, "NSS"*4+"NS",
        "NSSS"*3+"NSS", "NSS"+"NS"*4, "NSSS"+"NS"*3, "NSSSSSS"*5,
        "NNXNSNNXSSSNNXXXSSNF", "S"*9+"N"+"S"*8,
    )
    controls = [decide(w) for w in samples]
    assert all(result["realizable"]==can_realize(w.replace("F","S"))
               for w,result in zip(samples,controls,strict=True))
    no_base = {"".join(w) for w in product("NX",repeat=7) if w.count("N")%2}
    base_edges = {(i,(i+d)%7) for i in range(7) for d in (1,2)}
    deletion_keys = {deletion_key(tuple(range(7)),dict(enumerate(w)),e)[0]
                     for w in no_base for e in base_edges}
    assert deletion_keys == deletion_bank().keys()
    deletion_literal = 0
    for key in sorted(deletion_keys):
        word, edge = key.split(":")
        deletion_literal += decide(word,frozenset(map(int,edge.split(","))))["literal_pairs"]
    deletion_controls = [
        decide("N"*15,frozenset((4,6))),
        decide("NXNNNNNN",frozenset((0,1))),
        decide("NXNNNNNN",frozenset((1,3))),
        decide("NXNNNNNN",frozenset((3,4))),
        decide("NXNNNXXNNXXN",frozenset((1,3))),
        decide("N"*11,opened=0),
        decide("NXNNNNNN",opened=1),
    ]
    return {"seven_classes":len(base),"seven_feasible":len(allowed),
            "seven_literal_pairs":seven_literal,"six_binary_positive":len(binary_six),
            "strict_gap_polynomials":gap_checks(),"controls":controls,
            "seven_deletion_classes":len(deletion_keys),"seven_deletion_literal_pairs":deletion_literal,
            "deletion_controls":deletion_controls}


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--word",help="N near–far, S same-side, X third split, F free")
    cli.add_argument("--delete", type=int, nargs=2, metavar=("U","V"), help="erase one contact")
    cli.add_argument("--open", type=int, metavar="V", help="erase one private pin at a split row")
    args = cli.parse_args()
    if args.word is None and (args.delete is not None or args.open is not None):
        cli.error("a deletion requires --word")
    result = (decide(args.word,frozenset(args.delete) if args.delete else None,args.open)
              if args.word is not None else replay())
    print(json.dumps(result, indent=2, sort_keys=True, default=str))

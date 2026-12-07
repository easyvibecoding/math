"""Replay networks with changed splits and forest or supported cyclic joins."""

from fractions import Fraction as Q
from itertools import combinations, count, product
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE / "split-frame-pole-replay.py"))
F, G, det = P["F"], P["G"], P["det"]
scale, sub = F["scale"], F["sub"]
line, meeting = P["line"], G["meeting"]
N = runpy.run_path(str(HERE / "noncrossing-frame-replay.py"))


def add(a, b):
    return tuple(x+y for x,y in zip(a,b,strict=True))


def map_point(p, source, target):
    denominator = det(*source)
    return add(scale(det(p,source[1])/denominator,target[0]),
               scale(det(source[0],p)/denominator,target[1]))


def normal_vectors(vectors):
    assert F["balanced"](vectors)
    scaled = tuple(scale(abs(det(vectors[i-1],vectors[(i+1)%3])),vectors[i])
                   for i in range(3))
    assert add(add(*scaled[:2]),scaled[2])==(0,0)
    return scaled


def align(arrays, target):
    X,Y = arrays
    directions = tuple(sub(y,x) for x,y in zip(X,Y,strict=True))
    source = normal_vectors(directions)
    mapped = [tuple(map_point(p,source[:2],target[:2]) for p in row) for row in (X,Y)]
    for i,v in enumerate(target):
        w = sub(mapped[1][i],mapped[0][i])
        assert det(v,w)==0 and sum(x*y for x,y in zip(v,w,strict=True))>0
    return mapped


def rotated_seed(word, bank):
    for i in range(3):
        key = word[i:]+word[:i]
        if key in bank:
            return [row[-i:]+row[:-i] if i else row for row in bank[key]]
    raise ValueError(f"No prototype for {word}")


def load_bank(name):
    raw = json.loads((HERE / name).read_text())
    return {word:F["EAR"]["rational_arrays"](value) for word,value in raw.items()}


def port_word(word, keep):
    omit, = set(range(3))-set(keep)
    start = (omit+1)%3
    return word[start:]+word[:start],start


def elimination(rows, words, exceptional, pair_bank):
    remaining = set(exceptional)
    occurrences = F["incidence"](rows)
    instructions = []
    while remaining:
        for v in sorted(remaining):
            keep = tuple(i for i,(e,_) in enumerate(rows[v])
                         if any(u!=v and u in remaining for u,_ in occurrences[e]))
            if len(keep)<=1 or (len(keep)==2 and port_word(words[v],keep)[0] in pair_bank):
                remaining.remove(v)
                instructions.append((v,keep))
                break
        else:
            raise ValueError("No eligible frame in the remaining exceptional subgraph")
    return instructions


def pin_two_ears(arrays, places, vectors, indices):
    i,j=indices
    # Align the crossing with the prescribed one, then enlarge both gaps.
    pin_lines={k:line(places[k],add(places[k],vectors[k])) for k in indices}
    center=meeting(pin_lines,i,j)
    X,Y=arrays
    source_lines={k:line(X[k],Y[k]) for k in indices}
    source_center=meeting(source_lines,i,j)
    X,Y=[tuple(sub(p,source_center) for p in row) for row in (X,Y)]
    alpha=Q(1)
    for k in indices:
        coordinate=0 if vectors[k][0] else 1
        a,b=(r[k][coordinate]/vectors[k][coordinate] for r in (X,Y))
        assert a<0<b
        z=(places[k][coordinate]-center[coordinate])/vectors[k][coordinate]
        alpha=max(alpha,1+abs(z)/min(-a,b))
    return [tuple(add(center,scale(alpha,p)) for p in row) for row in (X,Y)]


def place_exceptional(rows, words, targets, seed_bank, pair_bank, instructions):
    placed, gaps = {}, {}
    for v,keep in reversed(instructions):
        if len(keep)==2:
            word,start=port_word(words[v],keep)
            arrays=[row[-start:]+row[:-start] if start else row
                    for row in pair_bank[word]]
            arrays=align(arrays,targets[v])
            places={i:gaps[rows[v][i][0]] for i in keep}
            X,Y=pin_two_ears(arrays,places,targets[v],keep)
        else:
            X,Y=align(rotated_seed(words[v],seed_bank),targets[v])
            if keep:
                i,=keep
                delta=sub(gaps[rows[v][i][0]],scale(Q(1,2),add(X[i],Y[i])))
                X,Y=[tuple(add(p,delta) for p in row) for row in (X,Y)]
        placed[v]=X,Y
        for i,(e,_) in enumerate(rows[v]):
            assert (e in gaps)==(i in keep)
            p=gaps.setdefault(e,scale(Q(1,2),add(X[i],Y[i])))
            a,b=sub(p,X[i]),sub(p,Y[i])
            assert det(a,b)==0 and sum(x*y for x,y in zip(a,b,strict=True))<0
    return placed


def prescribed_rows(rows, orientations, placed):
    ears = {e:i for i,e in enumerate(sorted(orientations))}
    fixed, windows = {}, {e:[] for e in ears}
    for v,(X,Y) in placed.items():
        for i,(e,s) in enumerate(rows[v]):
            a,b = (X[i],Y[i]) if s==1 else (Y[i],X[i])
            if e in fixed:
                assert all(sum(x*y for x,y in zip(fixed[e],(*p,1),strict=True))==0
                           for p in (a,b))
            else:
                fixed[e]=line(a,b)
            windows[e].append((a,b))
    for e,(x,y) in orientations.items():
        if e not in fixed:
            fixed[e]=(y,-x,Q(0))
            windows[e].append(((-x,-y),(x,y)))
    return ears,fixed,windows


def choose_gaps(fixed, windows, orientations):
    picked={}
    for e,position in windows.items():
        direction=orientations[e]
        j=0 if direction[0] else 1

        def parameter(p):
            return p[j]/direction[j]

        low = max((a for a,_ in position),key=parameter)
        high = min((b for _,b in position),key=parameter)
        assert parameter(low)<parameter(high)
        forbidden = [l for f,l in fixed.items() if f!=e]
        forbidden.extend(line(p,q) for p,q in combinations(picked.values(),2))
        for i in range(1,len(forbidden)+2):
            z=add(low,scale(Q(i,len(forbidden)+2),sub(high,low)))
            if all(sum(x*y for x,y in zip(l,(*z,1),strict=True)) for l in forbidden):
                picked[e]=z
                break
        else:
            raise AssertionError("Gap-centre choice exhausted")
    return picked


def complete_frame(word, gaps, vectors):
    profile=P["profile"](word)
    if word=="MMM":
        assert det(sub(gaps[1],gaps[0]),sub(gaps[2],gaps[0]))
        a=b=(1,1,1)
        attempts=(Q(1,2**k) for k in count())
    else:
        for i in range(3):
            key=word[i:]+word[:i]
            if key in P["BALANCED_BANK"]:
                a,b=P["BALANCED_BANK"][key][:3],P["BALANCED_BANK"][key][3:]
                if i:
                    a,b=a[-i:]+a[:-i],b[-i:]+b[:-i]
                break
        else:
            raise ValueError(f"No common-pole prototype for {word}")
        attempts=(Q(2**k) for k in count())
    for h in attempts:
        X=tuple(add(g,scale(-h*s,w)) for g,s,w in zip(gaps,a,vectors,strict=True))
        Y=tuple(add(g,scale(h*s,w)) for g,s,w in zip(gaps,b,vectors,strict=True))
        if G["orders_valid"](profile,P["from_ends"](X,Y)):
            return X,Y


def construct(rows, words, seed_bank, cycle_bank):
    orientations={}
    for c in F["parts"](rows):
        directions,_=F["geometry_directions"](c)
        if directions is None:
            raise ValueError("The balanced-direction construction is exceptional")
        orientations.update(directions)
    orientations=F["distinct_directions"](rows,orientations)
    targets={v:normal_vectors(F["local"](rows,orientations,v)) for v in rows}
    poles={w for key in P["BALANCED_BANK"] for w in P["rotated"](key)}
    exceptional={v for v in rows if words[v] not in poles|{"MMM"}}
    instructions=elimination(rows,words,exceptional,cycle_bank)
    placed=place_exceptional(rows,words,targets,seed_bank,cycle_bank,instructions)
    ears, fixed, windows = prescribed_rows(rows,orientations,placed)
    gaps=choose_gaps(fixed,windows,orientations)
    for v in rows.keys()-placed.keys():
        placed[v]=complete_frame(words[v],[gaps[e] for e,_ in rows[v]],targets[v])
    initial={ears[e]:l for e,l in fixed.items()}
    profile={i:[(),()] for i in initial}
    for k,v in enumerate(rows):
        X,Y=placed[v]
        indices={i:len(ears)+3*k+i for i in range(3)}
        indices.update({i+3:ears[e] for i,(e,_) in enumerate(rows[v])})
        for i,parts in P["profile"](words[v]).items():
            support=indices[i]
            if i<3:
                initial[support]=line(X[i],Y[i-1])
                profile[support]=tuple(tuple(indices[j] for j in block) for block in parts)
            else:
                sign=rows[v][i-3][1]
                for j,block in enumerate(parts if sign==1 else parts[::-1]):
                    profile[support][j]+=tuple(indices[u] for u in block)

    def preserves_gaps(L):
        for e,support in ears.items():
            vector=orientations[e]
            j=0 if vector[0] else 1
            if not all(sign*(meeting(L,support,w)[j]-gaps[e][j])*vector[j]>0
                       for sign,block in zip((-1,1),profile[support],strict=True)
                       for w in block):
                return False
        return True

    assert G["orders_valid"](profile,initial) and preserves_gaps(initial)
    literal=F["regular_layout"](initial,profile,{ears[e]:l for e,l in fixed.items()},
                                preserves_gaps)
    return literal | {"exceptional_frames":len(exceptional),
                      "fixed_inputs_used":[len(keep) for _,keep in reversed(instructions)]}


def validate_banks(seed_bank, cycle_bank):
    canonical={min(P["rotated"]("".join(w))) for w in product("CMT",repeat=3)}
    assert len(canonical)==11 and seed_bank.keys()==canonical
    assert set(cycle_bank)=={''.join(w) for w in product("CMT",repeat=3)}-{"MMM","TMT"}
    tested=0
    for bank in (seed_bank,cycle_bank):
        for w,(X,Y) in bank.items():
            lines=P["from_ends"](X,Y)
            assert F["balanced"]([sub(y,x) for x,y in zip(X,Y,strict=True)])
            profile=P["profile"](w)
            assert G["generic"](lines) and G["orders_valid"](profile,lines)
            tested+=G["literal"](profile,lines)["literal_pairs"]
            if bank is seed_bank:
                assert all(not N["meet_closed"](X[i],Y[i],X[j],Y[j])
                           for i,j in combinations(range(3),2))
            else:
                z=meeting(lines,3,4)
                assert N["on"](z,X[0],Y[0]) and N["on"](z,X[1],Y[1])
                assert z not in X+Y
    return tested


def replay():
    seed_bank=load_bank("altered-frame-witnesses.json")
    cycle_bank=load_bank("two-ear-altered-witnesses.json")
    bank_pairs=validate_banks(seed_bank,cycle_bank)
    K4=tuple(combinations(range(4),2))
    petersen=([(i,(i+1)%5) for i in range(5)]
              +[(i+5,(i+2)%5+5) for i in range(5)]+[(i,i+5) for i in range(5)])
    digons=((0,1),(0,1),(1,2),(2,3),(2,3),(3,0))
    prism=tuple((i,(i+1)%3) for i in range(3))
    prism+=tuple((i+3,j+3) for i,j in prism)+tuple((i,i+3) for i in range(3))
    cases={
        "three_alterations_on_path":(F["network"](petersen),
            ("CCC","CTT","CMM","TCM","TTT","MMM","MMM","TTT","TCC","MMM")),
        "four_exceptions_in_two_trees":(F["network"](petersen,(0,4,8)),
            ("CCT","MMM","MTT","CMT","CCC","CMM","TCC","MMM","MTT","MMM")),
        "all_MMM_with_one_twist":(F["network"](K4,(0,)),("MMM",)*4),
        "triangle_of_CCC":(F["network"](K4,(0,5)),("CCC","CCC","CCC","MMM")),
        "two_cycles_in_one_component":(F["network"](prism,(0,3)),("CCC",)*5+("MMM",)),
        "digon_with_tree":(F["network"](digons,(2,)),("CCC","CCC","MMM","CCC")),
        "two_port_with_bad_neighbor":(F["network"](K4),("TMT","CCC","CTT","MMM")),
    }
    outcomes={}
    for name,(rows,word) in cases.items():
        outcomes[name]=construct(rows,dict(zip(rows,word,strict=True)),seed_bank,cycle_bank)
    negatives={}
    for name,rows,words in (
        ("cubic_core",F["network"](K4),("CCC",)*4),
        ("all_bad_three_cycle",F["network"](K4),("TMT","TMT","TMT","MMM")),
    ):
        try:
            construct(rows,dict(zip(rows,words,strict=True)),seed_bank,cycle_bank)
        except ValueError as error:
            negatives[name]=str(error)
        else:
            raise AssertionError(f"An unsupported core was accepted: {name}")
    X=((Q(0),Q(2)),(Q(9,10),Q(0)),(Q(3,4),Q(1,4)))
    Y=((Q(4,5),Q(0)),(Q(1,2),Q(1,2)),(Q(0),Q(9,10)))
    lines=P["from_ends"](X,Y)
    assert G["generic"](lines) and G["orders_valid"](P["profile"]("TMT"),lines)
    assert N["meet_closed"](X[0],Y[0],X[1],Y[1])
    assert not F["balanced"]([sub(y,x) for x,y in zip(X,Y,strict=True)])
    contrast=G["literal"](P["profile"]("TMT"),lines)
    return {"seed_words":sorted(seed_bank),"two_fixed_ear_words":sorted(cycle_bank),
            "bank_literal_pairs":bank_pairs,"cases":outcomes,
            "beyond_constructor":negatives,
            "unbalanced_TMT_with_crossing":contrast}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True))

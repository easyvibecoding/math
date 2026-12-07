"""Certify all 144 crossed two-contact replacements of the frozen Ringel profile."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
RINGEL = runpy.run_path(str(HERE / "ringel-eight-replay.py"))
F = runpy.run_path(str(HERE.parent / "fixed-free-layouts/replay.py"))
P = runpy.run_path(str(HERE.parent / "two-separator/probe.py"))
verify = runpy.run_path(str(HERE / "projection-flip-replay.py"))["verify_wiring"]
O = tuple(range(1,9))
NEW = 9
PROFILE = RINGEL["FROZEN_PAIR_PROFILE"]


def profiles():
    edges = tuple((v,u) for v, rows in zip(O,PROFILE,strict=True)
                  for u in sorted(sum(rows,())) if v<u)
    for e,f in combinations(edges,2):
        a,b=e
        c,d=f
        if len({a,b,c,d})!=4:
            continue
        replacement = {u:v for p,q in (e,f) for u,v in ((p,q),(q,p))}
        marked = tuple(tuple(tuple(NEW if replacement.get(v)==u else u for u in row)
                             for row in rows) for v,rows in zip(O,PROFILE,strict=True))
        for crossed in (((a,c),(b,d)),((a,d),(b,c))):
            yield ((e,f),crossed), marked+(crossed,)


def retained_wiring(orders, target):
    """All admissible schedules with the eight complete old crossing orders fixed."""
    wants = orders
    slots={v:{w:i for i,row in enumerate(rows) for w in row} for v,rows in zip((*O,NEW),target,strict=True)}
    lower={}
    for a in O:
        kept=[v for v in wants[a] if v in slots[a]]
        lower[a]=slots[a][kept[0]]
    for gap in range(9):
        initial=O[:gap]+(NEW,)+O[gap:]
        rank={v:i for i,v in enumerate(initial)}

        @lru_cache(maxsize=None)
        def visit(active):
            if active==initial[::-1]:
                return ()
            now={v:i for i,v in enumerate(active)}

            def before(v,w):
                return (now[v]<now[w])!=(rank[v]<rank[w])

            def eligible(v,w):
                if v!=NEW and w!=NEW:
                    first=next(x for x in wants[v] if not before(v,x))
                    return first==w
                if v==NEW:
                    if w not in slots[v]:
                        return True
                    opposite=target[-1][1-slots[v][w]]
                    count=sum(before(v,x) for x in opposite)
                    return count in (0,len(opposite))
                if NEW not in slots[v]:
                    return True
                opponent=target[v-1][1-slots[v][NEW]]
                count=sum(before(v,x) for x in opponent)
                return count==(0 if slots[v][NEW]==lower[v] else len(opponent))

            for i,(v,w) in enumerate(zip(active,active[1:])):
                if rank[v]>rank[w] or not eligible(v,w) or not eligible(w,v):
                    continue
                state=active[:i]+(w,v)+active[i+2:]
                tail=visit(state)
                if tail is not None:
                    return ((v,w),*tail)
            return None

        result=visit(initial)
        if result is not None:
            verify(initial,result)
            order={tuple(sorted(ab)):i for i,ab in enumerate(result)}
            for v,rows in zip((*O,NEW),target,strict=True):
                x,y=[tuple(order[tuple(sorted((v,w)))] for w in row) for row in rows]
                assert max(x)<min(y) or max(y)<min(x)
            return initial,result
    return None


def comparison(old, first, second):
    mi, bi = old[first]
    mj, bj = old[second]
    return bi-bj, mj-mi, bj*mi-bi*mj


def insert(old, profile, fresh=NEW):
    """Find one new line or exhaust the strict linear direction chambers."""
    fixed = {i: (Q(m), Q(-1), Q(b)) for i, (m,b) in old.items()}
    attached = sorted(sum(profile[fresh], ()))
    stable_order = {
        i: min((F["meeting"](fixed,i,w)[0], k)
               for k, block in enumerate(profile[i]) for w in block if w != fresh)[1]
        for i in attached
    }
    slopes = sorted(m for m, b in old.values())
    for low, high in zip([None, *slopes], [*slopes, None], strict=True):
        if low is None:
            sample = high-1
        elif high is None:
            sample = low+1
        else:
            sample = Q(low+high,2)
        signs = {v: P["sign"](sample-old[v][0]) for v in attached}
        chamber = [(0,0,1)]
        if low is not None:
            chamber.append((1,0,-low))
        if high is not None:
            chamber.append((-1,0,high))
        for i in attached:
            m,b = old[i]
            slot = next(k for k, block in enumerate(profile[i]) if fresh in block)
            sense = signs[i] * (+1 if slot == stable_order[i] else -1)
            for j in profile[i][1-slot]:
                a = F["meeting"](fixed,i,j)[0]
                chamber.append((sense*a,sense,-sense*(a*m+b)))
        for groups in (profile[fresh],profile[fresh][::-1]):
            rows = chamber + [tuple(-signs[i]*signs[j]*v for v in comparison(old,i,j))
                              for i,j in product(*groups)]
            want = P["strict_witness"](rows,3)
            if want is None:
                continue
            t,b,h = want
            t,b=t/h,b/h
            bad = {y-t*x for i,j in combinations(old,2)
                   for x,y in (F["meeting"](fixed,i,j),)}
            step=Q(1,2)
            while b in bad:
                if all(P["dot"](row,(t,b+step,1))>0 for row in rows) and b+step not in bad:
                    b += step
                else:
                    step /= 2
            lines = fixed | {fresh: (t,Q(-1),b)}
            assert F["generic"](lines)
            assert F["orders_valid"](profile,lines)
            return t,b,F["literal"](profile,lines)
    return None


def key(edges, blocks):
    return tuple(map(tuple,edges)), tuple(map(tuple,blocks))


def replay():
    data = json.loads((HERE / "ringel-eight-witnesses.json").read_text())
    frozen = next(row["lines"] for row in data["0"]
                  if tuple(tuple(map(tuple,b)) for b in row["blocks"]) == PROFILE)
    fixed = {i:tuple(map(Q,p)) for i,p in zip(O,frozen,strict=True)}
    entries = json.loads((HERE / "ringel-crossed-witnesses.json").read_text())
    bank = {key(edges,blocks):lines for edges,blocks,lines in entries}
    expected = dict(profiles())
    assert len(bank)==len(entries)==len(expected)==144 and set(bank)==set(expected)
    table = RINGEL["RINGEL"]
    orders = [RINGEL["affine_orders"](t,0) for t in
              (table,table ^ RINGEL["TRIPLES"][(3,5,7)])]
    fixed_yes, actual_pairs = set(), 0
    compatible = [set(),set()]
    for k, target in expected.items():
        for j, order in enumerate(orders):
            if retained_wiring(order,target):
                compatible[j].add(k)
        profile = dict(zip((*O,NEW),target,strict=True))
        existing = insert(fixed,profile)
        if existing is not None:
            fixed_yes.add(k)
        recorded = bank[k]
        if recorded is None:
            assert existing is not None
            actual_pairs += existing[2]["literal_pairs"]
        else:
            lines = {i:(Q(m),Q(-1),Q(b)) for i,(m,b) in
                     zip((*O,NEW),recorded,strict=True)}
            assert F["generic"](lines) and F["orders_valid"](profile,lines)
            actual_pairs += F["literal"](profile,lines)["literal_pairs"]
    assert compatible[0]==compatible[1] and len(compatible[0])==88
    assert len(compatible[0]-fixed_yes)==35
    return {"total":len(expected),"real_with_old_supports_fixed":len(fixed_yes),
            "real_with_supports_free":len(expected),"retained_ringel_wirings":len(compatible[0]),
            "ringel_wirings_without_fixed_line_extension":len(compatible[0]-fixed_yes),
            "literal_pairs":actual_pairs}


if __name__=="__main__":
    print(json.dumps(replay(),sort_keys=True,indent=2))

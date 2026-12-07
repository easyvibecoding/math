"""Exact two-slice obstructions and the capacity of grouped projections."""

from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
import json


def inequalities(k,before,after):
    vectors=[]
    for kind,order in enumerate((before,after,range(k))):
        for a,b in zip(order,order[1:]):
            vector=[0]*(2*k)
            if kind in (0,2):
                vector[b]+=(-1 if kind==2 else 1)
                vector[a]-=(-1 if kind==2 else 1)
            if kind in (1,2):
                vector[k+b]+=1
                vector[k+a]-=1
            vectors.append(tuple(vector[1:k]+vector[k+1:]))
    return vectors


def reduced(row):
    divisor=gcd(*row)
    return tuple(v//divisor for v in row) if divisor else row


def strict_feasible(initial):
    rows=set(initial)
    while rows:
        if any(not any(row) for row in rows):
            return False
        fields=range(len(next(iter(rows))))
        def cost(j):
            return sum(row[j]>0 for row in rows)*sum(row[j]<0 for row in rows)
        i=min(fields,key=cost)
        positives=[row for row in rows if row[i]>0]
        negatives=[row for row in rows if row[i]<0]
        zero={row[:i]+row[i+1:] for row in rows if row[i]==0}
        rows=zero|{reduced(tuple(a[i]*b[j]-b[i]*a[j] for j in fields if j!=i))
                   for a,b in product(positives,negatives)}
    return True


def monotone(k):
    pairs=list(combinations(range(k),2))
    data={}
    for order in permutations(range(k)):
        index={v:i for i,v in enumerate(order)}
        data[order]=sum(1<<j for j,(a,b) in enumerate(pairs) if index[a]<index[b])
    return data


N=6
orders=tuple(permutations(range(N)))
base=tuple(combinations(range(N),2))
ranks=tuple({v:i for i,v in enumerate(order)} for order in orders)
inv=tuple(sum(1<<i for i,(a,b) in enumerate(base) if rank[a]<rank[b]) for rank in ranks)
future=tuple(sum(1<<j for j,b in enumerate(inv) if not a&~b) for a in inv)

def bits(x):
    while x:
        b=x&-x
        x^=b
        yield b.bit_length()-1


@lru_cache(maxsize=None)
def allowed(group):
    below,above=group
    return sum(1<<i for i,r in enumerate(ranks) if max(r[x] for x in below)<min(r[y] for y in above))


@lru_cache(maxsize=None)
def compatible(groups):
    possible=allowed(groups[0])
    stages=[possible]
    for group in groups[1:]:
        union=0
        for a in bits(possible):
            union|=future[a]
        possible=union&allowed(group)
        if not possible:
            return None
        stages.append(possible)
    path=[next(bits(possible))]
    for step in reversed(stages[:-1]):
        path.append(next(a for a in bits(step) if (future[a]>>path[-1])&1))
    return tuple(orders[i] for i in reversed(path))


@lru_cache(maxsize=None)
def layouts(k):
    def partitions(remaining,prefix):
        if not remaining:
            if len(prefix)==k:
                yield prefix
            return
        if len(prefix)>=k or len(remaining)>2*(k-len(prefix)):
            return
        for cardinality in (1,2):
            for group in combinations(sorted(remaining),cardinality):
                yield from partitions(remaining-set(group),prefix+(group,))
    return tuple(partitions(set(range(6)),()))


def try_all(k):
    trials = layouts(k)
    subgroups = {group for trial in trials for group in trial}
    tried=0
    for X in combinations(range(N),3):
        Y=sorted(set(range(N))-set(X))
        match=tuple(tuple(zip(X,word)) for word in permutations(Y))
        for U,V,W in product(match,repeat=3):
            if len(set(U+V+W))!=9 or not all(a<b for a,b in W):
                continue
            comparisons=U+tuple((b,a) for a,b in V)
            signs=tuple(int(a<b) for a,b in U+V)
            blocks={}
            for group in subgroups:
                below=tuple(sorted({comparisons[i][0] for i in group}))
                above=tuple(sorted({comparisons[i][1] for i in group}))
                if not set(below)&set(above):
                    blocks[group]=below,above
            for groups in trials:
                if not all(group in blocks for group in groups):
                    continue
                times={require:t for t,group in enumerate(groups) for require in group}
                amin=max((times[i] for i in range(3) if signs[i]),default=-1)
                amax=min((times[i] for i in range(3) if not signs[i]),default=k)
                bmin=max((times[i] for i in range(3,6) if not signs[i]),default=-1)
                bmax=min((times[i] for i in range(3,6) if signs[i]),default=k)
                if amin>amax or bmin>bmax or amin>=bmax:
                    continue
                tried+=1
                constraints=tuple(blocks[g] for g in groups)
                if answer:=compatible(constraints):
                    return {"X":X,"Y":Y,"u":U,"v":V,"slope":W,"requirements":groups,
                            "blocks":constraints,"full_height_orders":answer,
                            "a":[amin,amax],"b":[bmin,bmax],"trial":tried}
    return {"no_witness":tried}

def replay():
    counts = {}
    for k in range(1,6):
        data = monotone(k)
        tested = 0
        for a,ai in data.items():
            for b,bi in data.items():
                if ai&~bi:
                    continue
                assert strict_feasible(inequalities(k,a,b))
                tested += 1
        counts[k] = tested
    assert tuple(counts.values()) == (1,3,17,151,1899)
    case = try_all(6)
    first,last = case["full_height_orders"][0],case["full_height_orders"][-1]
    data = monotone(6)
    assert not data[first]&~data[last]
    assert not strict_feasible(inequalities(6,first,last))
    U,V,W = case["u"],case["v"],case["slope"]
    assert all(sorted(a for a,_ in row)==list(case["X"]) and
               sorted(b for _,b in row)==list(case["Y"]) for row in (U,V,W))
    def before(order,a,b):
        return order.index(a)<order.index(b)
    assert all(before(first,a,b) for a,b in U)
    assert all(before(last,b,a) for a,b in V)
    assert all(a<b for a,b in W)
    tested = {k:try_all(k)["no_witness"] for k in (3,4,5)}
    assert tuple(tested.values()) == (44,1198,2416)
    return {"all_small_snapshot_pairs":counts,
            "unit_matching_certificates_without_grouping":tested,
            "six_probe_counterexample":case}


if __name__ == "__main__":
    print(json.dumps(replay(),sort_keys=True,indent=2))

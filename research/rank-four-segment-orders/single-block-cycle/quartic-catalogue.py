"""Verify rational realizations of every single-cycle quartic profile through nine supports."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path
import gzip
import json

HERE = Path(__file__).resolve().parent


def carrier(code, count):
    assert ord(code[0])-63 == count and all(63 <= ord(c) <= 126 for c in code)
    pairs = tuple((i,j) for j in range(count) for i in range(j))
    raw = ''.join(f'{ord(c)-63:06b}' for c in code[1:])
    assert len(raw) == 6*((len(pairs)+5)//6) and '1' not in raw[len(pairs):]
    rows = [set() for _ in range(count)]
    for (i,j), value in zip(pairs,raw):
        if value == '1':
            rows[i].add(j)
            rows[j].add(i)
    assert all(len(row)==4 for row in rows)
    return rows


def isomorphisms(source, target):
    count = len(source)
    order = []
    remaining = set(range(count))
    while remaining:
        selected = max(remaining,key=lambda v:(len(source[v].intersection(order)),-v))
        order.append(selected)
        remaining.remove(selected)

    def search(p, unused):
        if not unused:
            yield tuple(p[i] for i in range(count))
            return
        v = order[len(p)]
        for w in sorted(unused):
            if all((i in source[v]) == (j in target[w]) for i,j in p.items()):
                yield from search(p | {v:w}, unused-{w})

    return search({},set(range(count)))


@cache
def degree_count(degrees):
    """Count labeled graphs with the given sorted degree vector."""
    if not any(degrees):
        return 1
    if sum(degrees)%2 or degrees[-1]>=len(degrees):
        return 0
    chosen, counts = degrees[-1], Counter(degrees[:-1])
    kinds = [d for d in sorted(counts) if d>0]
    out = 0
    for selections in product(*(range(min(counts[d],chosen)+1) for d in kinds)):
        if sum(selections)!=chosen:
            continue
        new = counts.copy()
        for d,k in zip(kinds,selections,strict=True):
            new[d]-=k
            new[d-1]+=k
        assignments = prod(comb(counts[d],k) for d,k in zip(kinds,selections,strict=True))
        out += assignments*degree_count(tuple(sorted(new.elements())))
    return out


def splits(neighbor):
    data = sorted(neighbor)
    return tuple(((data[0],v),tuple(x for x in data if x not in (data[0],v)))
                 for v in data[1:])


def block_cycle(profile):
    occurrence = {(v,w):2*v+i for v,row in enumerate(profile)
                  for i,block in enumerate(row) for w in block}
    neighbors = [[] for _ in range(2*len(profile))]
    for (v,w), position in occurrence.items():
        neighbors[position].append(occurrence[w,v])
    old,new,visited = 0,neighbors[0][0],1
    while new:
        a,b = neighbors[new]
        old,new = new, a if a!=old else b
        visited += 1
    return visited==len(neighbors)


def decimal_digits(n,i):
    """Base-three local split choices in support order."""
    out = []
    for _ in range(n):
        i,k = divmod(i,3)
        out.append(k)
    assert i==0
    return out


def split_profile(options,index):
    return tuple(row[k] for row,k in zip(options,decimal_digits(len(options),index),strict=True))


def image_table(options, perm):
    values = []
    for v,row in enumerate(options):
        mapped = []
        for blocks in row:
            profile = tuple(sorted(tuple(sorted(perm[i] for i in part)) for part in blocks))
            digit = options[perm[v]].index(profile)
            mapped.append(3**perm[v]*digit)
        values.append(mapped)
    return values


def exact_lines(profile, coefficients):
    n = len(profile)
    slopes, intercepts = coefficients[:n],coefficients[n:]
    assert len(set(slopes))==len(intercepts)==n
    for i,j,k in combinations(range(n),3):
        # Nonconcurrence, with pairwise nonparallel lines.
        assert ((intercepts[j]-intercepts[i])*(slopes[i]-slopes[k]) !=
                (intercepts[k]-intercepts[i])*(slopes[i]-slopes[j]))
    def location(v,w):
        a,b = intercepts[w]-intercepts[v],slopes[v]-slopes[w]
        return (a,b) if b>0 else (-a,-b)
    for v,(A,B) in enumerate(profile):
        a,b = map(lambda block: [location(v,w) for w in block], (A,B))
        directions = {x*q-y*p>0 for (x,p),(y,q) in product(a,b)}
        assert len(directions)==1


def verify_carrier(graph, archives, count):
    choices = list(map(splits,graph))
    group = tuple(isomorphisms(graph,graph))
    maps = [image_table(choices,p) for p in group]
    expected = {i for i in range(3**count) if block_cycle(split_profile(choices,i))}
    actual = set()
    for i,*row in archives:
        assert i in expected and i not in actual and len(row)==2*count
        profile = split_profile(choices,i)
        exact_lines(profile,row)
        digits = decimal_digits(count,i)
        actual.update(sum(line[k] for line,k in zip(mapping,digits,strict=True))
                      for mapping in maps)
    assert actual == expected
    return {"automorphisms":len(group), "single_cycle_profiles":len(expected),
            "rational_orbit_witnesses":len(archives)}


def main():
    with gzip.open(HERE/"quartic-witnesses.json.gz","rt") as source:
        catalogue = json.load(source)
    assert set(catalogue)==set(map(str,range(5,10)))
    out = {}
    for key,records in sorted(catalogue.items()):
        count = int(key)
        expected_labelled = degree_count((4,)*count)
        graphs = []
        certified = []
        for code, witnesses in records:
            G = carrier(code,count)
            assert all(next(isomorphisms(G,H),None) is None for H in graphs)
            graphs.append(G)
            certified.append(verify_carrier(G,witnesses,count))
        labelled = sum(factorial(count)//r["automorphisms"] for r in certified)
        assert labelled == expected_labelled
        out[key] = {"carrier_types":len(graphs),"labelled_carriers":labelled,
                    **{name:sum(r[name] for r in certified)
                       for name in ("single_cycle_profiles","rational_orbit_witnesses")}}
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()

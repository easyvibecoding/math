"""Generate and independently check exact four- and five-support port types."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
import json
from pathlib import Path
from random import Random
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent))
ORDERS = runpy.run_path(str(ROOT / "five_lines.py"))
RAYS = runpy.run_path(str(HERE.parent / "ray-glue-replay.py"))
CERTIFICATES = HERE / "port-certificates.json"
CONVEX = {
    ("convex", 0, 1, 2, 3), ("convex", 0, 1, 3, 2), ("convex", 0, 2, 1, 3),
}
INTERIOR = {("interior", i) for i in range(4)}
SCALES = (Q(1,10000), Q(1,200), Q(1,15), Q(1,3), Q(1), Q(3), Q(15), Q(100), Q(10000))


def adjacency(n):
    missing = set() if n == 4 else {(0,1),(2,3)}
    return tuple(tuple(w for w in range(n)
                       if w != v and tuple(sorted((v,w))) not in missing)
                 for v in range(n))


def filtered_orders(order, n):
    return [tuple(w for w in row if w in adj)
            for row,adj in zip(order,adjacency(n),strict=True)]


def hub(order):
    part = ORDERS["split"](order[:2],order[2:])
    return part[0][1]


def actual_key(orders, slopes, offsets, positions):
    n = len(slopes)
    inner = filtered_orders(orders,n)
    key = []
    for v,x in enumerate(positions):
        checked = [(Q(offsets[w]-offsets[v],slopes[v]-slopes[w]),w)
                   for w in inner[v]]
        assert all(slopes[v]*x+offsets[v] != slopes[w]*x+offsets[w]
                   for w in range(n) if w != v), "a port coincides with an old line"
        ordered = [w for _,w in sorted(checked + [(x,-1)])]
        key.append(ordered[ordered.index(-1)^1])
    if n == 5:
        key.append(hub(inner[4]))
    return "".join(map(str,key))


def point_type(slopes, offsets, positions):
    points = tuple((x,slopes[v]*x+offsets[v]) for v,x in enumerate(positions))
    return RAYS["point_type"](points)


def expected_keys(n):
    return {"".join(map(str,p)) for p in product(
        *adjacency(n)[:4], *((1,2,3),) if n == 5 else ()
    )}


def no_corner(key):
    mate = [int(k) for k in key[:4]]
    return all(mate[mate[v]] != v for v in range(4))


def check(data):
    assert set(data) == {"4","5"}
    result = {}
    for n in (4,5):
        rows = data[str(n)]
        assert set(rows) == expected_keys(n)
        total = 0
        counts = Counter()
        exceptional_pairs = []
        for key, records in sorted(rows.items()):
            found = set()
            for claimed,slopes,offsets,coordinates in records:
                assert len(slopes) == len(offsets) == n and len(set(slopes)) == n
                positions = tuple(map(Q,coordinates))
                assert len(positions) == 4
                orders = ORDERS["line_orders"](slopes,offsets)
                assert orders is not None, "input lines are not generic"
                assert actual_key(orders,slopes,offsets,positions) == key
                exact = point_type(slopes,offsets,positions)
                assert exact == tuple(claimed) and exact not in found
                found.add(exact)
            assert len(found & CONVEX) >= 2
            assert CONVEX <= found or INTERIOR <= found
            if n == 5 or no_corner(key):
                assert INTERIOR <= found
            if n == 4:
                have_interior = {kind[1] for kind in found & INTERIOR}
                for a,b in ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3)):
                    if not ({a,b} & have_interior):
                        u,v = sorted(set(range(4))-{a,b})
                        assert key[u] == str(v) and key[v] == str(u)
                        exceptional_pairs.append([key,[a,b],[u,v]])
            counts[len(found)] += 1
            total += len(found)
        result[str(n)] = {"profiles":len(rows),"witnessed_types":total,
                          "types_per_profile":dict(sorted(counts.items())),
                          "same_pair_needs_corner":exceptional_pairs}
    return result


def generate():
    result = {}
    for n in (4,5):
        catalogue = ORDERS["labelled_catalogue"](ORDERS["rational_catalogue"](n))
        candidates = defaultdict(list)
        for order,(slopes,offsets) in catalogue.items():
            inner = filtered_orders(order,n)
            internal = (hub(inner[4]),) if n == 5 else ()
            coordinates = [
                [Q(offsets[w]-offsets[v],slopes[v]-slopes[w]) for w in row]
                for v,row in enumerate(inner[:4])
            ]
            midpoints = [row[1] for row in coordinates]
            for signs in product((-1,1),repeat=4):
                singles = tuple(row[0 if s<0 else 2] for row,s in zip(inner,signs))
                steps = [row[0 if s<0 else 2]-row[1] for row,s in zip(coordinates,signs)]
                key = "".join(map(str,singles+internal))
                candidates[key].append((slopes,offsets,midpoints,steps))
        rng = Random(91488)
        result[str(n)] = {}
        for key,options in candidates.items():
            successes = {}
            for _ in range(1500):
                slopes, offsets, midpoints, steps = rng.choice(options)
                positions = [a+step*rng.choice(SCALES) for a,step in zip(midpoints,steps,strict=True)]
                if any(slopes[v]*x+offsets[v] == slopes[w]*x+offsets[w]
                       for v,x in enumerate(positions) for w in range(n) if w!=v):
                    continue
                kind = point_type(slopes,offsets,positions)
                if kind is not None:
                    successes.setdefault(kind,(slopes,offsets,list(map(str,positions))))
                if len(successes) == 7:
                    break
            result[str(n)][key] = [(kind,*v) for kind,v in sorted(successes.items())]
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", type=Path, help="write a new certificate to this path")
    args = parser.parse_args()
    data = generate() if args.generate else json.loads(CERTIFICATES.read_text())
    report = check(data)
    if args.generate:
        args.generate.write_text(json.dumps(data,sort_keys=True,separators=(",",":"))+"\n")
    print(json.dumps(report,sort_keys=True,indent=2))

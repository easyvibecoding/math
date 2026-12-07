#!/usr/bin/env python3
"""Reconstruct the small split-planar cores and verify integer line witnesses."""

import argparse
from collections import defaultdict
from fractions import Fraction
import gzip
from itertools import combinations, product
import json
from pathlib import Path
import random
import runpy
import subprocess
import sys
from types import SimpleNamespace

import networkx as nx

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[1]
PLANAR = runpy.run_path(str(
    RESEARCH / "value-ranked-extensions-2026-12-03/segments/check.py"))
ORDERS = runpy.run_path(str(HERE.parent / "five_lines.py"))


def graph6(graph):
    return nx.to_graph6_bytes(graph, header=False).decode("ascii").strip()


def connected_cores(order):
    """Catalogue up to seven and augment by one vertex for eight."""
    atlas = nx.graph_atlas_g()
    if order <= 7:
        return [g for g in atlas if len(g) == order and nx.is_connected(g)
                and all(3 <= d <= 4 for _, d in g.degree)]
    buckets = defaultdict(list)
    for base in atlas:
        if len(base) != 7 or any(d < 2 or d > 4 for _, d in base.degree):
            continue
        mandatory = [v for v, d in base.degree if d == 2]
        optional = [v for v, d in base.degree if d == 3]
        for new_degree in (3, 4):
            if len(mandatory) > new_degree:
                continue
            for extras in combinations(optional, new_degree - len(mandatory)):
                graph = base.copy()
                graph.add_edges_from((7, v) for v in (*mandatory, *extras))
                if not nx.is_connected(graph):
                    continue
                key = tuple(sorted(
                    (graph.degree[v], tuple(sorted(graph.degree[u] for u in graph[v])))
                    for v in graph))
                bucket = buckets[key]
                if not any(nx.is_isomorphic(graph, prior) for prior in bucket):
                    bucket.append(graph)
    return [g for bucket in buckets.values() for g in bucket]


def regular_nine():
    candidates = []
    for base in connected_cores(8):
        low = [v for v, d in base.degree if d == 3]
        if len(low) != 4:
            continue
        graph = base.copy()
        graph.add_edges_from((8, v) for v in low)
        if not any(nx.is_isomorphic(graph, prior) for prior in candidates):
            candidates.append(graph)
    return candidates


def blocks(neighbours, index):
    if len(neighbours) == 3:
        first = (neighbours[index],)
    else:
        first = (neighbours[0], neighbours[index + 1])
    return first, tuple(v for v in neighbours if v not in first)


def split_graph(rows, request):
    graph = nx.Graph()
    graph.add_edges_from((2 * i, 2 * i + 1) for i in range(len(rows)))
    ends = {(v, w): 2 * v + side for v, (ns, part) in
            enumerate(zip(rows, request))
            for side, block in enumerate(blocks(ns, part)) for w in block}
    graph.add_edges_from((ends[v, w], ends[w, v])
                         for v, ns in enumerate(rows) for w in ns if v < w)
    return graph


def specifications(order, check_directly=False):
    carriers = regular_nine() if order == 9 else connected_cores(order)
    targets = {}
    for graph in sorted(carriers, key=graph6):
        planar, embedding = nx.check_planarity(graph)
        if not planar:
            continue  # the carrier is a contraction of the split graph
        key = graph6(graph)
        rows = tuple(tuple(sorted(graph[v])) for v in range(order))
        if order == 9:
            # A 3-connected planar graph has one rotation up to reversal.
            if any(not nx.is_connected(graph.subgraph(set(graph) - set(pair)))
                   for pair in combinations(graph, 2)):
                raise ValueError(f"Cannot use Whitney's theorem for {key}.")
            split_choices = []
            for v, ns in enumerate(rows):
                rot = tuple(embedding.neighbors_cw_order(v))
                split_choices.append(tuple(PLANAR["partition_index"](row, ns)
                                           for row in (rot, rot[1:] + rot[:1])))
            planars = set(product(*split_choices))
        else:
            data = SimpleNamespace(graph=rows, slots=tuple(range(order)))
            planars = PLANAR["planar_partitions"](data)
        if check_directly:
            direct = {req for req in product(range(3), repeat=order)
                      if nx.check_planarity(split_graph(rows, req))[0]}
            if planars != direct:
                raise ValueError(f"Planarity methods disagree for {key}.")
        targets[key] = rows, planars
    return carriers, targets


def allowed_orders(rows, order):
    choices = []
    for ns, row in zip(rows, order):
        projected = tuple(v for v in row if v in ns)
        index = PLANAR["partition_index"](projected, ns)
        choices.append((index,) if len(ns) == 4 else
                       tuple(i for i in range(3) if i != index))
    return product(*choices)


def generate(targets, order, trials):
    """Search only for exact witnesses. The remaining set is unresolved."""
    rng = random.Random(784010 + order)
    pending = {key: set(reqs) for key, (_, reqs) in targets.items()}
    witnesses = {key: {} for key in pending}
    seen = set()
    arrangements = []
    for trial in range(trials):
        if not pending:
            break
        slopes = rng.sample(range(-55, 56), order)
        intercepts = [rng.randint(-150, 150) for _ in range(order)]
        permutation = ORDERS["line_orders"](slopes, intercepts)
        if permutation is None or permutation in seen:
            continue
        seen.add(permutation)
        index = len(arrangements)
        useful = False
        complete = []
        for key, remaining in pending.items():
            rows = targets[key][0]
            for request in allowed_orders(rows, permutation):
                if request in remaining:
                    useful = True
                    remaining.remove(request)
                    witnesses[key]["".join(map(str, request))] = index
            if not remaining:
                complete.append(key)
        for key in complete:
            del pending[key]
        if useful:
            arrangements.append([slopes, intercepts])
        if (trial + 1) % 20000 == 0 and pending:
            print(f"{order} lines, {trial + 1} trials, "
                  f"{sum(map(len, pending.values()))} unresolved", file=sys.stderr, flush=True)

    # A relabelling of a certified layout is an exact layout on the same carrier.
    for key, remaining in pending.items():
        graph = nx.from_graph6_bytes(key.encode("ascii"))
        graph_matcher = nx.algorithms.isomorphism.GraphMatcher(graph, graph)
        maps = [tuple(mapping[v] for v in range(order))
                for mapping in graph_matcher.isomorphisms_iter()]
        relabel = PLANAR["Cases"].relabel_request
        case = SimpleNamespace(graph=targets[key][0], slots=tuple(range(order)))
        for request in sorted(remaining):
            target = "".join(map(str, request))
            for mapping in maps:
                moved = "".join(map(str, relabel(case, request, mapping)))
                if moved in witnesses[key]:
                    lines = arrangements[witnesses[key][moved]]
                    witnesses[key][target] = len(arrangements)
                    arrangements.append([[row[v] for v in mapping] for row in lines])
                    print(f"{key}: {target} from {moved} via {mapping}", file=sys.stderr)
                    break
    return {"arrangements": arrangements, "witnesses": witnesses}


def intersections(lines, order):
    slopes, intercepts = lines
    if (len(slopes) != order or len(intercepts) != order or len(set(slopes)) != order
            or any(type(coef) is not int for coef in (*slopes, *intercepts))):
        raise ValueError("Expected distinct integer slopes and integer intercepts.")
    values = [[None] * order for _ in range(order)]
    for i, j in combinations(range(order), 2):
        x = Fraction(intercepts[j] - intercepts[i], slopes[i] - slopes[j])
        values[i][j] = values[j][i] = x
    if any(len(set(row)) != order for row in values):
        raise ValueError("Concurrent support lines.")
    return values


def verify_witnesses(targets, certificate, order, require_complete):
    data = [intersections(lines, order) for lines in certificate["arrangements"]]
    if certificate["witnesses"].keys() != targets.keys():
        raise ValueError("Wrong set of carrier certificates.")
    summary = {}
    for key, (rows, required) in targets.items():
        witnessed = set()
        for pattern, index in certificate["witnesses"][key].items():
            request = tuple(map(int, pattern))
            if request not in required or type(index) is not int or not 0 <= index < len(data):
                raise ValueError(f"Unexpected pattern or witness index for {key}.")
            for v, (ns, digit) in enumerate(zip(rows, request)):
                left, right = blocks(ns, digit)
                a = [data[index][v][u] for u in left]
                b = [data[index][v][u] for u in right]
                if not (max(a) < min(b) or max(b) < min(a)):
                    raise ValueError(f"Interleaved blocks in {key}, {pattern}, on line {v}.")
            witnessed.add(request)
        unresolved = sorted("".join(map(str, req)) for req in required - witnessed)
        if require_complete and unresolved:
            raise ValueError(f"Missing {len(unresolved)} planarity cases for {key}.")
        summary[key] = {"edges": sum(map(len, rows)) // 2,
                        "split_planar": len(required), "witnessed": len(witnessed),
                        "unresolved": unresolved}
    return summary


def geng_crosscheck(path, order, carriers):
    min_degree = "-d4" if order == 9 else "-d3"
    rows = subprocess.check_output([str(path), "-cq", min_degree, "-D4", str(order)]).splitlines()
    comparison = [nx.from_graph6_bytes(row) for row in rows]
    if len(comparison) != len(carriers):
        raise ValueError("Atlas-augmentation and geng carrier counts differ.")
    for graph in carriers:
        matches = [i for i, other in enumerate(comparison) if nx.is_isomorphic(graph, other)]
        if len(matches) != 1:
            raise ValueError("Failed to match a unique remaining geng carrier.")
        comparison.pop(matches[0])


def read_certificate(path):
    def unique_dict(items):
        result = dict(items)
        if len(result) != len(items):
            raise ValueError("Repeated key in the certificate.")
        return result

    encoded = path.read_bytes()
    if path.suffix == ".gz":
        encoded = gzip.decompress(encoded)
    return json.loads(encoded, object_pairs_hook=unique_dict)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, choices=(7, 8, 9),
                        help="At order 9, restrict to connected 4-regular carriers.")
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--generate", type=int, metavar="TRIALS")
    parser.add_argument("--allow-unresolved", action="store_true")
    parser.add_argument("--direct-planarity", action="store_true")
    parser.add_argument("--geng", type=Path)
    args = parser.parse_args()
    carriers, targets = specifications(args.order, args.direct_planarity)
    if args.geng:
        geng_crosscheck(args.geng.resolve(), args.order, carriers)
    if args.generate is not None:
        certificate = generate(targets, args.order, args.generate)
        encoded = (json.dumps(certificate, sort_keys=True, separators=(",", ":")) + "\n").encode()
        if args.certificate.suffix == ".gz":
            encoded = gzip.compress(encoded, mtime=0)
        args.certificate.write_bytes(encoded)
    else:
        certificate = read_certificate(args.certificate)
    summary = verify_witnesses(targets, certificate, args.order, not args.allow_unresolved)
    carrier_class = "4-regular" if args.order == 9 else "minimum degree 3, maximum degree 4"
    print(json.dumps({"order": args.order, "carrier_class": carrier_class,
                      "connected_cores": len(carriers),
                      "planar_cores": len(targets),
                      "split_planar": sum(row["split_planar"] for row in summary.values()),
                      "witnessed": sum(row["witnessed"] for row in summary.values()),
                      "arrangements": len(certificate["arrangements"]),
                      "carriers": summary}, indent=2))


if __name__ == "__main__":
    main()

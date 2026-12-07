"""Check that all degree-four block prescriptions admitted by Ringel are stretchable."""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PARITY = runpy.run_path(str(HERE / "parity-replay.py"))
GEOMETRY = runpy.run_path(str(HERE / "replay.py"))["GEOMETRY"]
SUPPORT_LABELS = tuple(range(9))
TRIPLES = {t: 1 << i for i, t in enumerate(combinations(SUPPORT_LABELS, 3))}
FULL_TABLE = (1 << len(TRIPLES)) - 1
CLAUSES = tuple(clause for _, clause in PARITY["equations"]([()] * 8)[1])

# Carroll's Ringel example, with label 0 at infinity and all 0ij positive.
NEGATIVE_BASES = (
    (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,2,8),
    (1,5,6), (1,5,8), (1,7,8), (2,7,8), (3,5,6),
    (3,5,8), (3,7,8), (4,5,6), (4,5,7), (4,5,8),
    (4,6,7), (4,6,8), (4,7,8), (5,7,8), (6,7,8),
)
RINGEL = sum(TRIPLES[t] for t in NEGATIVE_BASES)
RADIUS = 3

FROZEN_PAIR_PROFILE = (
    ((3,8),(5,7)), ((3,5),(6,7)), ((1,2),(4,6)), ((3,7),(5,6)),
    ((1,4),(2,8)), ((2,3),(4,8)), ((1,8),(2,4)), ((1,6),(5,7)),
)


def sign_bit(table, labels):
    bit = bool(table & TRIPLES[tuple(sorted(labels))])
    return bit ^ (sum(a > b for a, b in combinations(labels, 2)) % 2)


def flip_options(table):
    """Bits whose single change preserves every three-term condition."""
    result = FULL_TABLE
    for (left, c), (right, d) in CLAUSES:
        a = ((table & left).bit_count() % 2) ^ c
        b = ((table & right).bit_count() % 2) ^ d
        if not (a or b):
            raise ValueError("the input is not a uniform chirotope")
        # A flip is forbidden when it changes the two current bits to zero.
        forbidden = (left if a else FULL_TABLE ^ left) & (right if b else FULL_TABLE ^ right)
        result &= ~forbidden
    return result


def catalogued_repairs():
    layers = [{RINGEL}]
    seen = set(layers[0])
    expected_count = flip_options(RINGEL).bit_count()
    assert expected_count == 10
    for _ in range(RADIUS):
        next_layer = set()
        for table in layers[-1]:
            changes = flip_options(table)
            next_layer.update(table ^ bit for bit in TRIPLES.values() if changes & bit)
        next_layer -= seen
        seen |= next_layer
        layers.append(next_layer)
    # The flip count is invariant under reorientation and relabeling.
    repairs = sorted(t for t in seen if flip_options(t).bit_count() != expected_count)
    return tuple(map(len, layers)), repairs


def affine_orders(table, infinity):
    orders = {}
    for center in SUPPORT_LABELS:
        if center == infinity:
            continue
        neighbors = [a for a in SUPPORT_LABELS if a not in (infinity, center)]
        rank = dict.fromkeys(neighbors, 0)
        for a, b in combinations(neighbors, 2):
            reversed_pair = (sign_bit(table, (center,a,b))
                             ^ sign_bit(table, (infinity,center,a))
                             ^ sign_bit(table, (infinity,center,b)))
            rank[a if reversed_pair else b] += 1
        assert set(rank.values()) == set(range(len(neighbors)))
        orders[center] = tuple(sorted(neighbors, key=rank.__getitem__))
    return orders


def separates(order, blocks):
    if len(blocks) < 2:
        return True
    a, b = blocks
    positions = {x: k for k, x in enumerate(order)}
    return (max(positions[x] for x in a) < min(positions[x] for x in b)
            or max(positions[x] for x in b) < min(positions[x] for x in a))


def local_options(order):
    """Strengthen every unconstrained row of marked degree three or four."""
    rows = [()]
    for degree in range(1, 5):
        for neighbors in combinations(order, degree):
            if degree <= 2:
                rows.append((tuple(sorted(neighbors)),))
            else:
                for cut in range(degree-2, 3):
                    rows.append(tuple(sorted((tuple(sorted(neighbors[:cut])),
                                              tuple(sorted(neighbors[cut:]))))))
    assert len(rows) == len(set(rows)) == 134
    return rows


def neighbors(blocks):
    return frozenset(a for block in blocks for a in block)


def remaining_profiles(options, repair_orders):
    """Enumerate reciprocal profiles that reject every catalogued repair."""
    vertices = tuple(options)
    edges = tuple(combinations(vertices, 2))
    choices = {v: (1 << len(rows))-1 for v, rows in options.items()}
    marks = {(v,w): sum(1 << k for k, row in enumerate(options[v]) if w in neighbors(row))
             for v in vertices for w in vertices if v != w}
    rejects = [{v: sum(1 << k for k, row in enumerate(options[v])
                       if not separates(orders[v], row)) for v in vertices}
               for orders in repair_orders]
    visited = set()
    out = set()

    def propagate(domains):
        while True:
            old = domains.copy()
            for v, w in edges:
                for a, b in ((v,w),(w,v)):
                    mark = marks[a,b]
                    if not (domains[a] & mark):
                        domains[b] &= choices[b] ^ marks[b,a]
                    if not (domains[a] & (choices[a] ^ mark)):
                        domains[b] &= marks[b,a]
                    if not domains[b]:
                        return False
            if domains == old:
                return True

    def search(domains):
        if not propagate(domains):
            return
        state = tuple(domains.values())
        if state in visited:
            return
        visited.add(state)
        best = None
        for i, per_row in enumerate(rejects):
            feasible = [(v, domains[v] & per_row[v]) for v in vertices]
            if any(keep == domains[v] for v, keep in feasible):
                continue
            feasible = [(v, keep) for v, keep in feasible if keep]
            if not feasible:
                return
            if best is None or (len(feasible), i) < best[:2]:
                best = len(feasible), i, feasible
        if best is not None:
            for v, keep in best[2]:
                search(domains | {v: keep})
            return
        for v, w in edges:
            marked = domains[v] & marks[v,w]
            unmarked = domains[v] ^ marked
            if marked and unmarked:
                for keep in (marked, unmarked):
                    search(domains | {v: keep})
                return
        local = [tuple(row for k, row in enumerate(options[v]) if domains[v] >> k & 1)
                 for v in vertices]
        out.update(product(*local))

    search(choices)
    return out


def rational_order(profile, integer_lines, infinity):
    vertices = [v for v in SUPPORT_LABELS if v != infinity]
    names = {v: chr(ord("A")+i) for i, v in enumerate(vertices)}
    slopes, intercepts = zip(*integer_lines)
    assert len(set(slopes)) == len(slopes) == len(vertices)
    projected = PARITY["ORDERS"]["line_orders"](slopes, intercepts)
    assert projected is not None
    orders = {v: tuple(vertices[i] for i in projected[j]) for j, v in enumerate(vertices)}
    assert all(separates(orders[v], row) for v, row in zip(vertices, profile, strict=True))

    # Decode the carrier to literal point and segment incidences.
    lines = {names[v]: (m,-1,b) for v, (m,b) in zip(vertices, integer_lines, strict=True)}
    side = GEOMETRY["side"]
    points, rows = {}, {}
    padding = 0
    for v, blocks in zip(vertices, profile, strict=True):
        support = names[v]
        rows[support] = [tuple("".join(sorted((support,names[u]))) for u in block)
                         for block in (blocks or ((),))]
        for block in blocks:
            for u in block:
                assert v in neighbors(profile[vertices.index(u)])
                contact = "".join(sorted((support,names[u])))
                points[contact] = side.crossing(lines, support, names[u])
        if len(blocks) <= 1:
            m, _, b = lines[support]
            while len(rows[support][0]) < 2:
                for x in range(20):
                    p = (Fraction(x), Fraction(m*x+b))
                    if p not in points.values() and all(
                        side.dot(line, p) for name, line in lines.items() if name != support
                    ):
                        break
                else:
                    raise ValueError("could not pad a free support")
                label = "private-" + support + str(len(rows[support][0]))
                points[label] = p
                rows[support][0] += (label,)
                padding += 1
    points = side.add_gap_points(rows, lines, points)
    rank = max(len(block) + (2 if len(parts) == 2 else 0)
               for parts in rows.values() for block in parts)
    counts = (len(points), sum(map(len, rows.values())), rank, padding)
    assert rank <= 4
    GEOMETRY["record_geometry"](rows, points, lines, counts)
    return orders, counts[0] * counts[1]


def coverage_cnf(options, all_orders, destination):
    """Independent CNF with reciprocal marks as shared Boolean variables."""
    edges = {edge: i for i, edge in enumerate(combinations(options, 2), 1)}
    width = len(edges)
    clauses = []
    flags = {}
    for v, rows in options.items():
        selected = []
        same_neighbors = {}
        for k, row in enumerate(rows):
            width += 1
            flags[v,k] = width
            selected.append(width)
            adjacent = neighbors(row)
            for w in options:
                if w != v:
                    e = edges[tuple(sorted((v,w)))]
                    clauses.append([-width, e if w in adjacent else -e])
            same_neighbors.setdefault(adjacent, []).append(width)
        clauses.append(selected)
        for variables in same_neighbors.values():
            clauses.extend([-a,-b] for a, b in combinations(variables, 2))
    for orders in all_orders:
        clauses.append([flags[v,k] for v, rows in options.items() for k, row in enumerate(rows)
                        if not separates(orders[v], row)])
    header = f"p cnf {width} {len(clauses)}\n"
    destination.write_text(header + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))


def trapped_pair(rational_keys):
    infinity = 0
    vertices = tuple(range(1, 9))
    flip = (3,5,7)
    other = RINGEL ^ TRIPLES[flip]
    permutation = (2,8,1,7,0,3,4,5,6)
    reoriented = {1,3,4}
    for a,b,c in TRIPLES:
        parity = sum(v in reoriented for v in (a,b,c)) % 2
        assert sign_bit(RINGEL, (a,b,c)) == (
            sign_bit(other, (permutation[a],permutation[b],permutation[c])) ^ parity
        )
    for table in (RINGEL, other):
        choices = flip_options(table)
        allowed = []
        for triple, bit in TRIPLES.items():
            if choices & bit:
                after = affine_orders(table ^ bit, infinity)
                if all(separates(after[v], row) for v, row in zip(vertices, FROZEN_PAIR_PROFILE)):
                    allowed.append(triple)
        here = affine_orders(table, infinity)
        assert all(separates(here[v], row) for v, row in zip(vertices, FROZEN_PAIR_PROFILE))
        assert allowed == [flip]
    assert FROZEN_PAIR_PROFILE in rational_keys
    return {"chart": infinity, "sole_allowed_flip": flip, "component_size": 2,
            "profile": FROZEN_PAIR_PROFILE, "permutation": permutation,
            "reoriented": sorted(reoriented)}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--dimacs-dir", type=Path, help="also write nine coverage formulas")
    args = cli.parse_args()
    if args.dimacs_dir:
        args.dimacs_dir.mkdir(parents=True, exist_ok=True)
    data = json.loads((HERE / "ringel-eight-witnesses.json").read_text())
    layer_sizes, repairs = catalogued_repairs()
    results = {"chirotope_layers": layer_sizes, "stretchable_repairs": len(repairs), "charts": {}}
    assert layer_sizes == (1,10,66,315) and len(repairs) == 366
    for infinity in SUPPORT_LABELS:
        rows = affine_orders(RINGEL, infinity)
        alternatives = [affine_orders(t, infinity) for t in repairs]
        options = {v: local_options(row) for v, row in rows.items()}
        expected = remaining_profiles(options, alternatives)
        rational = {}
        checked = 0
        for entry in data[str(infinity)]:
            profile = tuple(tuple(map(tuple, row)) for row in entry["blocks"])
            assert profile not in rational
            rational[profile], checks = rational_order(profile, entry["lines"], infinity)
            checked += checks
        assert expected == set(rational), f"incomplete rational witnesses for chart {infinity}"
        results["charts"][infinity] = {"rational_cases": len(rational), "literal_checks": checked}
        if args.dimacs_dir:
            coverage_cnf(options, [*alternatives, *rational.values()],
                         args.dimacs_dir / f"chart-{infinity}.cnf")
        if infinity == 0:
            results["two_table_component"] = trapped_pair(rational)
    assert sum(case["rational_cases"] for case in results["charts"].values()) == 111
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

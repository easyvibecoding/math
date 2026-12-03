"""Exact marked-intersection order classifications for four and five lines."""

import json
from fractions import Fraction
from itertools import combinations, permutations, product


def wiring_orders(n):
    """Sweep all adjacent-crossing sequences with a fixed initial order."""
    wires = list(range(n))
    order = [[] for _ in wires]
    complete_orders = set()
    sweeps = 0

    def visit():
        nonlocal sweeps
        if all(a > b for a, b in zip(wires, wires[1:])):
            complete_orders.add(tuple(map(tuple, order)))
            sweeps += 1
            return
        for i, (a, b) in enumerate(zip(wires, wires[1:])):
            if a < b:
                wires[i], wires[i + 1] = b, a
                order[a].append(b)
                order[b].append(a)
                visit()
                order[b].pop()
                order[a].pop()
                wires[i], wires[i + 1] = a, b

    visit()
    return complete_orders, sweeps


def line_orders(slopes, intercepts):
    n = len(slopes)
    rows = [[] for _ in range(n)]
    for i, j in combinations(range(n), 2):
        x = Fraction(intercepts[j] - intercepts[i], slopes[i] - slopes[j])
        rows[i].append((x, j))
        rows[j].append((x, i))
    if any(len({x for x, _ in row}) != n - 1 for row in rows):
        return None
    return tuple(tuple(j for _, j in sorted(row)) for row in rows)


def rational_catalogue(n):
    slopes = tuple(range(n))
    candidates = [(slopes, (0, *v, 0)) for v in product(range(-8, 9), repeat=n - 2)]
    if n == 5:
        candidates.extend(
            ((0, 1, 2, 3, 5), intercepts)
            for intercepts in [(0, -4, -10, -1, 0), (0, -1, -10, -6, 0),
                               (0, 1, 7, 4, 0), (0, 3, 7, 1, 0)]
        )
    witnesses = {}
    for slopes, intercepts in candidates:
        order = line_orders(slopes, intercepts)
        if order is not None:
            witnesses.setdefault(order, (slopes, intercepts))
    return witnesses


def relabel(values, mapping):
    result = [None] * len(values)
    for i, j in enumerate(mapping):
        result[j] = values[i]
    return tuple(result)


def labelled_catalogue(fixed):
    n = len(next(iter(fixed)))
    result = {}
    for order, data in fixed.items():
        for mapping in permutations(range(n)):
            moved = relabel(tuple(tuple(mapping[j] for j in row) for row in order), mapping)
            result.setdefault(moved, tuple(relabel(row, mapping) for row in data))
    return result


def split(a, b):
    return tuple(sorted((tuple(sorted(a)), tuple(sorted(b)))))


def all_splits(neighbours):
    return {split(row[:2], row[2:]) for row in permutations(neighbours)}


def ordered_split(row, blocks):
    a, b = map(set, blocks)
    boundary = len(a)
    return set(row[:boundary]) == a or set(row[len(b):]) == a


def verify():
    records = {}
    labelled = {}
    for n in (4, 5):
        admissible, count = wiring_orders(n)
        fixed = rational_catalogue(n)
        assert admissible == set(fixed)
        labelled[n] = labelled_catalogue(fixed)
        records[n] = {
            "wiring_sweeps": count,
            "orders_at_fixed_initial_order": len(admissible),
            "exact_rational_witnesses": len(fixed),
        }
    forbidden_middle_options = [tuple(j for j in range(4) if j != i) for i in range(4)]
    for forbidden in product(*forbidden_middle_options):
        assert any(all(row[1] != j for row, j in zip(order, forbidden))
                   for order in labelled[4])
    records[4]["feasible_singleton_choices"] = 3 ** 4

    neighbours = [tuple(j for j in range(5) if j != i) for i in range(5)]
    candidates = set(product(*(all_splits(row) for row in neighbours)))
    feasible = {tuple(split(row[:2], row[2:]) for row in order) for order in labelled[5]}
    assert len(candidates) == 243 and len(feasible) == 147 and feasible <= candidates
    cycle = tuple(split(((i - 1) % 5, (i + 1) % 5), ((i - 2) % 5, (i + 2) % 5))
                  for i in range(5))
    assert cycle in candidates - feasible

    deletion_results = {}
    for kind in ("one_split", "one_contact"):
        deletions = [(i,) for i in range(5)] if kind == "one_split" else combinations(range(5), 2)
        for deleted in deletions:
            for order, witness in labelled[5].items():
                cuts = []
                for i, (row, blocks) in enumerate(zip(order, cycle)):
                    if kind == "one_split" and i in deleted:
                        continue
                    omit = None
                    if kind == "one_contact" and i in deleted:
                        omit = next(j for j in deleted if j != i)
                    cuts.append(ordered_split(tuple(j for j in row if j != omit),
                                             tuple(tuple(j for j in block if j != omit) for block in blocks)))
                if all(cuts):
                    assert line_orders(*witness) == order
                    deletion_results[f"{kind}:{','.join(map(str, deleted))}"] = witness
                    break
            else:
                raise AssertionError(f"missing deletion witness: {kind} {deleted}")
    records[5].update(
        feasible_paired_splits=len(feasible),
        infeasible_paired_splits=len(candidates - feasible),
        pentagon_and_complement_feasible=False,
        pentagon_deletion_witnesses=deletion_results,
    )
    return records


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))

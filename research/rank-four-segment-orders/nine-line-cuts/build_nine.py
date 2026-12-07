"""Build a positive certificate bank from the existing rational six-line samples."""

import json
import random
from itertools import product

from nine_carrier import ADJACENCY, BOUNDARY, EDGES, LABELS, LEFT, RIGHT
from build_certificates import assemble, digits_from_order, side_table, six_samples
from carriers import canonical_table


def combine():
    canonical = canonical_table(EDGES, LABELS)
    remaining = set(canonical.values())
    boundary_marks = ({"Y": 0}, {"X": 0, "Z": 1}, {"Y": 0})
    samples = six_samples()
    boundary_neighbors = [
        {i: tuple(j for j in ADJACENCY[i] if j in wing) for i in BOUNDARY}
        for wing in (LEFT, RIGHT)
    ]
    tables = [side_table(samples, wing, ADJACENCY, contacts)
              for wing, contacts in zip((LEFT, RIGHT), boundary_neighbors)]
    levels = {x for table in tables for ports, _ in table for row in ports for x in row}
    ranks = {x: rank for rank, x in enumerate(sorted(levels | {0, 1}))}
    rng = random.Random(2026120609)
    records = []
    for side, (table, contacts) in enumerate(zip(tables, boundary_neighbors)):
        entries = []
        for (ports, choices), sample in table.items():
            coordinates = []
            for i, k in enumerate(BOUNDARY):
                row = dict(zip(contacts[k], map(ranks.__getitem__, ports[i])))
                if side == 0:
                    row.update({j: ranks[x] for j, x in boundary_marks[i].items()})
                coordinates.append(tuple(row.get(j) for j in ADJACENCY[k]))
            entries.append((coordinates, tuple(product(*choices)), sample))
        rng.shuffle(entries)
        records.append(entries)

    selected = []
    for a, left_codes, left in records[0]:
        for b, right_codes, right in records[1]:
            boundary = []
            for p, q in zip(a, b):
                values = tuple(u if u is not None else v for u, v in zip(p, q))
                if len(set(values)) != 4:
                    break
                boundary.extend(digits_from_order(sorted(range(4), key=values.__getitem__)))
            if len(boundary) != 3:
                continue
            prefix = tuple(boundary)
            covered = {canonical[prefix + lhs + rhs]
                       for lhs in left_codes for rhs in right_codes}
            if covered & remaining:
                selected.append((left, right))
                remaining -= covered
            if not remaining:
                break
        if not remaining:
            break
    if remaining:
        raise RuntimeError(f"no positive certificates found for {len(remaining)} orbits")

    layouts = set()
    perturbed = 0
    for pair in selected:
        layout, moved = assemble(ADJACENCY, pair, LEFT, RIGHT)
        layouts.add(layout)
        perturbed += moved
    return {"sample_table_sizes": list(map(len, tables)), "perturbed": perturbed,
            "layouts": sorted(layouts)}


if __name__ == "__main__":
    print(json.dumps(combine(), separators=(",", ":")))

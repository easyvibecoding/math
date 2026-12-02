#!/usr/bin/env python3
"""Certify the minimum complete-context KS subcollections in one fixed menu."""

import argparse
from functools import reduce
from itertools import combinations, product
import json
from operator import or_
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "six-track-screening-2026-12-03/qutrit-contexts/verify.py"
PRIOR = runpy.run_path(str(SOURCE))
FULL = PRIOR["FULL"]
REQUIRE = PRIOR["require"]


def all_blocked(masks, support_bases):
    return all(reduce(or_, (row[j] for j in support_bases), 0) == FULL for row in masks)


def core_profiles(axes, pair_bases, full_bases, edges):
    """Exhaust optional core contexts, optimistically keeping all private contexts."""
    pairs = tuple(pair for group in pair_bases.values() for pair in group)
    pair_index = {ray: index for index, pair in enumerate(pairs) for ray in pair}
    profiles = [PRIOR["axis_options"](axis, pair_bases, full_bases, edges) for axis in axes]
    outcomes = [[] for _ in range(len(pairs) + 1)]
    for mask in range(1 << len(pairs)):
        rows = [
            [
                PRIOR["coverage"](port_groups, boundary, {
                    completion for ports in port_groups for completion, ray in ports
                    if (mask >> pair_index[ray]) & 1
                })
                for port_groups in boxes
            ]
            for boxes, boundary in profiles
        ]
        support_indices = range(len(full_bases))
        if not all_blocked(rows, support_indices):
            continue
        for count in range(1, 1 + len(full_bases)):
            minimal = [subset for subset in combinations(support_indices, count)
                       if all_blocked(rows, subset)]
            if minimal:
                outcomes[mask.bit_count()].append({
                    "pair_context_mask": mask,
                    "least_support_contexts": count,
                    "minimizing_support_contexts": minimal,
                })
                break
    return outcomes


def state_exists(triples, assignment=None):
    """Tiny independent exactly-one satisfiability check by unit propagation."""
    values = {} if assignment is None else assignment.copy()
    while True:
        previous = len(values)
        branch = None
        for triple in triples:
            positives = sum(values.get(ray, False) for ray in triple)
            unknown = [ray for ray in triple if ray not in values]
            if positives > 1 or (positives == 0 and not unknown):
                return False
            if positives > 0:
                values.update((ray, False) for ray in unknown)
            elif len(unknown) == 1:
                values[unknown[0]] = True
            else:
                branch = unknown[0]
        if len(values) == previous:
            break
    return branch is None or any(state_exists(triples, {**values, branch: value})
                                 for value in (False, True))


def phase_class(ray):
    """Residue of the total coordinate phase, forgetting signs."""
    phases = PRIOR["PHASES"]
    negative = PRIOR["neg"]
    return sum(next(i for i, p in enumerate(phases) if x in (p, negative(p)))
               for x in ray) % 3


def run():
    core, completions, edges, axes, pair_bases, full_bases = PRIOR["inventory"]()
    inventory = core + completions
    triples = PRIOR["contexts"](PRIOR["orthogonality"](inventory))
    coordinate_context = tuple(sorted(axes))
    # With this context absent choose all three axes. The independent solver
    # also checks the resulting library without using the mask encoding.
    REQUIRE(state_exists(sorted(triples - {coordinate_context}),
                         {axis: True for axis in axes}), "coordinate context is not mandatory")
    profiles = core_profiles(axes, pair_bases, full_bases, edges)
    cutoff = min(1 + count + row["least_support_contexts"]
                 for count, rows in enumerate(profiles) for row in rows)
    REQUIRE(cutoff == 14, "minimum core count changed")
    REQUIRE([len(rows) for rows in profiles] == [0] * 7 + [9, 9, 1],
            "unexpected feasible pair-context masks")
    cutoff_by_pair_count = [
        min((row["least_support_contexts"] for row in rows), default=None)
        for rows in profiles
    ]
    REQUIRE(cutoff_by_pair_count == [None] * 7 + [12, 8, 4],
            "wrong optional-core frontier")
    ray_lower_bounds = [
        None if least is None else 36 + 3 + 2 * count + 3 * least
        for count, least in enumerate(cutoff_by_pair_count)
    ]
    REQUIRE(ray_lower_bounds == [None] * 7 + [89, 79, 69],
            "wrong ray count consequence of the core frontier")

    boxes, masks = PRIOR["axis_options"](axes[0], pair_bases, full_bases, edges)
    # Replay the earlier proof with all core constraints restored. Monotonicity
    # transfers the lower bound to arbitrary subcollections of core contexts.
    presolve_patterns, presolve_visits = PRIOR["axis_lower_bound"](boxes, masks)
    edge_axis_support = [
        {edge for box in PRIOR["axis_options"](axis, pair_bases, full_bases, edges)[0]
         for ports in box for edge, _ in ports}
        for axis in axes
    ]
    REQUIRE(all(sum(edge in active for active in edge_axis_support) == 2
                for edge in range(len(edges))), "private completion counted in wrong number of axes")
    # Verify the symmetry needed to transfer the one-axis search to all axes.
    canonical = PRIOR["canonical"]
    indexed = {canonical(ray): i for i, ray in enumerate(inventory)}
    for a, b, c in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        image = [indexed[canonical((ray[a], ray[b], ray[c]))] for ray in inventory]
        REQUIRE(len(set(image)) == len(inventory)
                and {tuple(sorted(image[i] for i in entry)) for entry in triples} == triples
                and {image[i] for i in range(len(core))} == set(range(len(core))),
                "coordinate cycle does not preserve the core and private contexts")

    winners = []
    for count, rows in enumerate(profiles):
        for row in rows:
            if count + row["least_support_contexts"] + 1 != cutoff:
                continue
            REQUIRE(row["pair_context_mask"] == (1 << 9) - 1,
                    "unexpected minimizing pair-context mask")
            for subset in row["minimizing_support_contexts"]:
                chosen_support = [full_bases[j] for j in subset]
                active = {ray for triple in chosen_support for ray in triple}
                private = [(i, j, len(core) + k) for k, (i, j) in enumerate(edges)
                           if i in active or j in active]
                common = {tuple(sorted((axis, *pair)))
                          for axis, group in pair_bases.items() for pair in group}
                menu = sorted(common | set(chosen_support) | set(private) | {coordinate_context})
                classes = {phase_class(core[ray]) for ray in active}
                REQUIRE(len(menu) == 50 and len(private) == 36
                        and len({ray for triple in menu for ray in triple}) == 69
                        and len(classes) == 1 and set(menu) <= triples,
                        "minimum family has unexpected geometry")
                REQUIRE(not state_exists(menu), "independent solver found a two-valued state")
                REQUIRE(all(state_exists([t for t in menu if t != omitted]) for omitted in menu),
                        "independent solver failed to verify basis criticality")
                winners.append({"phase_class": classes.pop(), "support_basis_indices": subset,
                                "context_triples": menu})
    REQUIRE(sorted(winner["phase_class"] for winner in winners) == [0, 1, 2],
            "minimum families do not match the three lineages")
    return {
        "menu_rays": len(inventory),
        "menu_contexts": len(triples),
        "minimum_core_contexts": cutoff,
        "minimum_private_contexts": 36,
        "minimum_total_contexts": cutoff + 36,
        "minimum_used_rays": 69,
        "used_ray_lower_bounds_by_plane_count": ray_lower_bounds,
        "pair_context_masks_checked": 1 << 9,
        "core_minima_with_all_private_contexts": cutoff_by_pair_count,
        "core_profiles": profiles,
        "single_axis_private_lower_bound": {"patterns": presolve_patterns, "visits": presolve_visits},
        "all_minimizers": sorted(winners, key=lambda answer: answer["phase_class"]),
        "single_deletions_cross_checked": sum(len(winner["context_triples"]) for winner in winners),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", type=Path)
    mode.add_argument("--check", type=Path)
    args = parser.parse_args()
    result = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if args.check is not None:
        if args.check.read_text() != result:
            parser.exit(1, "saved receipt differs from exact replay\n")
        print("Verified minima of 50 contexts and 69 used rays, with the same three labeled minimizers.")
    else:
        with args.write.open("x") as file:
            file.write(result)


if __name__ == "__main__":
    main()

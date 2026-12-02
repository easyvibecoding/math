#!/usr/bin/env python3
"""Exact completion threshold in the three-lineage qutrit palette."""
import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path


ZERO = (0, 0)
ONE = (1, 0)
OMEGA = (0, 1)
OMEGA2 = (-1, -1)
PHASES = (ONE, OMEGA, OMEGA2)
AXES = tuple(tuple(ONE if j == k else ZERO for j in range(3)) for k in range(3))
FULL = (1 << 64) - 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


# (a,b) stands for a + b*omega, where omega^2 = -1 - omega.
def neg(value):
    a, b = value
    return -a, -b


def sub(left, right):
    return left[0] - right[0], left[1] - right[1]


def mul(left, right):
    a, b = left
    c, d = right
    return a * c - b * d, a * d + b * c - b * d


def conjugate(value):
    a, b = value
    return a - b, -b


def inner(left, right):
    coordinates = [mul(conjugate(a), b) for a, b in zip(left, right, strict=True)]
    return tuple(map(sum, zip(*coordinates, strict=True)))


def perpendicular(left, right):
    return tuple(
        conjugate(sub(mul(left[i], right[j]), mul(left[j], right[i])))
        for i, j in ((1, 2), (2, 0), (0, 1))
    )


def canonical(ray):
    leading = next(x for x in ray if x != ZERO)
    denominator = mul(leading, conjugate(leading))[0]
    return tuple(
        tuple(Fraction(part, denominator) for part in mul(x, conjugate(leading))) for x in ray
    )


def support(ray):
    return sum(x != ZERO for x in ray)


def orthogonality(rays):
    neighbors = [set() for _ in rays]
    for left, right in combinations(range(len(rays)), 2):
        if inner(rays[left], rays[right]) == ZERO:
            neighbors[left].add(right)
            neighbors[right].add(left)
    return neighbors


def contexts(neighbors):
    return {
        (a, b, c)
        for a, adjacent in enumerate(neighbors)
        for b in adjacent if a < b
        for c in adjacent & neighbors[b] if b < c
    }


def inventory():
    units = (*PHASES, *(neg(x) for x in PHASES))
    core = [
        ray for ray in product((ZERO, *units), repeat=3)
        if next((x for x in ray if x != ZERO), None) == ONE
    ]
    require(len(core) == len({canonical(ray) for ray in core}) == 57,
            "incorrect projective core")
    adjacent = orthogonality(core)
    mandatory = contexts(adjacent)
    based_pairs = {pair for context in mandatory for pair in combinations(context, 2)}
    pairs = tuple((i, j) for i, near in enumerate(adjacent) for j in sorted(near)
                  if i < j and (i, j) not in based_pairs)
    completion_rays = [perpendicular(core[i], core[j]) for i, j in pairs]
    full_inventory = core + completion_rays
    require(len(pairs) == 108 and len({canonical(ray) for ray in full_inventory}) == 165,
            "incorrect set of private completions")
    require(len(mandatory) == 22 and contexts(orthogonality(full_inventory))
            == mandatory | {(i, j, 57 + k) for k, (i, j) in enumerate(pairs)},
            "unexpected basis in the completed palette")

    axis_ids = tuple(core.index(ray) for ray in AXES)
    pair_bases = {
        axis: tuple(sorted(tuple(i for i in basis if i != axis) for basis in mandatory
                           if axis in basis and basis != tuple(sorted(axis_ids))))
        for axis in axis_ids
    }
    full_bases = tuple(sorted(b for b in mandatory if all(support(core[i]) == 3 for i in b)))
    require(all(len(bs) == 3 for bs in pair_bases.values())
            and len({i for bs in pair_bases.values() for b in bs for i in b}) == 18
            and all(support(core[i]) == 2 for bs in pair_bases.values() for b in bs for i in b)
            and len(full_bases) == 12
            and len({i for b in full_bases for i in b}) == 36,
            "orthogonal bases lack the required partition")
    require(all({support(core[i]), support(core[j])} == {2, 3} for i, j in pairs),
            "every completion must link a support-two and a support-three ray")
    return core, completion_rays, pairs, axis_ids, pair_bases, full_bases


def axis_options(axis, pair_bases, full_bases, pairs):
    """Score impossible support-three bases against the 64 other choices."""
    active_pairs = tuple(pair for parent, pairs_here in pair_bases.items() if parent != axis
                         for pair in pairs_here)
    masks = {i: 0 for pair in active_pairs for i in pair}
    for index, choices in enumerate(product((0, 1), repeat=6)):
        for pair, choice in zip(active_pairs, choices, strict=True):
            masks[pair[choice]] |= 1 << index
    incident = {}
    for k, (i, j) in enumerate(pairs):
        if i in masks:
            incident.setdefault(j, []).append((k, i))
        if j in masks:
            incident.setdefault(i, []).append((k, j))

    boxes = []
    for basis in full_bases:
        ports = tuple(incident[i] for i in basis)
        require(all(len(x) == 2 for x in ports), "each basis ray needs two active pairs")
        neighbors = {i for port in ports for _, i in port}
        require(len(neighbors) == 6 and all(len(neighbors & set(pair)) == 1 for pair in active_pairs),
                "basis options need six independent active pair choices")
        boxes.append(ports)
    return boxes, masks


def coverage(box, masks, selected):
    mask = FULL
    for port in box:
        local = 0
        for edge, ray in port:
            if edge in selected:
                local |= masks[ray]
        mask &= local
    return mask


def cost_patterns(remaining, largest=6):
    """All sorted allocations for useful local groups under a budget."""
    yield ()
    for cost in range(min(remaining, largest), 2, -1):
        for suffix in cost_patterns(remaining - cost, cost):
            yield (cost, *suffix)


def axis_lower_bound(boxes, masks):
    max_local = (0, 0, 0, 8, 12, 18, 27)
    groups = []
    for box in boxes:
        options = [set() for _ in max_local]
        # Each basis ray needs a nonempty selected port subset to ever get blocked.
        for choices in product((1, 2, 3), repeat=3):
            selected = {edge for choice, port in zip(choices, box, strict=True)
                        for i, (edge, _) in enumerate(port) if (choice >> i) & 1}
            options[len(selected)].add(coverage(box, masks, selected))
        require(all(max(map(int.bit_count, options[c])) == max_local[c] for c in range(3, 7)),
                "local counting upper bound disagrees with the reconstructed option masks")
        groups.append(tuple(tuple(sorted(masks_here)) for masks_here in options))

    visits = 0
    patterns = 0

    def search(costs, suffix_bounds, level=0, used=0, first=0, covered=0):
        nonlocal visits
        visits += 1
        if covered == FULL:
            return True
        if level == len(costs) or covered.bit_count() + suffix_bounds[level] < 64:
            return False
        cost = costs[level]
        repeat = level + 1 < len(costs) and costs[level + 1] == cost
        for j in range(first, len(groups)):
            if (used >> j) & 1:
                continue
            for mask in groups[j][cost]:
                if search(costs, suffix_bounds, level + 1, used | (1 << j),
                          j + 1 if repeat else 0, covered | mask):
                    return True
        return False

    for costs in cost_patterns(23):
        suffix_bounds = tuple(sum(max_local[c] for c in costs[j:]) for j in range(len(costs)))
        if not suffix_bounds or suffix_bounds[0] < 64:
            continue
        patterns += 1
        require(not search(costs, suffix_bounds), "at most 23 active completions can cover all states")
    return patterns, visits


def squared_overlap(left, right):
    overlap = inner(left, right)
    return Fraction(mul(overlap, conjugate(overlap))[0], inner(left, left)[0] * inner(right, right)[0])


def run():
    core, completions, pairs, axes, pair_bases, full_bases = inventory()
    boxes, masks = axis_options(axes[0], pair_bases, full_bases, pairs)
    patterns, visits = axis_lower_bound(boxes, masks)

    def fourier_lineage(ray):
        phases = [next(j for j, phase in enumerate(PHASES) if x in (phase, neg(phase))) for x in ray]
        return sum(phases) % 3 == 0

    seed_full_support = {i for i, ray in enumerate(core) if support(ray) == 3 and fourier_lineage(ray)}
    chosen = {j for j, pair in enumerate(pairs) if any(i in seed_full_support for i in pair)}
    require(len(seed_full_support) == 12 and len(chosen) == 36, "invalid Fourier-lineage witness")
    first_lineage = [i for i, ray in enumerate(core) if support(ray) < 3 or i in seed_full_support]
    require(len(first_lineage) == 33 and len(contexts(orthogonality([core[i] for i in first_lineage]))) == 14,
            "failed to reconstruct the 33-ray, 14-basis reduction")
    active_counts = []
    for axis in axes:
        boxes, masks = axis_options(axis, pair_bases, full_bases, pairs)
        blocked = 0
        for box in boxes:
            blocked |= coverage(box, masks, chosen)
        require(blocked == FULL, "the upper-bound witness has a two-valued state")
        active_counts.append(len({edge for box in boxes for port in box for edge, _ in port}
                                 & chosen))
    require(active_counts == [24, 24, 24], "upper-bound witness has incorrect per-axis costs")

    rays = core + [completions[k] for k in sorted(chosen)]
    overlaps = [squared_overlap(a, b) for a, b in combinations(rays, 2) if inner(a, b) != ZERO]
    gap = min(overlaps)
    require(len(contexts(orthogonality(rays))) == 58, "58-context witness mismatch")
    return {
        "model": "keep all unit-coordinate core rays, add rays only from one orthogonal-pair completion",
        "core_rays": len(core),
        "core_contexts": 22,
        "core_two_valued_states": 3 * 2 ** 6 * 3 ** 12,
        "completion_candidates": len(completions),
        "full_menu_rays": len(core) + len(completions),
        "full_menu_contexts": 130,
        "fixed_axis_boundary_states": 64,
        "max_excluded_active_budget": 23,
        "cost_patterns_not_pruned_initially": patterns,
        "search_nodes": visits,
        "minimum_completions": len(chosen),
        "minimizing_family_rays": len(rays),
        "minimizing_family_contexts": 58,
        "known_lineage_core_rays": 33,
        "known_lineage_core_contexts": 14,
        "known_lineage_core_two_valued_states": 3 * 2 ** 6 * 3 ** 4,
        "known_lineage_completed_rays": len(first_lineage) + len(chosen),
        "known_lineage_completed_contexts": 14 + len(chosen),
        "active_counts_of_best_witness": active_counts,
        "upper_bound_completion_pairs": [pairs[k] for k in sorted(chosen)],
        "min_positive_squared_overlap_on_93_ray_witness": str(gap),
        "projector_norm_error_below_this_recovers_orthogonality_graph": str(gap / 4),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    report = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if args.check is None:
        print(report, end="")
        return
    require(report == args.check.read_text(), "stored certificate disagrees with exact replay")
    print("Verified optimal 36 private completions in the specified core-fixed palette.")


if __name__ == "__main__":
    main()

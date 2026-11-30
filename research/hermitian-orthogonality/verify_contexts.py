"""Search and certify finite menus of complete qutrit measurement bases."""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path


def primitive(vector):
    divisor = gcd(*vector)
    first = next(entry for entry in vector if entry)
    if first < 0:
        divisor = -divisor
    return tuple(entry // divisor for entry in vector)


def integer_rays(radius):
    return sorted({primitive(v) for v in product(range(-radius, radius + 1), repeat=3) if any(v)})


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def perpendicular_ray(left, right):
    return primitive(tuple(left[i] * right[j] - left[j] * right[i] for i, j in ((1, 2), (2, 0), (0, 1))))


def bases(rays, *, complete_pairs=False):
    pool = set(rays)
    menu = set()
    for left, right in combinations(rays, 2):
        if dot(left, right) != 0:
            continue
        normal = perpendicular_ray(left, right)
        if complete_pairs or normal in pool:
            menu.add(tuple(sorted((left, right, normal))))
    return sorted(menu)


def encode(menu):
    rays = sorted({ray for basis in menu for ray in basis})
    index = {ray: i for i, ray in enumerate(rays)}
    return rays, [sum(1 << index[ray] for ray in basis) for basis in menu]


def colour(contexts):
    """Exact-one SAT by unit propagation and branching on a remaining basis."""
    def solve(chosen, excluded):
        while True:
            previous = (chosen, excluded)
            undecided = []
            for context in contexts:
                ones = context & chosen
                if ones:
                    if ones & (ones - 1):
                        return None
                    excluded |= context ^ ones
                    continue
                available = context & ~excluded
                if not available:
                    return None
                if not available & (available - 1):
                    chosen |= available
                else:
                    undecided.append(available)
            if chosen & excluded:
                return None
            if previous == (chosen, excluded):
                break
        if not undecided:
            return chosen
        choices = min(undecided, key=int.bit_count)
        while choices:
            ray = choices & -choices
            choices ^= ray
            model = solve(chosen | ray, excluded)
            if model is not None:
                return model
        return None

    return solve(0, 0)


def valid_colouring(mask, contexts):
    return all((mask & context).bit_count() == 1 for context in contexts)


def minimal_submenu(contexts):
    keep = list(contexts)
    for context in contexts:
        trial = [other for other in keep if other != context]
        if colour(trial) is None:
            keep = trial
    return keep


def verify_lower_bound(tree, cuts, budget, chosen=frozenset(), excluded=frozenset()):
    """Check that no hitting set of size at most budget extends a node."""
    rule, *args = tree
    if rule == "count":
        assert not args
        assert len(chosen) > budget
        return 1
    if rule == "empty":
        (cut_id,) = args
        assert 0 <= cut_id < len(cuts)
        assert cuts[cut_id] <= excluded
        return 1
    if rule == "split":
        context, yes, no = args
        assert context in set().union(*cuts) and context not in chosen | excluded
        return (1 + verify_lower_bound(yes, cuts, budget, chosen | {context}, excluded)
                + verify_lower_bound(no, cuts, budget, chosen, excluded | {context}))
    assert rule == "pack"
    (entries,) = args
    load = {}
    total = 0
    for cut_id, numerator, denominator in entries:
        assert 0 <= cut_id < len(cuts)
        cut = cuts[cut_id]
        weight = Fraction(numerator, denominator)
        assert weight > 0 and chosen.isdisjoint(cut)
        for context in cut - excluded:
            load[context] = load.get(context, 0) + weight
        total += weight
    assert all(weight <= 1 for weight in load.values())
    assert total + len(chosen) > budget
    return 1


def read_certificate():
    return json.loads(Path(__file__).with_name("minimum-contexts-certificate.json").read_text())


def verification():
    certificate = read_certificate()
    starting_rays = integer_rays(2)
    menu = bases(starting_rays, complete_pairs=True)
    rays, contexts = encode(menu)
    selected = certificate["selected_contexts"]
    assert selected == sorted(set(selected))
    assert all(0 <= i < len(contexts) for i in selected)
    witness = [contexts[i] for i in selected]
    assert colour(witness) is None
    participating = {ray for i in selected for ray in menu[i]}
    assert all(colour(witness[:i] + witness[i + 1:]) is not None for i in range(len(witness)))

    cuts = []
    for marked in certificate["colourings"]:
        assert marked == sorted(set(marked))
        assert all(0 <= i < len(rays) for i in marked)
        mask = sum(1 << ray for ray in marked)
        violations = frozenset(i for i, context in enumerate(contexts)
                               if (context & mask).bit_count() != 1)
        assert violations
        cuts.append(violations)
    nodes = verify_lower_bound(certificate["lower_bound"], cuts, len(witness) - 1)

    cube_rays = integer_rays(4)
    cube_bases = bases(cube_rays)
    active_rays, cube_contexts = encode(cube_bases)
    model = colour(cube_contexts)
    assert model is not None and valid_colouring(model, cube_contexts)
    bound = max(abs(value) for ray in participating for value in ray)
    assert bound == 5
    return {
        "completed_radius_two_menu": {
            "seed_rays": len(starting_rays),
            "complete_bases": len(menu),
            "rays_in_bases": len(rays),
            "minimum_bases": len(witness),
            "rays_in_witness": len(participating),
            "colourings_in_certificate": len(cuts),
            "lower_bound_certificate_nodes": nodes,
        },
        "complete_bases_in_integer_cube": {
            "minimum_primitive_coordinate_bound": bound,
            "radius_four_rays": len(cube_rays),
            "radius_four_bases": len(cube_bases),
            "radius_four_colouring_ones": [list(ray) for i, ray in enumerate(active_rays)
                                          if (model >> i) & 1],
        },
    }


def search(radius, complete_pairs):
    menu = bases(integer_rays(radius), complete_pairs=complete_pairs)
    rays, contexts = encode(menu)
    model = colour(contexts)
    if model is not None:
        return {"colourable": True, "bases": len(contexts),
                "ones": [ray for i, ray in enumerate(rays) if (model >> i) & 1]}
    core = set(minimal_submenu(contexts))
    return {"colourable": False, "bases": len(contexts),
            "inclusion_minimal_bases": [basis for basis, encoded in zip(menu, contexts, strict=True)
                                       if encoded in core]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    operation = parser.add_mutually_exclusive_group()
    operation.add_argument("--search", type=int, metavar="RADIUS", help="search complete bases in an integer cube")
    operation.add_argument("--witness", action="store_true", help="export the certified 36 bases as integer triples")
    parser.add_argument("--complete-pairs", action="store_true", help="also allow a third ray outside the cube")
    args = parser.parse_args()
    if args.witness:
        menu = bases(integer_rays(2), complete_pairs=True)
        result = [menu[i] for i in read_certificate()["selected_contexts"]]
    elif args.search is None:
        result = verification()
    else:
        if args.search < 1:
            parser.error("the radius must be positive")
        result = search(args.search, args.complete_pairs)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

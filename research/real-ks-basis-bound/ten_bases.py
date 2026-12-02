"""Count the basis structures on 25 rays and ten bases by their overlap forest."""

import itertools
import json


def forest_types(size):
    """Enumerate labelled incidence trees and keep one representative per type."""
    masks = [
        set(subset)
        for degree in range(2, size + 1)
        for subset in itertools.combinations(range(size), degree)
    ]
    representatives = {}

    def add_next(start, excess_left, components, degrees, used):
        if not excess_left:
            if len(set(components)) != 1:
                return
            links = [set() for _ in range(size)] + [set(part) for part in used]
            for ray, subset in enumerate(used, size):
                for basis in subset:
                    links[basis].add(ray)

            def rooted(v, parent):
                return tuple(sorted(rooted(w, v) for w in links[v] if w != parent))

            shape = min(rooted(v, -1) for v in range(size))
            representatives.setdefault(shape, used)
            return
        for i in range(start, len(masks)):
            subset = masks[i]
            excess = len(subset) - 1
            if excess > excess_left:
                break
            meeting = {components[v] for v in subset}
            if len(meeting) < len(subset) or any(degrees[v] == 3 for v in subset):
                continue
            group = min(meeting)
            next_components = [group if p in meeting else p for p in components]
            next_degrees = [d + int(v in subset) for v, d in enumerate(degrees)]
            add_next(i + 1, excess_left - excess, next_components,
                     next_degrees, used + (subset,))

    add_next(0, size - 1, list(range(size)), [0] * size, ())
    return list(representatives.values())


def overlaps_as_graphs():
    inventories = [forest_types(k + 1) for k in range(1, 6)]
    options = [(i, template) for i, choices in enumerate(inventories, 1) for template in choices]
    all_bases = []

    def combine(start, cost_left, offset, supports):
        if not cost_left:
            all_bases.append(supports)
            return
        for i in range(start, len(options)):
            cost, component = options[i]
            if cost > cost_left:
                break
            translated = tuple({v + offset for v in part} for part in component)
            combine(i, cost_left - cost, offset + cost + 1, supports + translated)

    combine(0, 5, 0, ())
    all_bases.append(tuple({j, (j + 1) % 5} for j in range(5)))
    return [len(i) for i in inventories], all_bases


def graph6(supports):
    incidences = [set() for _ in range(10)]
    for ray, support in enumerate(supports):
        for v in support:
            incidences[v].add(ray)
    next_ray = len(supports)
    for basis in incidences:
        additional = set(range(next_ray, next_ray + 3 - len(basis)))
        basis.update(additional)
        next_ray += len(additional)
    if next_ray != 25 or any(len(basis) != 3 for basis in incidences):
        raise ArithmeticError("invalid padded incidence counts")
    bits = [j >= 25 and i in incidences[j-25] for j in range(35) for i in range(j)]
    bits.extend([False] * (-len(bits) % 6))
    return chr(63 + 35) + "".join(
        chr(63 + sum(int(bits[i + j]) << (5 - j) for j in range(6)))
        for i in range(0, len(bits), 6)
    )


if __name__ == "__main__":
    import sys
    sizes, supports = overlaps_as_graphs()
    if len(sys.argv) > 1 and sys.argv[1] == "--graph6":
        for basis in supports:
            print(graph6(basis))
    else:
        print(json.dumps({"tree_type_counts_by_excess": sizes,
                          "forest_types": len(supports) - 1,
                          "cycle_types": 1, "total": len(supports)}, sort_keys=True))

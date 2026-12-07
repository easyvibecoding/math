"""The marked eight-line carriers and their labelled prescriptions."""

from itertools import permutations, product

LABELS = "XYZPQRSU"
BOUNDARY = "XYZ"
LEFT_PRIVATE = "PQ"
RIGHT_PRIVATE = "RSU"
LEFT_EDGES = ("XY", "YZ", "PQ", "XP", "XQ", "YP", "ZQ")
RIGHT_COMMON = ("RS", "RU", "SU", "UZ", "SZ")
RIGHT_EDGES = {
    "XZ": (*RIGHT_COMMON, "UX", "RY"),
    "YZ": (*RIGHT_COMMON, "UY", "RX"),
}
EDGES = {
    case: frozenset(tuple(sorted(pair)) for pair in (*LEFT_EDGES, *other))
    for case, other in RIGHT_EDGES.items()
}
FRAME = {"X": (0, 1, 0), "Y": (1, 0, 0), "Z": (1, 1, -1)}


def neighbors(edges, labels=LABELS):
    return {v: tuple(sorted(next(w for w in e if w != v) for e in edges if v in e))
            for v in labels}


def isomorphisms(source, target, labels=LABELS):
    a, b = neighbors(source, labels), neighbors(target, labels)
    partitions = []
    for degree in sorted({len(v) for v in a.values()} | {len(v) for v in b.values()}):
        source_class = [v for v in labels if len(a[v]) == degree]
        target_class = [v for v in labels if len(b[v]) == degree]
        if len(source_class) != len(target_class):
            return []
        partitions.append((source_class, tuple(permutations(target_class))))
    result = []
    for image in product(*(targets for _, targets in partitions)):
        move = {v: w for (domain, _), values in zip(partitions, image)
                for v, w in zip(domain, values)}
        if {tuple(sorted(move[v] for v in e)) for e in source} == target:
            result.append(move)
    return result


def blocks_for_digit(adjacent, digit):
    if len(adjacent) == 3:
        first = {adjacent[digit]}
    else:
        assert len(adjacent) == 4
        first = {adjacent[0], adjacent[digit+1]}
    return frozenset(first), frozenset(set(adjacent) - first)


def orbit_actions(edges, labels=LABELS):
    adjacent = neighbors(edges, labels)
    permutations = isomorphisms(edges, edges, labels)
    actions = []
    for move in permutations:
        digit_maps = []
        for i in labels:
            image = move[i]
            translated = []
            for digit in range(3):
                groups = {frozenset(move[j] for j in block)
                          for block in blocks_for_digit(adjacent[i], digit)}
                translated.append(next(d for d in range(3)
                                       if set(blocks_for_digit(adjacent[image], d)) == groups))
            digit_maps.append((labels.index(image), tuple(translated)))
        actions.append((move, digit_maps))
    return actions


def apply_action(code, digit_maps):
    translated = [None] * len(code)
    for digit, (i, local) in zip(code, digit_maps):
        translated[i] = local[digit]
    return tuple(translated)


def canonical_table(edges, labels=LABELS):
    actions = orbit_actions(edges, labels)
    return {code: min(apply_action(code, act) for _, act in actions)
            for code in product(range(3), repeat=len(labels))}

"""Independently replay Section 5 port placements and repeated-receiver coverage."""

import argparse
import copy
import hashlib
import itertools
import json
import re
from collections import Counter
from fractions import Fraction
from pathlib import Path


PORTS = tuple(range(4))
PORT_PAIRS = tuple(itertools.combinations(PORTS, 2))
INTERIORS = {("interior", i) for i in PORTS}
CONVEX = {
    ("convex", 0, *order)
    for order in itertools.permutations((1, 2, 3))
    if order[0] < order[-1]
}
TYPES = INTERIORS | CONVEX
TOTAL_WITNESSES = {4: 528, 5: 1698}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key {key}")
        result[key] = value
    return result


def rational(value):
    if type(value) is int:
        return Fraction(value)
    require(
        isinstance(value, str) and re.fullmatch(r"-?\d+(?:/[1-9]\d*)?", value),
        f"expected an exact rational number, got {value!r}",
    )
    return Fraction(value)


def determinant(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def geometric_type(points):
    for triple in itertools.combinations(points, 3):
        require(determinant(*triple) != 0, "three port points are collinear")
    ordered = sorted(PORTS, key=points.__getitem__)

    def hull_chain(indices):
        chain = []
        for index in indices:
            while len(chain) >= 2 and determinant(
                points[chain[-2]], points[chain[-1]], points[index]
            ) <= 0:
                chain.pop()
            chain.append(index)
        return chain

    polygon = hull_chain(ordered)[:-1] + hull_chain(reversed(ordered))[:-1]
    if len(polygon) == 3:
        return ("interior", (set(PORTS) - set(polygon)).pop())
    require(len(polygon) == 4, "expected a triangle or quadrilateral hull")
    zero = polygon.index(0)
    cycle = tuple(polygon[zero:] + polygon[:zero])
    return ("convex", *min(cycle, (0, *reversed(cycle[1:]))))


def old_neighbors(size):
    neighbors = [set(range(size)) - {i} for i in range(size)]
    if size == 5:
        for a, b in ((0, 1), (2, 3)):
            neighbors[a].remove(b)
            neighbors[b].remove(a)
    return neighbors


def profiles(size, neighbors):
    domains = neighbors[:4] + ([{1, 2, 3}] if size == 5 else [])
    return {"".join(str(value) for value in key) for key in itertools.product(*domains)}


def verify_placement(record, size, neighbors, singleton, mate):
    require(isinstance(record, list) and len(record) == 4, "invalid record")
    declared, slopes, intercepts, abscissas = record
    require(
        isinstance(declared, list)
        and len(declared) in (2, 5)
        and isinstance(declared[0], str)
        and all(type(i) is int for i in declared[1:])
        and tuple(declared) in TYPES,
        "invalid affine-type declaration",
    )
    for values, length in ((slopes, size), (intercepts, size), (abscissas, 4)):
        require(isinstance(values, list) and len(values) == length, "wrong vector length")
    slopes, intercepts, abscissas = [
        tuple(map(rational, values)) for values in (slopes, intercepts, abscissas)
    ]
    require(len(set(slopes)) == size, "parallel or coincident supporting lines")
    crossing = {}
    for i, j in itertools.combinations(range(size), 2):
        x = (intercepts[j] - intercepts[i]) / (slopes[i] - slopes[j])
        crossing[i, j] = (x, slopes[i] * x + intercepts[i])
    require(len(set(crossing.values())) == len(crossing), "three support lines concur")

    def mark(i, j):
        return crossing[tuple(sorted((i, j)))][0]

    points = tuple((x, x * slopes[i] + intercepts[i]) for i, x in enumerate(abscissas))
    require(len(set(points)) == 4, "port points are not distinct")
    negative, positive = [], []
    for i, (x, y) in enumerate(points):
        for j in range(size):
            if i != j:
                require(y != x * slopes[j] + intercepts[j], f"port {i} on support {j}")
        pair = [mark(i, j) for j in neighbors[i] - {singleton[i]}]
        waiting = [x, mark(i, singleton[i])]
        if max(waiting) < min(pair):
            negative.append(slopes[i])
        elif max(pair) < min(waiting):
            positive.append(slopes[i])
        else:
            raise ValueError(f"port {i} violates strict block separation")
    if mate is not None:
        first = [mark(4, j) for j in (0, mate)]
        second = [mark(4, j) for j in set(PORTS) - {0, mate}]
        require(
            max(first) < min(second) or max(second) < min(first),
            "wheel hub has interleaved blocks",
        )
    actual = geometric_type(points)
    require(actual == tuple(declared), f"declared {declared}, reconstructed {actual}")
    # For mixed signs, some affine normal is strictly positive on all four
    # oriented directions precisely when the two slope ranges are disjoint.
    open_frame = (
        not positive
        or not negative
        or max(positive) < min(negative)
        or max(negative) < min(positive)
    )
    return actual, open_frame, crossing, points


def complement(pair):
    return tuple(sorted(set(PORTS) - set(pair)))


def verify_coverage(size, singleton, verified, stats):
    spectrum = {actual for actual, _, _, _ in verified}
    inner = spectrum & INTERIORS
    convex = spectrum & CONVEX
    mutual = {(a, b) for a, b in PORT_PAIRS if singleton[a] == b and singleton[b] == a}

    require(len(convex) >= 2, "fewer than two convex order types")
    require(convex == CONVEX or inner == INTERIORS, "misses both a convex and an interior type")
    if size == 4 and mutual:
        stats["mutual_profiles"] += 1
        require(any(open_frame for _, open_frame, _, _ in verified), "no open-frame witness")
        stats["mutual_open_profiles"] += 1
    else:
        require(inner == INTERIORS, "needs all four interior types")
    stats["all_interior_profiles"] += inner == INTERIORS
    stats["all_convex_profiles"] += convex == CONVEX
    stats["open_profiles"] += any(open_frame for _, open_frame, _, _ in verified)

    for interior, cycle in itertools.product(INTERIORS, CONVEX):
        require(bool(spectrum & {interior, cycle}), "one opposite-tail pair unavailable")
        stats["one_repeated_opposite_tails_type_checks"] += 1
    for interior in INTERIORS:
        for a, b in itertools.combinations(CONVEX, 2):
            require(bool(spectrum & {interior, a, b}), "one same-tail pair unavailable")
            stats["one_repeated_same_tail_extreme_type_checks"] += 1

    for pair in PORT_PAIRS:
        other = complement(pair)
        if 0 in pair:
            boundary = [
                cycle for cycle in convex
                if abs(cycle[1:].index(pair[0]) - cycle[1:].index(pair[1])) % 2
            ]
            require(bool(boundary), f"cannot place both same-tail pairs {pair}, {other}")
            stats["two_repeated_both_same_tail_checks"] += 1

        if any(("interior", i) in inner for i in pair):
            stats["two_repeated_mixed_actual_interior_checks"] += 1
        else:
            require(size == 4 and other in mutual, f"missing interior and corner for {pair}")
            require(
                any(
                    determinant(crossing[other], points[pair[0]], points[pair[1]]) != 0
                    for _, _, crossing, points in verified
                ),
                "could not independently exhibit a corner off the other pair's line",
            )
            stats["two_repeated_mixed_existing_corner_checks"] += 1


def audit(table):
    require(isinstance(table, dict) and set(table) == {"4", "5"}, "wrong shores")
    result = {}
    for size, total in TOTAL_WITNESSES.items():
        by_profile = table[str(size)]
        neighbors = old_neighbors(size)
        expected = profiles(size, neighbors)
        require(isinstance(by_profile, dict), "expected profile dictionaries")
        missing = expected - set(by_profile)
        unexpected = set(by_profile) - expected
        require(
            not missing and not unexpected,
            f"{size} supports: missing profiles {sorted(missing)}, unexpected {sorted(unexpected)}",
        )
        stats, counts, histogram = Counter(), Counter(), Counter()
        for key, records in sorted(by_profile.items()):
            singleton = tuple(map(int, key[:4]))
            mate = int(key[4]) if size == 5 else None
            try:
                require(isinstance(records, list) and records, "empty profile")
                verified = [
                    verify_placement(record, size, neighbors, singleton, mate)
                    for record in records
                ]
                actual_types = [actual for actual, _, _, _ in verified]
                require(len(set(actual_types)) == len(records), "duplicate type")
                verify_coverage(size, singleton, verified, stats)
            except ValueError as error:
                raise ValueError(f"{size} supports, profile {key}: {error}") from error
            counts.update(actual_types)
            histogram[len(records)] += 1
        require(counts.total() == total, f"{size} supports: wrong published witness count")
        result[str(size)] = {
            "profiles": len(expected),
            "witnesses": total,
            "witnesses_per_profile_histogram": dict(sorted(histogram.items())),
            "type_counts": {" ".join(map(str, key)): counts[key] for key in sorted(TYPES)},
            "coverage": dict(sorted(stats.items())),
        }
    return result


def negative_controls(table):
    size = "4"
    key = sorted(table[size])[0]
    errors = {}

    def check(label, bad_table, expected_fragment):
        try:
            audit(bad_table)
        except ValueError as error:
            require(expected_fragment in str(error), f"wrong failure for {label}: {error}")
            errors[label] = str(error)
        else:
            raise ValueError(f"negative control survived: {label}")

    bad_table = copy.deepcopy(table)
    del bad_table[size][key]
    check("removed_profile", bad_table, "missing profiles")
    bad_table = copy.deepcopy(table)
    wheel_key = next(key for key, records in sorted(table["5"].items()) if len(records) == 7)
    wheel_records = bad_table["5"][wheel_key]
    convex_index = next(i for i, record in enumerate(wheel_records) if record[0][0] == "convex")
    del wheel_records[convex_index]
    # Removing this witness can still meet the geometric coverage properties.
    # The exact count prevents a partial, differently documented table passing.
    check("removed_record", bad_table, "wrong published witness count")
    bad_table = copy.deepcopy(table)
    original = tuple(bad_table[size][key][0][0])
    bad_table[size][key][0][0] = list(sorted(TYPES - {original})[0])
    check("falsified_type", bad_table, "reconstructed")
    bad_table = copy.deepcopy(table)
    bad_table[size][key][0][1][1] = bad_table[size][key][0][1][0]
    check("parallel_supports", bad_table, "parallel or coincident")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("--negative-controls", action="store_true")
    args = parser.parse_args()
    raw = args.certificates.read_bytes()
    certificate_table = json.loads(raw, object_pairs_hook=unique_object)
    result = {"certificate_sha256": hashlib.sha256(raw).hexdigest(), "shores": audit(certificate_table)}
    if args.negative_controls:
        result["negative_controls"] = negative_controls(certificate_table)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

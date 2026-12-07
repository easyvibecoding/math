"""Check distant port type coverage using only the validated port-coordinate table."""

import argparse
import functools
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

import check_ports as ports


ORIGIN = (0, 0)


def cross(a, b):
    return ports.determinant(ORIGIN, a, b)


def cycle_type(cycle):
    start = cycle.index(0)
    cycle = tuple(cycle[start:] + cycle[:start])
    return ("convex", *min(cycle, (0, *reversed(cycle[1:]))))


def angle_order(vectors):
    def upper_half(ray):
        x, y = ray
        return y > 0 or (y == 0 and x > 0)

    def compare(i, j):
        a, b = vectors[i], vectors[j]
        if upper_half(a) != upper_half(b):
            return -1 if upper_half(a) else 1
        sign = cross(a, b)
        if sign == 0:
            return 0
        return -1 if sign > 0 else 1

    return sorted(ports.PORTS, key=functools.cmp_to_key(compare))


def angular_gaps(vectors, cycle):
    return [
        cross(vectors[a], vectors[b])
        for a, b in itertools.pairwise(cycle + cycle[:1])
    ]


def ray_types(vectors):
    """Affine types of four far points on distinct rays, with independent radii.

    Enclosing case. An angular gap exceeds pi iff its cross product is negative.
    If none does, zero is always interior to the hull, so the only convex order
    is the angular cycle. Equal Euclidean radii make it strict. A label can be
    inside its partners exactly when those three rays also enclose zero. If they
    enclose, make the omitted point sufficiently close to zero.

    Open case. Choose an axis x>0 on every ray. The positive-chart projectivity
    (x, y) to (y/x, 1/x) gives four ordered abscissas and arbitrary positive
    ordinates. Only the two middle labels can be interior, and each is attainable
    by choosing it within the triangle of the other three. The two convex orders
    result from putting both middle labels on one convex chain (e.g. a parabola)
    or putting one on each side of the extreme-points segment.
    """
    cycle = angle_order(vectors)
    gaps = angular_gaps(vectors, cycle)
    ports.require(0 not in gaps, "parallel ray pair")
    outside = [i for i, gap in enumerate(gaps) if gap < 0]
    if outside:
        ports.require(len(outside) == 1, "expected one angular gap larger than pi")
        split = outside[0] + 1
        a, b, c, d = cycle[split:] + cycle[:split]
        return True, {
            cycle_type([a, b, c, d]),
            cycle_type([a, b, d, c]),
            ("interior", b),
            ("interior", c),
        }

    result = {cycle_type(cycle)}
    for removed in ports.PORTS:
        others = [i for i in cycle if i != removed]
        if all(gap > 0 for gap in angular_gaps(vectors, others)):
            result.add(("interior", removed))
    ports.require(len(result) == 3, "expected two distinct interior choices")
    return False, result


def waiting_rays(record, neighbors, singleton):
    _, slopes, offsets, _ = record
    slopes, offsets = tuple(map(ports.rational, slopes)), tuple(map(ports.rational, offsets))

    def mark(i, j):
        return (offsets[j] - offsets[i]) / (slopes[i] - slopes[j])

    directions = []
    for i in ports.PORTS:
        threshold = max(mark(i, j) for j in neighbors[i] - {singleton[i]})
        sign = 1 if mark(i, singleton[i]) > threshold else -1
        directions.append((sign, sign * slopes[i]))
    return directions


def wheel_automorphisms():
    non_edges = {(0, 1), (2, 3)}
    return [
        permutation + (4,)
        for permutation in itertools.permutations(ports.PORTS)
        if {
            tuple(sorted((permutation[a], permutation[b])))
            for a, b in non_edges
        } == non_edges
    ]


def relabel_wheel_profile(key, permutation):
    digits = tuple(map(int, key))
    relabeled = [None] * 5
    for i in ports.PORTS:
        relabeled[permutation[i]] = permutation[digits[i]]
    block = {permutation[0], permutation[digits[4]]}
    if 0 not in block:
        block = set(ports.PORTS) - block
    relabeled[-1] = (block - {0}).pop()
    return "".join(map(str, relabeled))


def relabel_type(actual, permutation):
    name, *labels = actual
    relabeled = [permutation[i] for i in labels]
    return (name, relabeled[0]) if name == "interior" else cycle_type(relabeled)


def spectra(raw, size):
    neighbors = ports.old_neighbors(size)
    open_profiles = set()
    result = {}
    for key, records in raw.items():
        singleton = tuple(map(int, key[:4]))
        current = set()
        for record in records:
            open_frame, candidates = ray_types(waiting_rays(record, neighbors, singleton))
            if open_frame:
                open_profiles.add(key)
            current.update(candidates)
        result[key] = current
    return open_profiles, result


def distinct_opposite_frames():
    # A rotation makes all four axes nonvertical. Cross-product signs depend
    # only on their slope order and each chosen direction along its own axis.
    return [
        ray_types([(sign, sign * slope) for sign, slope in zip(signs, slopes)])[1]
        for slopes in itertools.permutations(ports.PORTS)
        for signs in itertools.product((-1, 1), repeat=4)
    ]


def audit_rays(raw):
    open_k4, k4 = spectra(raw["4"], 4)
    open_wheel, wheel = spectra(raw["5"], 5)
    residual = {
        4: {key: spectrum for key, spectrum in k4.items() if key not in open_k4},
        5: {key: spectrum for key, spectrum in wheel.items() if key not in open_wheel},
    }
    extreme_source = [
        {interior, a, b}
        for interior in ports.INTERIORS
        for a, b in itertools.combinations(ports.CONVEX, 2)
    ]
    extreme_count = 0
    for by_key in residual.values():
        for key, actual in by_key.items():
            for desired in extreme_source:
                ports.require(bool(actual & desired), f"no compatible enclosing ray type for {key}")
                extreme_count += 1

    wheel_with_symmetry = {key: set() for key in wheel}
    for key, candidates in wheel.items():
        for permutation in wheel_automorphisms():
            other = relabel_wheel_profile(key, permutation)
            wheel_with_symmetry[other].update(
                relabel_type(candidate, permutation) for candidate in candidates
            )
    for key, actual in wheel_with_symmetry.items():
        ports.require(len(actual) >= 5, f"fewer than five distant wheel types in {key}")

    frames = distinct_opposite_frames()
    for key, actual in residual[4].items():
        for desired in frames:
            ports.require(bool(actual & desired), f"incompatible distant matching frame for {key}")
    return {
        "open_profiles_from_records": {"K4": len(open_k4), "wheel": len(open_wheel)},
        "one_repeated_both_arrows_open_enclosing_spectrum_checks": extreme_count,
        "one_repeated_both_arrows_open_highlight": {
            key: sorted(actual)
            for key, actual in residual[5].items()
            if len(actual & ports.CONVEX) < 2
        },
        "all_distinct_wheel_ray_type_histogram_from_records": dict(Counter(map(len, wheel.values()))),
        "all_distinct_wheel_records_with_fewer_than_five_types": [
            key for key in sorted(wheel) if len(wheel[key]) < 5
        ],
        "all_distinct_wheel_ray_type_histogram_after_relabeling": dict(
            Counter(map(len, wheel_with_symmetry.values()))
        ),
        "all_distinct_K4_no_mutual_profiles": len(residual[4]),
        "all_distinct_K4_no_mutual_opposite_checks": len(residual[4]) * len(frames),
        "K4_representative_sampled_ray_types": {key: sorted(k4[key]) for key in ("1230", "1200")},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    args = parser.parse_args()
    raw = args.certificates.read_bytes()
    table = json.loads(raw, object_pairs_hook=ports.unique_object)
    ports.audit(table)
    report = {"certificate_sha256": hashlib.sha256(raw).hexdigest(), **audit_rays(table)}
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

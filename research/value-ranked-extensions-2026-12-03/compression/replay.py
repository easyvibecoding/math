"""Exact finite checks of the directional class and mixed-ball decoder."""

import itertools
import json
import math
from functools import reduce
from operator import xor


def distance(left, right):
    return max((left & ~right).bit_count(), (right & ~left).bit_count())


def all_queries(n, radius):
    return [mask for mask in range(1 << n) if mask.bit_count() <= radius]


def observed_diameter(n, radius, left, right):
    return max(
        abs((left & query).bit_count() - (right & query).bit_count())
        for query in all_queries(n, radius)
    )


def checked_anchor_types():
    checked = {"anchors": 0, "extensions": 0, "disjoint_full_pairs": 0}
    for n in range(1, 8):
        for diameter in range(1, min(n, 3) + 1):
            for common_size in range(n - diameter + 1):
                for second_size in range(min(diameter, n - diameter - common_size) + 1):
                    # Normalize only by a permutation of the four coordinate regions.
                    common = (1 << common_size) - 1
                    first = ((1 << diameter) - 1) << common_size
                    second = ((1 << second_size) - 1) << (common_size + diameter)
                    core = first | second
                    outside = ((1 << n) - 1) & ~(common | core)
                    left = common | first
                    right = common | second
                    checked["anchors"] += 1
                    full = []
                    for candidate in range(1 << n):
                        if max(distance(left, candidate), distance(right, candidate)) > diameter:
                            continue
                        checked["extensions"] += 1
                        missing = common & ~candidate
                        added = outside & candidate
                        pattern = candidate & core
                        assert (missing | added).bit_count() <= diameter
                        if (missing | added).bit_count() == diameter:
                            full.append((candidate, missing, added, pattern))
                    for x, y in itertools.combinations(full, 2):
                        x_word, x_missing, x_added, x_pattern = x
                        y_word, y_missing, y_added, y_pattern = y
                        if x_missing & y_missing or x_added & y_added:
                            continue
                        checked["disjoint_full_pairs"] += 1
                        assert (x_word & ~y_word).bit_count() == (
                            y_missing.bit_count() + x_added.bit_count()
                            + (x_pattern & ~y_pattern).bit_count()
                        )
                        assert (y_word & ~x_word).bit_count() == (
                            x_missing.bit_count() + y_added.bit_count()
                            + (y_pattern & ~x_pattern).bit_count()
                        )
                        same_type = x_missing.bit_count() == y_missing.bit_count() and (
                            x_pattern == y_pattern
                        )
                        assert (distance(x_word, y_word) <= diameter) == same_type
    return checked


def checked_mixed_balls():
    pair_count = 0
    for n in range(2, 8):
        center = (1 << (n // 2)) - 1
        for tolerance in range(1, min(n, 3) + 1):
            for deletions in range(tolerance + 1):
                additions = tolerance - deletions
                words = [
                    word for word in range(1 << n)
                    if (center & ~word).bit_count() <= deletions
                    and (word & ~center).bit_count() <= additions
                ]
                assert len(words) == (
                    sum(math.comb(center.bit_count(), j) for j in range(deletions + 1))
                    * sum(math.comb(n - center.bit_count(), j) for j in range(additions + 1))
                )
                for left, right in itertools.combinations(words, 2):
                    actual = observed_diameter(n, tolerance + 1, left, right)
                    assert actual <= tolerance
                    assert actual == min(distance(left, right), tolerance + 1)
                    pair_count += 1

    center, left, right = 0b0011, 0b0000, 0b1111
    assert all((word ^ center).bit_count() == 2 for word in (left, right))
    assert observed_diameter(4, 3, left, right) == 3
    exception_family = (1, 2, 7, 12)
    assert all(distance(left, right) <= 2 for left, right in itertools.combinations(exception_family, 2))
    assert not any(
        all((c & ~word).bit_count() <= u and (word & ~c).bit_count() <= 2 - u
            for word in exception_family)
        for c in range(1 << 4)
        for u in range(3)
    )

    return {
        "compatible_pairs": pair_count,
        "unsplit_radius_two_counterexample": [center, left, right],
        "single_mixed_ball_counterexample": exception_family,
    }


def hamming_center(word, start, length):
    check_bits = (length + 1).bit_length() - 1
    prefix_length = (1 << check_bits) - 1
    syndrome = reduce(
        xor, (j + 1 for j in range(prefix_length) if word & (1 << (start + j))), 0
    )
    if syndrome == 0:
        return word
    return word ^ (1 << (start + syndrome - 1))


def checked_decoder():
    checks = 0
    for n in range(1, 9):
        for tolerance in range(1, min(n, 4) + 1):
            width, remainder = divmod(n, tolerance)
            for word in range(1 << n):
                center = word
                start = 0
                for block in range(tolerance):
                    length = width + (block < remainder)
                    center = hamming_center(center, start, length)
                    start += length
                assert (center ^ word).bit_count() <= tolerance
                deletions = (center & ~word).bit_count()
                additions = tolerance - deletions
                for query in all_queries(n, tolerance + 1):
                    # Double both estimates and actual counts, avoiding floating point.
                    estimate_twice = 2 * (query & center).bit_count() + additions - deletions
                    true_twice = 2 * (query & word).bit_count()
                    assert abs(true_twice - estimate_twice) <= tolerance
                    checks += 1
    return checks


def main():
    results = {
        "anchor_types": checked_anchor_types(),
        "mixed_balls": checked_mixed_balls(),
        "decoder_checks": checked_decoder(),
    }
    print(json.dumps(results, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

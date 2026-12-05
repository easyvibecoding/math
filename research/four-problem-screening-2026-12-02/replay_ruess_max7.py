"""Independently replay a public symmetrized pair-max identity."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import gcd, lcm
import json
from pathlib import Path
import sys


def normalize(delta):
    terms = tuple(sorted((i, value) for i, value in delta.items() if value))
    if not terms:
        return (), 0
    signed_gcd = gcd(*(value for _, value in terms))
    if terms[0][1] < 0:
        signed_gcd = -signed_gcd
    return tuple((i, value // signed_gcd) for i, value in terms), signed_gcd


def pair_index(pair, order, positions):
    a, b = sorted((order[pair[0] - 1], order[pair[1] - 1]))
    return positions[a, b]


def aggregate(data):
    n = data["n"]
    pairs = list(combinations_with_replacement(range(n), 2))
    positions = {pair: index for index, pair in enumerate(pairs)}
    integers = Counter()
    gates = Counter()
    denominator = lcm(*(Fraction(term["coefficient"]).denominator for term in data["terms"]))
    terms = [
        (int(denominator * Fraction(term["coefficient"])), *term["pair"])
        for term in data["terms"]
    ]
    for order in permutations(range(n)):
        for coefficient, left, right in terms:
            a = Counter(pair_index(p, order, positions) for p in left)
            b = Counter(pair_index(p, order, positions) for p in right)
            difference = a.copy()
            difference.subtract(b)
            row, orientation = normalize(difference)
            base = a if orientation < 0 else b
            for i, count in base.items():
                integers[i] += coefficient * count
            if orientation:
                gates[row] += coefficient * abs(orientation)
    return pairs, integers, gates, denominator


def check_sorted_cone(data, pairs, affine, gates, denominator):
    n = data["n"]
    linear = [0] * n
    for i, coefficient in affine.items():
        linear[pairs[i][1]] += coefficient
    mixed = Counter()
    for form, coefficient in gates.items():
        if not coefficient:
            continue
        in_order = Counter()
        for i, c in form:
            in_order[pairs[i][1]] += c
        row, orientation = normalize(in_order)
        if not row:
            continue
        assert sum(c for _, c in row) == 0
        if orientation < 0:
            for j, c in row:
                linear[j] += orientation * coefficient * c
        by_index = dict(row)
        gaps = [sum(by_index.get(i, 0) for i in range(j, n)) for j in range(1, n)]
        multiplier = abs(orientation) * coefficient
        if min(gaps) >= 0:
            for j, c in row:
                linear[j] += multiplier * c
        elif max(gaps) > 0:
            mixed[row] += multiplier
    assert all(c == 0 for c in mixed.values())
    assert linear == [0] * (n - 1) + [denominator], linear
    return len(mixed)


def main(path):
    data = json.loads(Path(path).read_text())
    assert data["n"] >= 2 and data["terms"]
    pairs, affine, gates, denominator = aggregate(data)
    residual = check_sorted_cone(data, pairs, affine, gates, denominator)
    divisor = gcd(denominator, *affine.values(), *gates.values())
    print(json.dumps({
        "inputs": data["n"],
        "orbit_representatives": len(data["terms"]),
        "original_common_denominator": denominator,
        "cleared_integer_output_multiplier": denominator // divisor,
        "nonzero_pair_max_rows": sum(c != 0 for c in affine.values()),
        "nonzero_second_layer_rows": sum(c != 0 for c in gates.values()),
        "mixed_hinges_cancelled_on_sorting_cone": residual,
    }, indent=2))


if __name__ == "__main__":
    main(sys.argv[1])

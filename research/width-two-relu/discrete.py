#!/usr/bin/env python3
"""The four-layer digit update and the finite radix-four domain check."""

import argparse
import json
from fractions import Fraction as Q


def subset_sum_network(weights: list[int], target: int) -> dict:
    if target < 0 or any(weight < 0 for weight in weights):
        raise ValueError("Subset Sum inputs must be nonnegative integers")
    eta = Q(1, 2 * (1 + sum(weights)))
    layers = []
    n = len(weights)
    for i, weight in enumerate(weights, 1):
        gamma = eta * Q(weight, 4 ** (n - i))
        layers.extend([
            [[1, 0, 0], [str(8 - 4 * gamma), 0, str(2 * gamma - 4)]],
            [[1, 0, 0], [0, -1, str(2 - gamma)]],
            [[4, 1, str(gamma - 3)], [4, 1, str(gamma - 4)]],
            [[1, -1, 0], [0, 0, 0]],
        ])
    return {"hidden": layers, "output": [1, 0, str(-eta * target)]}


def compare_extreme(prefix: Q, place: Q, fill: Q, n: int, bound: Q) -> int:
    """Compare prefix + fill * (place - 4**(-n)) to bound without expanding 4**n."""
    ratio = (prefix + fill * place - bound) / fill
    if ratio <= 0:
        return -1
    numerator, denominator = ratio.as_integer_ratio()
    left_bits = numerator.bit_length() + 2 * n
    right_bits = denominator.bit_length()
    if left_bits != right_bits:
        return 1 if left_bits > right_bits else -1

    # Equality of bit lengths bounds the shift by the size of denominator.
    left = numerator << (2 * n)
    return (left > denominator) - (left < denominator)


def is_code(value: Q, n: int) -> bool:
    if n == 0:
        return value == 0
    denominator = value.denominator
    if denominator.bit_length() != 2 * n + 1 or denominator & (denominator - 1):
        return False
    remaining = value.numerator
    for _ in range(n):
        remaining, digit = divmod(remaining, 4)
        if digit not in (1, 3):
            return False
    return remaining == 0


def interval_has_code(lower: Q, upper: Q, n: int) -> bool:
    """Test whether a closed rational interval intersects D_n in polynomial time."""
    if n < 0:
        raise ValueError("digit count must be nonnegative")
    if lower > upper:
        return False
    if lower == upper:
        return is_code(lower, n)

    depth, place = 0, Q(1)
    candidates = [Q(0)]
    while candidates:
        containing = None
        for prefix in candidates:
            lo_to_lower = compare_extreme(prefix, place, Q(1, 3), n, lower)
            hi_to_upper = compare_extreme(prefix, place, Q(1), n, upper)
            if lo_to_lower >= 0:
                if compare_extreme(prefix, place, Q(1, 3), n, upper) <= 0:
                    return True
            elif hi_to_upper <= 0:
                if compare_extreme(prefix, place, Q(1), n, lower) >= 0:
                    return True
            else:
                # Both ends are outside but the hull strictly contains the query.
                # The two child hulls are disjoint, so there is at most one such prefix.
                containing = prefix

        if containing is None or depth == n:
            return False
        depth += 1
        place /= 4
        candidates = [containing + digit * place for digit in (1, 3)]
    return False


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int)
    parser.add_argument("weights", nargs="*", type=int)
    args = parser.parse_args()
    print(json.dumps(subset_sum_network(args.weights, args.target), indent=2))


if __name__ == "__main__":
    main()

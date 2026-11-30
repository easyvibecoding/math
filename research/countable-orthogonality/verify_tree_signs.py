"""Check finite instances of the tree encoding using exact rational arithmetic."""

import json
from fractions import Fraction
from itertools import product


def interval_product(x, digit):
    return (x - digit) * (x - digit - 1)


def weighted_sum(coefficients, weights):
    return sum(c * z**2 for c, z in zip(coefficients, weights, strict=True))


def positive_weights(coefficients, index):
    weights = [1] * len(coefficients)
    rest = sum(c for j, c in enumerate(coefficients) if j != index)
    while rest + weights[index] ** 2 * coefficients[index] <= 0:
        weights[index] *= 2
    return weights


def verify_words():
    matched, avoided, negative_weight_cases, largest_weight = 0, 0, 0, 0
    for length in range(1, 4):
        words = list(product(range(4), repeat=length))
        for branch_prefix, forbidden in product(words, repeat=2):
            x = [Fraction(2 * digit + 1, 2) for digit in branch_prefix]
            coefficients = [
                interval_product(a, digit) for a, digit in zip(x, forbidden, strict=True)
            ]
            different = [i for i in range(length) if branch_prefix[i] != forbidden[i]]
            assert all(coefficients[i] > 0 if i in different else coefficients[i] < 0
                       for i in range(length))
            if different:
                z = positive_weights(coefficients, different[0])
                assert all(w > 0 for w in z)
                assert weighted_sum(coefficients, z) > 0
                avoided += 1
                largest_weight = max(largest_weight, max(z))
            else:
                matched += 1
                for z in product(range(1, 4), repeat=length):
                    assert weighted_sum(coefficients, z) < 0
                    negative_weight_cases += 1
    return {
        "matched_prefixes": matched,
        "nonmatching_prefixes": avoided,
        "negative_weight_cases": negative_weight_cases,
        "largest_positive_witness_weight": largest_weight,
    }


def verify_finite_thresholds():
    cutoffs = [1, 4, 16, 64, 256]
    for cutoff in cutoffs:
        # Put x beyond the constrained intervals, as in the finite-set argument.
        x = Fraction(2 * cutoff + 5, 2)
        for digit in range(cutoff + 1):
            assert x - digit > 0
            assert interval_product(x, digit) > 0
        # For this same x a forbidden word at its floor would break the infinite system.
        assert interval_product(x, x.numerator // x.denominator) < 0
    return {"cutoffs": cutoffs, "positive_thresholds_checked": sum(k + 1 for k in cutoffs)}


def verify_small_positive_terms():
    powers = [4, 8, 16, 24]
    witness_weights = []
    for power in powers:
        x = [Fraction(1, 2), 1 + Fraction(1, 2**power), Fraction(1, 2)]
        coefficients = [interval_product(value, 0) for value in x]
        assert weighted_sum(coefficients, [1, 1, 1]) < 0
        z = positive_weights(coefficients, 1)
        assert weighted_sum(coefficients, z) > 0
        witness_weights.append(z[1])
    return {"offset_denominator_powers_of_two": powers, "witness_weights": witness_weights}


if __name__ == "__main__":
    print(json.dumps({
        "arithmetic": "fractions.Fraction",
        "words": verify_words(),
        "small_positive_terms": verify_small_positive_terms(),
        "finite_thresholds": verify_finite_thresholds(),
    }, indent=2))

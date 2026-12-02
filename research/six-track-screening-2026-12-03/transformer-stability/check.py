"""Check a shared-input two-head LayerNorm certificate using exact rationals."""

import argparse
from copy import deepcopy
from fractions import Fraction
from itertools import zip_longest
import json
from pathlib import Path


FORMAT = "shared-scalar-two-position-postnorm-v1"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_fields(fields):
    result = {}
    for key, value in fields:
        require(key not in result, f"duplicate field {key!r}")
        result[key] = value
    return result


def keys(record, required):
    require(isinstance(record, dict) and set(record) == set(required), "unexpected record fields")


def rational(value):
    require(isinstance(value, str), "rationals must be JSON strings")
    return Fraction(value)


def interval(values):
    require(isinstance(values, list) and len(values) == 2, "expected an interval pair")
    low, high = map(rational, values)
    require(low <= high, "reversed interval")
    return low, high


def poly_add(a, b):
    return tuple(x + y for x, y in zip_longest(a, b, fillvalue=0))


def poly_mul(a, b):
    product = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            product[i + j] += x * y
    return tuple(product)


def poly_scale(a, constant):
    return tuple(constant * x for x in a)


def verify_shared_gap_identity():
    # With u = exp(-t), let A = 1 + u, B = 1 - u, C = 1 + u².
    # Since d = B/A, clearing denominators in the doubling identity
    # gives (u-u²) 2A(A²+B²) = B(A²-B²) A C. All denominators are positive.
    a, b, c = (1, 1), (1, -1), (1, 0, 1)
    aa, bb = poly_mul(a, a), poly_mul(b, b)
    left = poly_mul((0, 1, -1), poly_scale(poly_mul(a, poly_add(aa, bb)), 2))
    right = poly_mul(poly_mul(b, poly_add(aa, poly_scale(bb, -1))), poly_mul(a, c))
    require(not any(poly_add(left, poly_scale(right, -1))), "invalid logistic doubling identity")
    # For v = |d| in [0,1] the RHS is a sum of nonnegative terms.
    u, w, one_minus_twice = (0, 1), (1, -1), (1, -2)
    cubes = poly_add(poly_mul(poly_mul(u, u), u), poly_mul(poly_mul(w, w), w))
    proof = poly_add(poly_mul(one_minus_twice, one_minus_twice), poly_mul(u, cubes))
    require(proof == (1, -3, 1, 3, 0), "invalid nonnegative polynomial certificate")


def exp_bounds(x, degree):
    """Enclose exp(x) by a Taylor sum and a geometric-tail bound."""
    if x < 0:
        lower, upper = exp_bounds(-x, degree)
        return 1 / upper, 1 / lower
    total = term = Fraction(1)
    for power in range(1, degree + 1):
        term *= x / power
        total += term
    first_omitted = term * x / (degree + 1)
    ratio_bound = x / (degree + 2)
    require(ratio_bound < 1, "series degree is too low for the requested exponent")
    return total, total + first_omitted / (1 - ratio_bound)


def logistic_bounds(x, degree):
    lower, upper = exp_bounds(-x, degree)
    return 1 / (1 + upper), 1 / (1 + lower)


def negative_numerator(residual, first, second, competitor, degree):
    require(type(competitor) is int and competitor in (1, 2), "invalid competitor class")
    first_upper = logistic_bounds(first, degree)[1]
    second_lower = logistic_bounds(second, degree)[0]
    upper = residual[0] + first_upper - second_lower - residual[competitor]
    require(upper < 0, "the proposed point has no certified negative margin")
    return upper


def uniform_margin(residual, epsilon, threshold, radius):
    shared_gap = Fraction(1, 6)
    center_bounds = [(residual[0] - shared_gap, residual[0] + shared_gap)]
    center_bounds.extend((value, value) for value in residual[1:])
    bounds = [(lower - radius, upper + radius) for lower, upper in center_bounds]
    # Var = mean(z_i²) - mean(z_i)², so the second moment bounds Var.
    denominator_squared = epsilon + sum(max(lo ** 2, hi ** 2) for lo, hi in bounds) / 3
    gaps = [bounds[0][0] - hi for _, hi in bounds[1:]]
    for gap in gaps:
        require(gap > 0 and gap ** 2 > threshold ** 2 * denominator_squared,
                "shared interval does not certify the claimed strict margin")
    return list(map(str, gaps)), str(denominator_squared)


def check(certificate):
    keys(certificate, (
        "format", "input", "key_scale", "residual", "epsilon", "target_margin",
        "additive_coordinate_radius", "series_degree", "independent_box", "sparse_edit",
    ))
    require(certificate["format"] == FORMAT, "unsupported certificate format")
    input_low, input_high = interval(certificate["input"])
    scale_low, scale_high = interval(certificate["key_scale"])
    require(1 <= scale_low <= scale_high <= 2, "key scale falls outside the shared-gap lemma")
    vector = certificate["residual"]
    require(isinstance(vector, list) and len(vector) == 3, "expected three residual coordinates")
    residual = tuple(map(rational, vector))
    epsilon, threshold = map(rational, (certificate["epsilon"], certificate["target_margin"]))
    require(epsilon > 0 and threshold > 0, "epsilon and strict target margin must be positive")
    radius = rational(certificate["additive_coordinate_radius"])
    require(radius >= 0, "additive branch radius must be nonnegative")
    degree = certificate["series_degree"]
    require(type(degree) is int and 1 <= degree <= 64, "series degree must be an integer from 1 to 64")

    verify_shared_gap_identity()
    gaps, squared_denominator_upper = uniform_margin(residual, epsilon, threshold, 0)
    edited_gaps, edited_denominator_upper = uniform_margin(residual, epsilon, threshold, radius)

    box = certificate["independent_box"]
    keys(box, ("first_input", "second_input", "key_scale", "competitor"))
    first, second, scale = map(rational, (box["first_input"], box["second_input"], box["key_scale"]))
    require(input_low <= first <= input_high and input_low <= second <= input_high,
            "box witness must be realized separately by both heads")
    require(scale_low <= scale <= scale_high, "box witness must use an allowed key scale")
    box_upper = negative_numerator(residual, first, scale * second, box["competitor"], degree)

    edit = certificate["sparse_edit"]
    keys(edit, ("input", "key_scale", "competitor"))
    point, changed_scale = map(rational, (edit["input"], edit["key_scale"]))
    require(input_low <= point <= input_high, "edited point outside the input domain")
    require(not scale_low <= changed_scale <= scale_high, "edited key scale must be outside the certified range")
    edit_upper = negative_numerator(residual, point, changed_scale * point, edit["competitor"], degree)
    return {
        "strict_margin_both_competitors": str(threshold),
        "centered_gap_numerator_lower": gaps,
        "squared_denominator_upper": squared_denominator_upper,
        "additive_coordinate_radius": str(radius),
        "with_additive_gap_numerator_lower": edited_gaps,
        "with_additive_squared_denominator_upper": edited_denominator_upper,
        "separate_heads": "inconclusive",
        "box_spurious_numerator_upper": str(box_upper),
        "edited_numerator_upper": str(edit_upper),
    }


def self_test(certificate):
    corruptions = (
        {"key_scale": ["0", "2"]},
        {"target_margin": "1"},
        {"epsilon": "0"},
        {"additive_coordinate_radius": "1/10"},
        {"independent_box": {**certificate["independent_box"], "first_input": "1"}},
        {"sparse_edit": {**certificate["sparse_edit"], "input": "0"}},
    )
    for changed in corruptions:
        corrupted = deepcopy(certificate)
        corrupted.update(changed)
        try:
            check(corrupted)
        except ValueError:
            continue
        raise ValueError(f"tampered certificate accepted: {changed}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    try:
        certificate = json.loads(args.certificate.read_text(encoding="utf-8"),
                                 object_pairs_hook=unique_fields)
        output = check(certificate)
        if args.self_test:
            self_test(certificate)
            output["tampered_records_rejected"] = 6
    except (ArithmeticError, OSError, ValueError) as error:
        parser.exit(1, f"certificate rejected: {error}\n")
    print(json.dumps(output, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

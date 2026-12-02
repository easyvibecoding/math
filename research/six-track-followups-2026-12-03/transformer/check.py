#!/usr/bin/env python3
"""Replay the rational bounds in the two-normalization margin proof."""

import argparse
from fractions import Fraction as Q
import json
from math import factorial, isqrt
from pathlib import Path


C = Q(1, 16)
D = Q(3, 64)
EPSILON = Q(1, 16)


def require(condition, description):
    if not condition:
        raise ValueError(description)


def bounds_for_e(degree):
    lower = sum((Q(1, factorial(n)) for n in range(degree + 1)), Q(0))
    first_omitted = Q(1, factorial(degree + 1))
    return lower, lower + first_omitted / (1 - Q(1, degree + 2))


def sigmoid_of_exp(value):
    return value / (1 + value)


def sqrt_bounds(value):
    scale = 10**12
    floor = isqrt(value.numerator * scale**2 // value.denominator)
    return Q(floor, scale), Q(floor + 1, scale)


def variance1(z):
    return Q(2, 9) * (z**2 - C * z + C**2)


def verify():
    e_lo, e_hi = bounds_for_e(12)
    require(e_hi < Q(11, 4), "cannot bound the doubling-gap monotonicity interval")
    d_hi = Q(7, 15)
    require((2 * d_hi) ** 2 + d_hi**4 < 1, "doubling-gap derivative sign check failed")

    zstar_lo = Q(1, 4) + sigmoid_of_exp(e_lo) - sigmoid_of_exp(e_hi**2)
    zstar_hi = Q(1, 4) + sigmoid_of_exp(e_hi) - sigmoid_of_exp(e_lo**2)
    z_min, z_max = Q(1, 10), Q(2, 5)
    require(z_min < zstar_lo <= zstar_hi < Q(101, 1000), "endpoint enclosure failed")

    root_lo, root_hi = sqrt_bounds(variance1(zstar_lo) + EPSILON)
    _, root_final_hi = sqrt_bounds(variance1(zstar_hi) + EPSILON)
    require(root_lo > 0 and root_lo <= root_hi, "invalid normalization enclosure")
    radius_lo = (zstar_lo - D) / root_final_hi
    radius_hi = (zstar_hi - D) / root_lo
    radius_decimals = Q(21068, 100000), Q(21069, 100000)
    require(radius_decimals[0] < radius_lo <= radius_hi < radius_decimals[1],
            "claimed decimal bracket must enclose the exact threshold")

    safe = Q(1, 5)
    first_denom_cap = Q(51, 200)
    require(variance1(z_min) + EPSILON < first_denom_cap**2, "qualified first-side bound failed")
    require((z_min - D) / first_denom_cap == Q(5, 24), "wrong exact first margin bound")
    first_variance_cap = variance1(z_max)
    second_squared_denom_cap = (
        first_variance_cap / (first_variance_cap + EPSILON)
        + Q(2, 9) * safe**2 + EPSILON
    )
    second_denom_cap = Q(13, 20)
    require(z_min > 5 * C / 4, "adverse edit cross term may increase variance")
    require(second_squared_denom_cap < second_denom_cap**2, "second denominator bound failed")
    margin = (Q(5, 24) - safe) / second_denom_cap
    require(margin == Q(1, 78) and safe < radius_lo, "safe strict margin check failed")

    box_bottom = Q(1, 2) - zstar_hi
    require(variance1(box_bottom) + EPSILON > Q(3, 10) ** 2, "box denominator bound failed")
    box_gap_cap = (zstar_hi - D) / Q(3, 10) - safe
    require(box_gap_cap < 0, "interval product has no certified losing point")
    losing_edit = Q(11, 50)
    require(losing_edit > radius_hi, "submitted edited model need not flip")
    return {
        "safe_edit": str(safe),
        "strict_margin_both_competitors": str(margin),
        "threshold_rational_bracket": [str(value) for value in radius_decimals],
        "sharp_threshold_endpoint": {"t": 1, "key_scale": 2},
        "decoupled_interval": "inconclusive",
        "decoupled_gap_upper": str(box_gap_cap),
        "losing_edit_at_endpoint": str(losing_edit),
        "genuine_flip": True,
        "normalization_epsilon_both_layers": str(EPSILON),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    arguments = parser.parse_args()
    result = verify()
    if arguments.check is not None:
        require(result == json.loads(arguments.check.read_text()),
                "saved certificate differs from the exact replay")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

"""Recompute conditional coupling-tube budgets using exact fractions."""

import argparse
from fractions import Fraction
import json
from pathlib import Path


Q = Fraction
GAP = Q(2249, 10000)
CHIRAL_DIM = 30
PARENT_DIM = 4860
CHILDREN = 81


def hopping(tilt):
    return 4 * (tilt + tilt**2 / (2 * (1 - tilt / 3)))


def check_profile(rate, cap, tilt4, alpha4, tilt2, alpha2, patch, radius):
    m4 = tilt4 - rate
    m2 = tilt2 - rate
    delta4 = GAP - rate - hopping(tilt4)
    delta2 = GAP - rate - 2 * hopping(tilt2)
    assert Q(9, 40) - 2 * (cap + radius) / CHIRAL_DIM > GAP
    assert min(m4, m2, delta4, delta2) > 0
    assert 27 * GAP * (1 / m4 + m4) ** 4 / (
        4 * CHIRAL_DIM * delta4**3
    ) < alpha4**2
    assert (2 * PARENT_DIM / delta2) * ((2 + m2) / m2) ** 4 < alpha2

    # The copied one-particle block is the 81-by-81 matrix 1/81 in
    # each spin-color channel. Convex weights preserve the row bound.
    copied_row = [Q(1, CHILDREN)] * CHILDREN
    assert sum(copied_row) == 1
    quadratic_norm = 2 * radius / CHIRAL_DIM
    assert quadratic_norm == sum(copied_row) * 2 * radius / CHIRAL_DIM
    quartic_coefficient = Q(27, 4) * 4 * 9 * alpha4
    quartic_ratio = quartic_coefficient * (cap + radius)
    centered_ratio = 3 * alpha2 * quadratic_norm
    total = quartic_ratio + centered_ratio + patch
    max_radius = (1 - quartic_coefficient * cap - patch) / (
        quartic_coefficient + Q(3 * alpha2 * 2, CHIRAL_DIM)
    )
    assert 0 < radius < max_radius
    assert total < 1
    return {
        "rate": str(rate),
        "center_profile_sup_cap": str(cap),
        "complex_profile_shift_radius": str(radius),
        "quadratic_coefficient_norm": str(quadratic_norm),
        "quartic_tree_ratio": str(quartic_ratio),
        "centered_shift_tree_ratio": str(centered_ratio),
        "patch_tree_budget": str(patch),
        "total_tree_ratio": str(total),
        "strict_slack": str(1 - total),
        "max_radius_for_this_scalar_bound": str(max_radius),
    }


def check_shrinking_example():
    # For S(x)=sum 9^-j sin(27^j x), j>=1, and x_n=27^-n,
    # terms j<n are nonnegative, sin(1)>=5/6, and the tail is <=9^-n/8.
    tail_factor = Q(1, 9) / (1 - Q(1, 9))
    assert tail_factor == Q(1, 8)
    retained_amplitude = Q(5, 6) - tail_factor
    assert retained_amplitude == Q(17, 24)
    quotients = {}
    for n in (1, 2, 5, 10, 20):
        lower_bound = retained_amplitude * Q(1, 9**n) / Q(1, 27**n)
        assert lower_bound == retained_amplitude * 3**n
        quotients[str(n)] = str(lower_bound)
    return {
        "tail_factor": str(tail_factor),
        "retained_amplitude": str(retained_amplitude),
        "difference_quotient_lower_bounds": quotients,
    }


def replay():
    return {
        "assumptions": "fixed original torus and inherited comparator, patch, and tree estimates",
        "profiles": [
            check_profile(
                Q(1, 200), Q(71, 200000000), Q(41, 1250), 11455,
                Q(227, 10000), 45400000000000, Q(1, 100), Q(1, 10**16),
            ),
            check_profile(
                Q(1, 1000), Q(1, 2000000), Q(317, 10000), 8158,
                Q(111, 5000), 18200000000000, Q(1, 200), Q(1, 10**15),
            ),
        ],
        "shrinking_disk_counterexample_arithmetic": check_shrinking_example(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    output = json.dumps(replay(), indent=2, sort_keys=True) + "\n"
    if args.check is None:
        print(output, end="")
    elif args.check.read_text() != output:
        parser.error("receipt differs from exact recomputation")
    else:
        print("Verified both coupling tubes and the shrinking-disk witness arithmetic.")


if __name__ == "__main__":
    main()

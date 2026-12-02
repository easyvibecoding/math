"""Replay the scalar and small combinatorial parts of the Craig B.3 bound."""
from fractions import Fraction
from itertools import product
import json


def normalized_window_overlap(width, shift):
    weights = {
        coordinate: max(Fraction(0), 1 - Fraction(abs(coordinate), width))
        for coordinate in range(-width, width + 1)
    }
    norm_squared = sum(weight**2 for weight in weights.values())
    overlap = sum(
        weight * weights.get(coordinate + shift, 0)
        for coordinate, weight in weights.items()
    )
    return norm_squared, overlap / norm_squared


def geometric_constants():
    epsilon_limit = Fraction("1e-6")
    # A closed walk of three monotone legs has at most six steps on
    # any one axis. Reversing the sorting order complements the inversions.
    maximum_axis_steps = max(
        abs(a - b) + abs(b - c) + abs(c - a)
        for a, b, c in product(range(4), repeat=3)
    )
    swaps = 6 * maximum_axis_steps**2 // 2
    assert swaps == 108
    raw_defect_limit = swaps * epsilon_limit
    normalized_defect_coefficient = swaps + 1
    assert 19 * swaps**2 * epsilon_limit <= 1
    assert 10 + 10 * raw_defect_limit + 5 * raw_defect_limit**2 + raw_defect_limit**3 <= 11
    assert 44 * raw_defect_limit**2 < Fraction(1, 2)

    defect_limit = normalized_defect_coefficient * epsilon_limit
    copy_derivative_bound = Fraction(5, 4)
    assert Fraction(3, 2) < copy_derivative_bound**2
    resolvent_bound = Fraction(21, 10)
    assert (Fraction(1, 2) - defect_limit) * resolvent_bound >= 1
    projector_difference = resolvent_bound
    derivative_difference = 14
    assert 2 * resolvent_bound**2 + 2 * resolvent_bound <= derivative_difference
    curvature = 105
    assert (
        4 * projector_difference
        + 2 * derivative_difference * (2 + derivative_difference * defect_limit)
    ) * copy_derivative_bound**2 <= curvature
    su_curvature = Fraction(8, 5) * curvature

    uncorrected_frame = 2 * (1 + projector_difference)
    determinant_transition = 10 * uncorrected_frame
    assert determinant_transition * defect_limit < Fraction(1, 2)
    corrected_frame = 31
    assert uncorrected_frame + Fraction(2, 5) * determinant_transition <= corrected_frame
    kato_transport = 41
    assert 2 * (derivative_difference + projector_difference) * copy_derivative_bound <= kato_transport
    near_identity_transport = 2 * corrected_frame + kato_transport
    assert 5 * near_identity_transport * defect_limit < Fraction(1, 2)
    original_edge_consistency = 3 * near_identity_transport + 2 * corrected_frame

    coarse_path = Fraction(3, 2) * su_curvature
    fine_path = 3 * coarse_path
    assert coarse_path + original_edge_consistency <= fine_path
    comparison = 8 * fine_path * normalized_defect_coefficient
    assert comparison == 659232
    return {
        "epsilon_for_geometry": str(epsilon_limit),
        "maximum_plaquette_swaps": swaps,
        "short_transport_per_epsilon": normalized_defect_coefficient,
        "su5_curvature_per_epsilon": int(su_curvature * normalized_defect_coefficient),
        "original_edge_consistency_per_epsilon": original_edge_consistency * normalized_defect_coefficient,
        "local_operator_error_per_epsilon_times_L_plus_1": int(comparison),
    }


def comparison_gap(width, constant, epsilon, square_localization):
    free = Fraction("0.4502")
    target = Fraction("0.225")
    norm_squared, overlap = normalized_window_overlap(width, 1)
    assert norm_squared == Fraction(2 * width**2 + 1, 3 * width)
    assert normalized_window_overlap(width, -1) == (norm_squared, overlap)
    difference = 2 * (1 - overlap)
    assert difference == Fraction(6, 2 * width**2 + 1)
    assert 0 < difference < 4
    localized_gap = free - constant * epsilon * (width + 1)
    assert localized_gap > target
    if square_localization:
        left = localized_gap**2
        right = (target + 2 * difference)**2 + 4 * difference - difference**2
    else:
        left = (localized_gap - target)**2
        right = 4 * difference + 3 * difference**2
    assert left > right
    return {
        "method": "squared identity" if square_localization else "triangle inequality",
        "free_lower_bound": str(free),
        "window_width": width,
        "window_difference": str(difference),
        "comparison_constant": constant,
        "epsilon": str(epsilon),
        "comparison_gap": str(target),
        "squared_margin": str(left - right),
    }


def main():
    constants = geometric_constants()
    constant = constants["local_operator_error_per_epsilon_times_L_plus_1"]
    # The original (202) estimate alone cannot certify 0.225 at L=31,
    # even if the local comparison error is set to zero.
    assert (Fraction("0.4502") - Fraction("0.225"))**2 < Fraction(192, 31**2)
    print(json.dumps({
        "geometric_constants": constants,
        "requested_replay": comparison_gap(31, 288000000, Fraction("1.2e-11"), False),
        "squared_localization_with_given_constant": comparison_gap(
            19, 288000000, Fraction("2.56e-11"), True
        ),
        "refined_geometry_and_squared_localization": comparison_gap(
            19, constant, Fraction("1.12e-8"), True
        ),
        "failure_check": "Equation (202) at L=31 fails the target even with zero local error.",
    }, indent=2))


if __name__ == "__main__":
    main()

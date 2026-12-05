"""Replay a cross-token LayerNorm order certificate over exact rational arithmetic."""

from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import argparse
import json


PRECISION = 48
SCALE = 1 << PRECISION


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sqrt_bounds(value):
    require(value > 0, "square root needs a positive radicand")
    k = isqrt((value.numerator * SCALE**2) // value.denominator)
    return Q(k, SCALE), Q(k + 1, SCALE)


def normalized_input_bounds(value, epsilon):
    lower, upper = sqrt_bounds(epsilon)
    require(lower > 0, "root precision is too small to certify division")
    endpoints = (value / lower, value / upper)
    return min(endpoints), max(endpoints)


def normalized_input_le(a, square_a, b, square_b):
    """Test a/sqrt(square_a) <= b/sqrt(square_b) exactly."""
    require(square_a > 0 and square_b > 0, "invalid epsilon")
    if a < 0 <= b:
        return True
    if b < 0 <= a:
        return False
    lhs, rhs = a * a * square_b, b * b * square_a
    return lhs >= rhs if a < 0 else lhs <= rhs


def ordered_box_layer(weights, bias, epsilon):
    """Certify one layer on 1 >= x[0] >= ... >= x[-1] >= 0."""
    size = len(bias)
    require(size >= 2 and len(weights) == len(epsilon) == size, "token count")
    require(all(len(row) == size for row in weights), "weight dimensions")
    require(all(e > 0 for e in epsilon), "nonpositive epsilon")
    prefix_values = list(bias)
    tests_pass = True
    gap_lowers = []
    upper_bound = Q(0)
    for prefix_size in range(size + 1):
        ordered = all(
            normalized_input_le(prefix_values[i + 1], epsilon[i + 1],
                                prefix_values[i], epsilon[i])
            for i in range(size - 1)
        )
        tests_pass = tests_pass and prefix_values[-1] >= 0 and ordered
        bounds = [normalized_input_bounds(value, e)
                  for value, e in zip(prefix_values, epsilon, strict=True)]
        upper_bound = max(upper_bound, *(hi for _, hi in bounds))
        gap_lowers.append(min(bounds[i][0] - bounds[i + 1][1]
                              for i in range(size - 1)))
        if prefix_size < size:
            prefix_values = [value + row[prefix_size]
                             for value, row in zip(prefix_values, weights, strict=True)]
    return {
        "vertices_checked": size + 1,
        "preserves_order": tests_pass,
        "output_gap_lower": (min(gap_lowers) / (1 + upper_bound**2)**2
                             if tests_pass and min(gap_lowers) > 0 else Q(0)),
    }


def scalar_norm_bounds(bounds, epsilon):
    """Apply x -> x / sqrt(x*x + epsilon), strictly increasing on R."""
    endpoint_ranges = [normalized_input_bounds(x, x * x + epsilon) for x in bounds]
    lower = endpoint_ranges[0][0] * SCALE
    upper = endpoint_ranges[1][1] * SCALE
    return Q(lower.numerator // lower.denominator, SCALE), Q(
        -((-upper.numerator) // upper.denominator), SCALE
    )


def run_point(state, weights, bias, eps_schedule):
    intervals = [(coordinate, coordinate) for coordinate in state]
    require(all(weight >= 0 for row in weights for weight in row), "weights must be nonnegative")
    for epsilon in eps_schedule:
        affine_intervals = [
            tuple(offset + sum(weight * pair[endpoint]
                               for weight, pair in zip(row, intervals, strict=True))
                  for endpoint in (0, 1))
            for offset, row in zip(bias, weights, strict=True)
        ]
        intervals = [scalar_norm_bounds(bounds, e)
                     for bounds, e in zip(affine_intervals, epsilon, strict=True)]
    return intervals


def repeated_mixing():
    depth, size = 8, 3
    # A half-strength residual plus a half-strength uniform softmax head.
    weights = [[Q(1, 6) + Q(i == j, 2) for j in range(size)] for i in range(size)]
    bias = [Q(3, 512), Q(2, 512), Q(1, 512)]
    epsilon = [Q(1), Q(65, 64)**2, Q(33, 32)**2]
    threshold = Q(1, 4096)
    schedule = [epsilon] * depth
    local_certificate = ordered_box_layer(weights, bias, epsilon)
    require(local_certificate["preserves_order"], "forward invariant rejected")
    require(local_certificate["output_gap_lower"] > threshold, "margin is too small")
    at_zero = run_point([Q(0)] * size, weights, bias, schedule)
    at_one = run_point([Q(1)] * size, weights, bias, schedule)
    # Marginal extrema are reached at these endpoints since the weights are nonnegative.
    projected_product_gap_upper = at_zero[0][1] - at_one[1][0]
    require(projected_product_gap_upper < Q(-291, 1000), "independent marginals should fail")
    perturbed = [Q(4), epsilon[1], epsilon[2]]
    negative_local = ordered_box_layer(weights, bias, perturbed)
    require(not negative_local["preserves_order"], "perturbed order wrongly accepted")
    perturbed_at_one = run_point([Q(1)] * size, weights, bias, schedule[:-1] + [perturbed])
    perturbed_gap_upper = perturbed_at_one[0][1] - perturbed_at_one[1][0]
    require(perturbed_gap_upper < Q(-149, 1000), "perturbation should reverse the true order")
    return {
        "depth": depth,
        "weights": weights,
        "bias": bias,
        "epsilon": epsilon,
        "order_and_margin_certificate": local_certificate,
        "tested_gap_threshold": threshold,
        "endpoint_intervals_at_zero": at_zero,
        "endpoint_intervals_at_one": at_one,
        "independent_projection_point_gap_upper": projected_product_gap_upper,
        "perturbed_epsilon": perturbed,
        "perturbed_endpoint_intervals": perturbed_at_one,
        "perturbed_actual_gap_upper": perturbed_gap_upper,
    }


def unequal_radical_threshold():
    # h(x) = x/sqrt(x^2+1) - x/sqrt(x^2+2) is decreasing on [1,2].
    # Its derivative is negative since ((x^2+2)/(x^2+1))^3 <= (3/2)^3 < 4.
    require(Q(3, 2)**3 < 4, "derivative certificate")
    a = normalized_input_bounds(Q(2), Q(5))
    b = normalized_input_bounds(Q(2), Q(6))
    h_at_two = (a[0] - b[1], a[1] - b[0])
    # Cross-token subtraction plus fixed centered negative bias, then 3 true LayerNorms.
    # Iterating epsilon=1 three times gives y/sqrt(1+3*y*y).
    def final_at_two(subtract):
        shifted = tuple(bound - subtract for bound in h_at_two)
        return (normalized_input_bounds(shifted[0], 1 + 3 * shifted[0]**2)[0],
                normalized_input_bounds(shifted[1], 1 + 3 * shifted[1]**2)[1])

    positive_at_two = final_at_two(Q(1, 16))
    negative_at_two = final_at_two(Q(1, 12))
    require(positive_at_two[0] > Q(1, 100), "minimum below required margin")
    require(negative_at_two[1] < 0, "expected real flip at the minimum")
    return {
        "sharp_minimum_input": Q(2),
        "raw_mixed_gap_at_two": h_at_two,
        "positive_minimum_output_interval": positive_at_two,
        "negative_actual_output_interval": negative_at_two,
    }


def repeated_dynamic_attention():
    # Every head uses scores z_i*z_j and value z_j. The proof of output
    # order uses monotone likelihood ratios, independent of exp rounding.
    depth = 8
    bias = [Q(3, 512), Q(2, 512), Q(1, 512)]
    sqrt_epsilon = [Q(1), Q(65, 64), Q(33, 32)]
    require(all(a > b > 0 for a, b in zip(bias, bias[1:])), "ordered offsets")
    require(all(0 < a <= b for a, b in zip(sqrt_epsilon, sqrt_epsilon[1:])),
            "ordered positive epsilon")
    delta = min((bias[i] - bias[i + 1]) / sqrt_epsilon[i + 1]
                for i in range(len(bias) - 1))
    upper = max((1 + b) / r for b, r in zip(bias, sqrt_epsilon, strict=True))
    gap_lower = delta / (1 + upper**2)**2
    require(gap_lower > Q(1, 4096), "dynamic margin is too small")
    # The head is a convex combination so the largest state at t=0
    # grows by at most max(bias) per block. At t=1 every token dominates
    # the scalar recurrence x -> x/sqrt(x^2 + max(epsilon)).
    zero_upper = depth * max(bias)
    largest_epsilon = max(sqrt_epsilon)**2
    one_min_radicand = sum(largest_epsilon**i for i in range(depth + 1))
    require(one_min_radicand < 16, "all tokens at t=1 must finish above 1/4")
    independent_gap_upper = zero_upper - Q(1, 4)
    require(independent_gap_upper < Q(-1, 5), "dynamic independent marginals should fail")

    # Reverse the query-key product in a two-token head with input (1, 0).
    # exp(1) > 1+1+1/2, so the first head output is less than 2/7.
    flipped_attention_upper = 1 / (1 + Q(1) + Q(1) + Q(1, 2))
    first_preactivation_upper = Q(1, 8) + Q(7, 8) * flipped_attention_upper
    second_preactivation = Q(7, 8) / 2
    require(first_preactivation_upper - second_preactivation == Q(-1, 16),
            "negative alignment should reverse the order")
    first_output_upper = scalar_norm_bounds(
        (first_preactivation_upper, first_preactivation_upper), Q(1))[1]
    second_output_lower = scalar_norm_bounds(
        (second_preactivation, second_preactivation), Q(1))[0]
    reversed_gap_upper = first_output_upper - second_output_lower
    require(reversed_gap_upper < Q(-1, 25), "negative alignment flips after LayerNorm")
    return {
        "depth": depth,
        "score_interaction": 1,
        "certified_gap_lower": gap_lower,
        "product_of_marginals_admits_gap_below": independent_gap_upper,
        "reversed_score_interaction": -1,
        "reversed_alignment_witness": [1, 0],
        "reversed_actual_gap_upper": reversed_gap_upper,
    }


def signed_comparison_control():
    cases = 0
    for a in range(-4, 5):
        for b in range(-4, 5):
            for x in range(1, 5):
                for y in range(1, 5):
                    require(normalized_input_le(a, x*x, b, y*y) == (Q(a, x) <= Q(b, y)),
                            "signed square comparison failed")
                    cases += 1
    return cases


def replay():
    return json.loads(json.dumps({
        "dyadic_precision_bits": PRECISION,
        "comparison_controls": signed_comparison_control(),
        "repeated_mixing": repeated_mixing(),
        "unequal_radical_threshold": unequal_radical_threshold(),
        "repeated_dynamic_attention": repeated_dynamic_attention(),
    }, default=str))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    actual = replay()
    if args.verify:
        recorded = json.loads(args.verify.read_text())
        require(json.dumps(actual, sort_keys=True) == json.dumps(recorded, sort_keys=True),
                "certificate differs from exact replay")
        print("Cross-token LayerNorm exact replay passed")
    else:
        print(json.dumps(actual, indent=2, sort_keys=True))

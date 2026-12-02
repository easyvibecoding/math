"""Exact neural threshold examples and a reproducible cost comparison."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
import json
from math import comb, factorial, lcm
from pathlib import Path
import platform
from statistics import median
import sys
from time import perf_counter_ns
import tracemalloc


DOMAIN = (Fraction(1, 2), Fraction(2))
SCALES = (3, 6, 9)
ATTENTION = "shared_attention_heads"
SIGMOID = "independent_sigmoid_cascade"


def exp_envelope(x, degree):
    """Rational Taylor bounds with a geometric bound on the discarded tail."""
    if x < 0:
        lower, upper = exp_envelope(-x, degree)
        return 1 / upper, 1 / lower
    if degree < 0 or x >= degree + 2:
        raise ValueError("Taylor degree must make x / (degree + 2) less than one")
    lower = sum(x**k / factorial(k) for k in range(degree + 1))
    tail = x ** (degree + 1) / factorial(degree + 1) / (1 - x / (degree + 2))
    return lower, lower + tail


def softmax_envelopes(logit_boxes, degree):
    """Bound each softmax coordinate using monotonicity in the logits."""
    exp_boxes = []
    for lower, upper in logit_boxes:
        if upper < lower:
            raise ValueError("logit interval endpoints must be ordered")
        exp_boxes.append((exp_envelope(lower, degree)[0], exp_envelope(upper, degree)[1]))
    if not exp_boxes:
        raise ValueError("softmax requires at least one finite logit")
    total_lower = sum(lower for lower, _ in exp_boxes)
    total_upper = sum(upper for _, upper in exp_boxes)
    return [(lower / (lower + total_upper - upper), upper / (upper + total_lower - lower))
            for lower, upper in exp_boxes]


def exact_examples():
    for preactivation, output, slack_y, slack_difference in (
        (Fraction(-4), Fraction(0), Fraction(0), Fraction(2)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(9, 4), Fraction(9, 4), Fraction(-3, 2), Fraction(0)),
    ):
        assert output == slack_y**2
        assert output - preactivation == slack_difference**2
        assert slack_y * slack_difference == 0
        assert output == max(preactivation, 0)
    incomplete_t, incomplete_y, incomplete_s, incomplete_r = 1, 0, 0, 0
    assert incomplete_y == incomplete_s**2 and incomplete_s * incomplete_r == 0
    assert incomplete_y != max(incomplete_t, 0)

    for u in (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(7, 3)):
        probability = (u**2 + 1) / (u**2 + u + 1)
        assert probability - Fraction(2, 3) == (u - 1)**2 / (3 * (u**2 + u + 1))
        assert (u / (1 + u) >= Fraction(2, 3)) == (u >= 2)
    degree = 12
    domain_radius = Fraction(2)
    exp_lower, exp_upper = exp_envelope(domain_radius, degree)
    tail = exp_upper - exp_lower
    logits = tuple(Fraction(s) for s in ("-0.7", "0.2", "1.3"))
    envelopes = softmax_envelopes([(z, z) for z in logits], degree)
    threshold = Fraction(2, 3)
    with localcontext() as ctx:
        ctx.prec = 50
        exponentials = [(Decimal(x.numerator) / Decimal(x.denominator)).exp() for x in logits]
        numerical = exponentials[-1] / sum(exponentials)
    lower, upper = envelopes[-1]
    assert lower > threshold
    assert lower <= Fraction(numerical) <= upper
    logit_radius = Fraction(1, 100)
    logit_boxes = [(z - logit_radius, z + logit_radius) for z in logits]
    box_lower, box_upper = softmax_envelopes(logit_boxes, degree)[-1]
    assert box_lower > threshold
    independent_corner_upper = Fraction(3, 5)
    # At u=2 the relaxed logits can have unnormalized scores (1,1,1/2).
    assert (1 + Fraction(1, 2)) / (2 + Fraction(1, 2)) == independent_corner_upper
    assert independent_corner_upper < threshold
    return {
        "relu_exact_witnesses": 3,
        "softmax_sample": {
            "logits": [str(x) for x in logits], "exp_taylor_degree": degree,
            "class": 2, "lower": str(lower), "upper": str(upper),
            "width": str(upper - lower), "width_decimal": float(upper - lower),
            "certified_strict_threshold": str(threshold),
            "numerical_crosscheck": str(numerical),
            "box": {"logit_intervals": [[str(x) for x in row] for row in logit_boxes],
                    "output_lower": str(box_lower), "output_upper": str(box_upper),
                    "output_lower_decimal": float(box_lower), "output_upper_decimal": float(box_upper)},
            "uniform": {"absolute_logit_bound": str(domain_radius),
                        "exp_envelope_lower_bound": str(1 / exp_upper),
                        "exp_envelope_width_bound": str(tail),
                        "point_softmax_envelope_width_bound": str(tail * exp_upper)},
        },
        "lost_dependence": {
            "actual_domain": "t in [0, log 2] and logits (t,0,-t)",
            "relaxed_corner_scores": ["1", "1", "1/2"],
            "relaxed_output": str(independent_corner_upper),
            "actual_minimum": str(threshold),
        },
    }


def bernstein_transform(degree, lower, upper):
    """Scaled integer matrix taking power coefficients to Bernstein coefficients."""
    fractions = [
        [sum(Fraction(comb(k, j) * comb(i, j), comb(degree, j))
             * lower ** (k - j) * (upper - lower) ** j for j in range(min(i, k) + 1))
         for k in range(degree + 1)]
        for i in range(degree + 1)
    ]
    scale = lcm(*(f.denominator for row in fractions for f in row))
    return [[int(f * scale) for f in row] for row in fractions], scale


def multiply_matrix_vector(matrix, values):
    return [sum(a * b for a, b in zip(row, values)) for row in matrix]


def polynomial_power(base, exponent):
    result = [1]
    for _ in range(exponent):
        next_result = [0] * (len(result) + len(base) - 1)
        for j, coefficient in enumerate(result):
            for k, base_coefficient in enumerate(base):
                next_result[j + k] += coefficient * base_coefficient
        result = next_result
    return result


def tensor_bernstein(values, variables):
    matrix, scale = bernstein_transform(2, Fraction(1), DOMAIN[1])
    for axis in range(variables):
        step = 3**axis
        for start in range(0, len(values), 3 * step):
            for offset in range(start, start + step):
                positions = [offset, offset + step, offset + 2 * step]
                transformed = multiply_matrix_vector(matrix, [values[p] for p in positions])
                for pos, value in zip(positions, transformed):
                    values[pos] = value
    return values, scale**variables


def direct(architecture, gates, state_cap):
    dimension = 1 if architecture == ATTENTION else gates
    terms = 2 * gates + 1 if dimension == 1 else 3**gates
    if terms > state_cap:
        return None, {"status": "state_cap_exceeded", "projected_power_states": terms,
                      "power_state_cap": state_cap}
    if architecture == ATTENTION:
        numerator = polynomial_power((1, 0, 1), gates)
        denominator = polynomial_power((1, 1, 1), gates)
        power = [3**gates * a - 2**gates * b for a, b in zip(numerator, denominator)]
        assert power == power[::-1]
        matrix, scale = bernstein_transform(2 * gates, Fraction(1), DOMAIN[1])
        coefficients = multiply_matrix_vector(matrix, power)
        del numerator, denominator
    else:
        power = []
        for index in product((0, 1, 2), repeat=gates):
            middle = index.count(1)
            power.append(-2**middle if middle else 2**gates - 1)
        # Swapping 0 with 2 in each digit preserves the number of middle indices.
        assert len(power) == terms
        coefficients, scale = tensor_bernstein(power.copy(), variables=gates)
    if min(coefficients) < 0:
        raise ArithmeticError("Bernstein certificate failed to resolve the threshold")
    certificate = {"method": "direct", "architecture": architecture, "gates": gates,
                   "folded_box": ["1", "2"], "fold": "u becomes 1/u below 1",
                   "power_coefficients": power, "bernstein_numerators": coefficients,
                   "bernstein_denominator": scale, "equality_witness": [1] * dimension}
    return certificate, {"status": "proved", "expanded_power_states": terms,
                         "nonzero_power_coefficients": sum(x != 0 for x in power),
                         "bernstein_states": len(coefficients), "state_count": terms + len(coefficients)}


def interval_block(architecture):
    lo, hi = DOMAIN
    if architecture == ATTENTION:
        sum_interval = [lo + 1 / hi, hi + 1 / lo]
        return [sum_interval, [x / (x + 1) for x in sum_interval]]
    probability = [lo / (1 + lo), hi / (1 + hi)]
    complement = [1 - probability[1], 1 - probability[0]]
    return [probability, complement, [p**2 + q**2 for p, q in zip(probability, complement)]]


def interval(architecture, gates, _state_cap):
    variable_groups = 1 if architecture == ATTENTION else gates
    references = [0] * gates if architecture == ATTENTION else list(range(gates))
    blocks = [interval_block(architecture) for _ in range(variable_groups)]
    threshold = (Fraction(2, 3) if architecture == ATTENTION else Fraction(1, 2)) ** gates
    history = []
    current_lower = current_upper = Fraction(1)
    for reference in references:
        lower, upper = blocks[reference][-1]
        current_lower *= lower
        current_upper *= upper
        history.append([current_lower, current_upper])
    assert history[-1][0] < threshold <= history[-1][1]
    certificate = {"method": "interval", "architecture": architecture, "gates": gates,
                   "distinct_variable_groups": variable_groups,
                   "local_interval_steps": [[[str(x) for x in row] for row in block] for block in blocks],
                   "factor_block_references": references,
                   "prefix_product_bounds": [[str(x) for x in row] for row in history],
                   "threshold": str(threshold)}
    return certificate, {"status": "unresolved", "output_lower": str(history[-1][0]),
                         "output_upper": str(history[-1][1]),
                         "state_count": sum(len(block) for block in blocks) + gates}


def partition(architecture, gates, _state_cap):
    blocks = []
    variable_groups = 1 if architecture == ATTENTION else gates
    for variable in range(variable_groups):
        cells = []
        for lower, upper in ((DOMAIN[0], Fraction(1)), (Fraction(1), DOMAIN[1])):
            matrix, scale = bernstein_transform(2, lower, upper)
            coefficients = multiply_matrix_vector(matrix, [1, -2, 1])
            assert min(coefficients) >= 0
            cells.append({"interval": [str(lower), str(upper)], "bernstein_numerators": coefficients,
                          "bernstein_denominator": scale})
        blocks.append({"variable": variable, "cells": cells})
    references = [0] * gates if architecture == ATTENTION else list(range(gates))
    local_threshold = Fraction(2, 3) if architecture == ATTENTION else Fraction(1, 2)
    certificate = {"method": "partition", "architecture": architecture, "gates": gates,
                   "local_margin_power_coefficients": [1, -2, 1], "blocks": blocks,
                   "factor_block_references": references, "local_threshold": str(local_threshold),
                   "product_threshold": str(local_threshold**gates),
                   "equality_witness": [1] * variable_groups}
    return certificate, {"status": "proved", "partition_cells_checked": 2 * variable_groups,
                         "local_bernstein_states": 6 * variable_groups,
                         "state_count": 6 * variable_groups + gates}


def encode(certificate):
    if certificate is None:
        return b""
    return json.dumps(certificate, sort_keys=True, separators=(",", ":")).encode("utf-8")


def trace(method, architecture, gates, args, payload, stats):
    tracemalloc.start()
    try:
        traced_certificate, traced_stats = method(architecture, gates, args.direct_state_cap)
        traced_payload = encode(traced_certificate)
        _, peak = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    assert traced_payload == payload and traced_stats == stats
    if args.certificates and payload:
        path = args.certificates / f"{architecture}-{gates}-{method.__name__}.json"
        path.write_bytes(payload)
    return peak


def measure(methods, architecture, gates, args):
    timings = {method: [] for method in methods}
    snapshots = {}
    for trial in range(-1, args.repeats):
        shift = trial % len(methods)
        for method in methods[shift:] + methods[:shift]:
            start = perf_counter_ns()
            certificate, stats = method(architecture, gates, args.direct_state_cap)
            payload = encode(certificate)
            elapsed = (perf_counter_ns() - start) / 1_000_000
            if trial >= 0:
                timings[method].append(elapsed)
            assert snapshots.setdefault(method, (payload, stats)) == (payload, stats)
    results = {}
    for method, (payload, stats) in snapshots.items():
        samples = timings[method]
        middle = median(samples)
        results[method.__name__] = {
            **stats, "certificate_bytes": len(payload),
            "peak_traced_python_bytes": trace(method, architecture, gates, args, payload, stats),
            "wall_ms_median": round(middle, 6), "wall_ms_samples": samples,
            "wall_ms_mad": median(abs(x - middle) for x in samples),
        }
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--direct-state-cap", type=int, default=200_000)
    parser.add_argument("--certificates", type=Path)
    args = parser.parse_args()
    if args.repeats < 1 or args.direct_state_cap < 1:
        parser.error("repeat and state cap must be positive")
    if args.certificates:
        args.certificates.mkdir(parents=True, exist_ok=True)
    methods = (direct, interval, partition)
    grid = []
    for architecture in (ATTENTION, SIGMOID):
        for gates in SCALES:
            grid.append({"architecture": architecture, "gates": gates,
                         "methods": measure(methods, architecture, gates, args)})
    gates = 16
    explosion = {"architecture": SIGMOID, "gates": gates, "exact_nonzero_expanded_terms": 3**gates,
                 "packed_32bit_coefficients_only_bytes": 4 * 3**gates,
                 "methods": measure(methods, SIGMOID, gates, args)}
    print(json.dumps({"environment": {"platform": platform.platform(), "machine": platform.machine(),
                                     "python": sys.version.split()[0]},
                      "experiment": {"repeats": args.repeats, "exp_coordinate_domain": ["1/2", "2"],
                                     "method_order": "one warmup, then cyclic rotations of direct, interval, partition",
                                     "independent_parameters": "one per sigmoid stage",
                                     "shared_parameters": "one for all attention heads"},
                      "exact_examples": exact_examples(), "benchmarks": grid,
                      "expanded_failure": explosion}, indent=2))


if __name__ == "__main__":
    main()

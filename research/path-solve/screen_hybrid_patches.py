"""Measure screening by two conductance envelopes on the IBM PG2 trace."""

import argparse
from collections import Counter
import json
from pathlib import Path
from time import perf_counter_ns

import numpy as np

from benchmark_hybrid_patches import ALL_REFERENCES, declared_family, workload
from benchmark_patches import patch_in_largest_component
from benchmark_scenarios import cholmod_response, resistor_topology
from corridor_scenarios import _symmetric
from hybrid_patches import HybridPatch
from patch_scenarios import PatchScenarios


def instrument_inverse(patch, library, weights, instruments):
    return _symmetric(cholmod_response(library, patch._lower(weights), instruments))


def voltage_interval(centre, radius, diagonal, source, current, target):
    b = np.bincount(source, weights=current, minlength=len(diagonal))
    middle = (centre @ b)[target]
    energy = float(b @ radius @ b)
    half_width = np.sqrt(np.maximum(0.0, diagonal[target] * energy))
    return middle - half_width, middle + half_width


def decision(lower, upper, threshold, margin):
    if np.any(lower > threshold + margin) or np.any(upper < -threshold - margin):
        return "above_limit"
    if np.all(np.maximum(np.abs(lower), np.abs(upper)) < threshold - margin):
        return "within_limit"
    return "needs_solve"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--ibm", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=94127)
    parser.add_argument("--cutoff", type=int, default=64)
    args = parser.parse_args()
    adjacency, _ = resistor_topology(args.ibm)
    ground = float(0.015 * np.median(adjacency.data))
    patch = PatchScenarios(adjacency, ground, patch_in_largest_component(adjacency, 480),
                           library=args.library)
    nominal = patch.weights
    candidates = np.linspace(0, len(nominal) - 1, min(768, len(nominal)), dtype=np.int64)
    rng = np.random.default_rng(91073)
    instruments = rng.choice(len(patch.vertices), size=36, replace=False)
    floor, modal, _ = declared_family(nominal, candidates, rng)
    ceiling = nominal.copy()
    ceiling[candidates] *= 2
    index = np.full(len(patch.vertices), -1)
    index[instruments] = np.arange(len(instruments))
    start = perf_counter_ns()
    high_inverse = instrument_inverse(patch, args.library, floor, instruments)
    low_inverse = instrument_inverse(patch, args.library, ceiling, instruments)
    baseline = instrument_inverse(patch, args.library, nominal, instruments)
    centre = 0.5 * (high_inverse + low_inverse)
    radius = 0.5 * (high_inverse - low_inverse)
    diagonal = radius.diagonal()
    setup_us = (perf_counter_ns() - start) / 1_000
    calibration_rng = np.random.default_rng(95100)
    calibration = []
    for _ in range(96):
        source = calibration_rng.choice(36, size=4, replace=False)
        current = calibration_rng.choice([-1.0, 1.0], size=4)
        target = calibration_rng.choice(36, size=8, replace=False)
        calibration.extend(np.abs(baseline[np.ix_(target, source)] @ current))
    thresholds = {int(q): float(np.percentile(calibration, q)) for q in (25, 50, 75)}
    cases = workload(nominal, floor, modal, candidates, instruments, 48, args.seed)
    handled = {name: {limit: Counter() for limit in thresholds} for name in ("all", *sorted({c[0] for c in cases}))}
    times = []
    interval_misses = 0
    disagreements = 0
    hybrid = HybridPatch(patch, args.library, floor=floor, modal=modal)

    def screen(ids, revised, sources, currents, targets):
        if np.any(floor[ids] > revised) or np.any(revised > ceiling[ids]):
            return None
        return voltage_interval(centre, radius, diagonal, index[sources], currents, index[targets])

    def solve_decision(case, limit, use_screen):
        _, ids, revised, sources, currents, targets = case
        if use_screen:
            interval = screen(ids, revised, sources, currents, targets)
            if interval is not None:
                status = decision(*interval, limit, 2e-11)
                if status != "needs_solve":
                    return status
        weights = hybrid.absolute_weights(ids, revised)
        update = hybrid.choose(weights, args.cutoff, ALL_REFERENCES, edit_bound=len(ids))
        result, _ = hybrid.apply(weights, sources, currents, targets, update)
        return "above_limit" if np.max(np.abs(result)) > limit else "within_limit"

    try:
        for name, ids, revised, sources, currents, targets in cases:
            # Nominal itself is inside the box, so only written edges need a check.
            start = perf_counter_ns()
            interval = screen(ids, revised, sources, currents, targets)
            times.append((perf_counter_ns() - start) / 1_000)
            weights = nominal.copy()
            weights[ids] = revised
            reference = patch._solve_weights(weights, sources, currents, targets)
            margin = 2e-11 * max(1.0, float(np.max(np.abs(reference))))
            if interval is not None:
                lower, upper = interval
                interval_misses += int(np.any(reference < lower - margin)
                                       or np.any(reference > upper + margin))
            for quantile, threshold in thresholds.items():
                # A fixed numerical margin guards this pilot. Production
                # certification needs outward error bounds on the inverse blocks.
                status = decision(*interval, threshold, 2e-11) if interval is not None else "outside_box"
                handled[name][quantile][status] += 1
                handled["all"][quantile][status] += 1
                if status == "within_limit":
                    disagreements += int(np.max(np.abs(reference)) > threshold)
                elif status == "above_limit":
                    disagreements += int(np.max(np.abs(reference)) <= threshold)
        assert all(solve_decision(case, thresholds[50], False)
                   == solve_decision(case, thresholds[50], True) for case in cases)
        comparison = {False: np.empty((5, len(cases))), True: np.empty((5, len(cases)))}
        for p in range(5):
            order = (False, True) if p % 2 == 0 else (True, False)
            for use_screen in order:
                for i, case in enumerate(cases):
                    start = perf_counter_ns()
                    solve_decision(case, thresholds[50], use_screen)
                    comparison[use_screen][p, i] = (perf_counter_ns() - start) / 1_000
    finally:
        hybrid.close()
        patch.close()
    assert interval_misses == 0 and disagreements == 0, (interval_misses, disagreements)
    print(json.dumps({
        "evaluation_seed": args.seed, "calibration_seed": 95100,
        "queries": len(cases), "fixed_voltage_limits_from_nominal": thresholds,
        "preparation_us_including_nominal_calibration_inverse": setup_us,
        "box_check_and_interval_p50_us": float(np.median(times)),
        "decision_cutoff": args.cutoff,
        "median_calibrated_limit_mean_decision_us": {
            name: float(np.mean(np.median(comparison[flag], axis=0)))
            for name, flag in (("solve_each", False), ("screen_then_solve", True))
        },
        "interval_misses_vs_refactor": interval_misses, "decisions_disagreeing_with_refactor": disagreements,
        "counts": handled,
    }, indent=2))


if __name__ == "__main__":
    main()

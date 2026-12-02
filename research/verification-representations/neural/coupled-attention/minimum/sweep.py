"""Certify the minimum and compare adaptive Taylor covers to uniform grids."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
import json
from math import isqrt
from pathlib import Path
import platform
from statistics import median
from time import perf_counter_ns

from certificate import (DOMAIN, GROWTH, MASS_LOWER, SEED, TRIAL, VALUE,
                         certify_minimum, envelope_constants, seeded_attention)
from bounds import Interval, exp_point, search, verify_search


GAP_EXPONENTS = (4, 8, 12, 14, 16, 20, 24, 26)
GRID_LIMIT = 4096
ADAPTIVE_LIMIT = 8192


def ceil_sqrt(value):
    result = isqrt(value.numerator // value.denominator)
    return result if result**2 >= value else result + 1


def level_shape(depth):
    # Longest side first, breaking ties by the first axis, on a square.
    return 2 ** ((depth + 1) // 2), 2 ** (depth // 2)


def grid_cell(shape, index):
    return tuple(Interval(-1 + Q(2 * i, n), -1 + Q(2 * (i + 1), n))
                 for n, i in zip(shape, index))


def nearby_indices(shape):
    coordinate_lists = []
    for n, value in zip(shape, TRIAL):
        anchor = ((value + 1) * n / 2).__floor__()
        coordinate_lists.append(range(max(0, anchor - 1), min(n, anchor + 2)))
    return tuple(product(*coordinate_lists))


def necessary_depths(model, theta, grid_limit, max_depth):
    failures = []
    visits = 0
    for depth in range(max_depth + 1):
        shape = level_shape(depth)
        probes = nearby_indices(shape)
        passed_probes = set()
        failure = None
        for index in probes:
            assert index not in passed_probes
            lower = model.bounds(theta, grid_cell(shape, index), "taylor")[0].lo
            visits += 1
            if lower < 0:
                failure = {"depth": depth, "cell": list(index), "lower": str(lower)}
                break
            passed_probes.add(index)
        if failure is None and 2**depth > grid_limit:
            return {"status": "cap", "first_unresolved_depth": depth,
                    "uniform_leaves_lower_bound": 2**depth,
                    "bound_evaluations": visits, "failed_levels": failures}
        if failure is None:
            for index in product(*(range(n) for n in shape)):
                if index in passed_probes:
                    continue
                lower = model.bounds(theta, grid_cell(shape, index), "taylor")[0].lo
                visits += 1
                if lower < 0:
                    failure = {"depth": depth, "cell": list(index), "lower": str(lower)}
                    break
        if failure is None:
            return {"status": "proved", "minimum_uniform_depth": depth,
                    "uniform_leaves": 2**depth, "bound_evaluations": visits,
                    "failed_levels": failures}
        failures.append(failure)
    raise ArithmeticError("no uniform grid outcome through the analytic stopping depth")


def verify_uniform(model, theta, transcript, grid_limit):
    depth = (transcript["minimum_uniform_depth"] if transcript["status"] == "proved"
             else transcript["first_unresolved_depth"])
    if len(transcript["failed_levels"]) != depth:
        return False
    for d, item in enumerate(transcript["failed_levels"]):
        shape = level_shape(d)
        index = item["cell"]
        if item["depth"] != d or len(index) != 2 or not all(0 <= i < n for i, n in zip(index, shape)):
            return False
        lower = model.bounds(theta, grid_cell(shape, index), "taylor")[0].lo
        if lower != Q(item["lower"]) or lower >= 0:
            return False
    if transcript["status"] == "cap":
        return (2**depth > grid_limit
                and transcript["uniform_leaves_lower_bound"] == 2**depth)
    shape = level_shape(depth)
    return (transcript["status"] == "proved" and transcript["uniform_leaves"] == 2**depth
            and 2**depth <= grid_limit
            and all(model.bounds(theta, grid_cell(shape, index), "taylor")[0].lo >= 0
                    for index in product(*(range(n) for n in shape))))


def depth_from_error(c, epsilon, gap):
    available = MASS_LOWER * gap - epsilon
    if available <= 0:
        raise ValueError("requested gap is below the certified rounding floor")
    depth = 0
    while 2 * c * Q(1, 2)**depth > available:
        depth += 2
    return depth


def run_timed(thunk, repeats):
    times = []
    result = None
    for _ in range(repeats):
        exp_point.cache_clear()
        start = perf_counter_ns()
        result = thunk()
        times.append(perf_counter_ns() - start)
    return result, {"sample_ns": times, "median_ns": median(times)}


def measure_sweep(model, band, c, epsilon, repeats, grid_limit):
    radius_ratio = ceil_sqrt(2 * c / (MASS_LOWER * GROWTH))
    parent_limit = (2 * radius_ratio + 2)**2
    cases = []
    for exponent in GAP_EXPONENTS:
        gap = Q(1, 2**exponent)
        theta = VALUE.lo - gap
        assert band.lo <= theta <= band.hi
        assert 2 * epsilon <= MASS_LOWER * gap
        depth_upper = depth_from_error(c, epsilon, gap)
        adaptive, adaptive_time = run_timed(
            lambda: search(model, theta, DOMAIN, "taylor", ADAPTIVE_LIMIT), repeats)
        assert adaptive["verdict"] == "proved"
        assert verify_search(model, theta, DOMAIN, adaptive)
        depth = max(map(len, adaptive["leaves"]))
        assert depth <= depth_upper
        assert adaptive["visits"] <= 1 + 2 * parent_limit * depth_upper
        uniform, uniform_time = run_timed(
            lambda: necessary_depths(model, theta, grid_limit, depth_upper), repeats)
        assert verify_uniform(model, theta, uniform, grid_limit)
        cases.append({
            "exponent": exponent,
            "threshold": str(theta),
            "actual_gap": [str(gap), str(gap + VALUE.hi - VALUE.lo)],
            "adaptive": {"box_visits": adaptive["visits"], "leaf_count": len(adaptive["leaves"]),
                         "max_depth": depth, "leaves": adaptive["leaves"], "time": adaptive_time},
            "uniform": {**uniform, "time": uniform_time},
            "analytic_depth_upper": depth_upper,
            "analytic_uniform_leaves_upper": 2**depth_upper,
            "analytic_adaptive_visits_upper": 1 + 2 * parent_limit * depth_upper,
        })
    return {"grid_limit": grid_limit, "radius_ratio_upper": radius_ratio,
            "rejected_boxes_per_depth_upper": parent_limit, "cases": cases}


def without_measurements(value):
    if isinstance(value, dict):
        return {k: without_measurements(v) for k, v in value.items()
                if k not in ("time", "environment")}
    if isinstance(value, list):
        return [without_measurements(v) for v in value]
    return value


def main():
    options = ArgumentParser(description=__doc__)
    options.add_argument("--repeats", type=int, default=3)
    options.add_argument("--grid-limit", type=int, default=GRID_LIMIT)
    options.add_argument("--check", type=Path)
    args = options.parse_args()
    if args.repeats < 1 or args.grid_limit < 1:
        options.error("--repeats and --grid-limit must be positive")
    model, weights = seeded_attention(SEED)
    minimum = certify_minimum(model)
    band, c, epsilon, envelope = envelope_constants(model)
    receipt = {
        "environment": {"python": platform.python_version(), "system": platform.platform(),
                        "timer": "perf_counter_ns", "repeats": args.repeats},
        "model": weights, "domain": [axis.json() for axis in DOMAIN],
        "minimum": minimum, "envelope": envelope,
        "sweep": measure_sweep(model, band, c, epsilon, args.repeats, args.grid_limit),
    }
    if args.check:
        expected = json.loads(args.check.read_text())
        assert without_measurements(receipt) == without_measurements(expected)
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

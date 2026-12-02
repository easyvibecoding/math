#!/usr/bin/env python3
"""Serial comparisons with exact activation-mask enumeration."""

import argparse
import json
import os
import platform
import sys
import tracemalloc
from pathlib import Path
from statistics import median
from time import perf_counter_ns, sleep

from check_certificate import check_certificate
from check_polyhedral import box, exhaustive, witness_valid
from polyhedral_model import load_json, parse_problem
from verify_polyhedral import solve


def fold(depth):
    # State decodes z=h0-1-2*h1. The first neuron stays positive. The
    # second changes sign on genuine interior subintervals at every fold.
    first = [[1, 1], [1, "-1/2"]]
    next_layer = [[2, -4, -1], [2, -4, "-5/2"]]
    return {"dimension": 1, "input": box(1), "hidden": [first] + [next_layer] * (depth - 1),
            "target": [[1, 0, 0]]}


def examples():
    directory = Path(__file__).with_name("polyhedral_examples")
    yield "coupled_triangle", load_json(directory / "triangle.json"), "unsat"
    yield "axis_witness", load_json(directory / "witness.json"), "sat"
    # All-active is visited first by the baseline, but last by first-clipping.
    yield "all_active_witness", {
        "dimension": 6, "input": box(6),
        "hidden": [[[1] * 7, [-1] * 6 + [7]]] + [[[1, 0, 1], [0, 1, 1]]] * 2,
        "target": [[-1, 0, -3], [0, -1, -3]],
    }, "sat"
    for depth in (4, 6, 8):
        yield f"fold_{depth}", fold(depth), "unsat"


def timed(function):
    start = perf_counter_ns()
    result = function()
    return result, perf_counter_ns() - start


def allocation_peak(function):
    tracemalloc.start()
    try:
        function()
        return tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()


def serialized_size(certificate):
    return len(json.dumps(certificate, separators=(",", ":")).encode("utf-8"))


def load_average():
    return list(os.getloadavg()) if hasattr(os, "getloadavg") else None


def mac_cpu_ticks():
    import ctypes

    native = ctypes.CDLL(None)
    cpu_load_info = 3
    ticks = (ctypes.c_uint32 * 4)()
    count = ctypes.c_uint32(len(ticks))
    if native.host_statistics(native.mach_host_self(), cpu_load_info, ctypes.byref(ticks),
                              ctypes.byref(count)) != 0:
        raise OSError("could not read macOS host CPU counters")
    return tuple(ticks)


def idle_percentage(start, end):
    elapsed = [(after - before) % (2**32) for before, after in zip(start, end, strict=True)]
    total = sum(elapsed)
    cpu_state_idle = 2
    return round(100 * elapsed[cpu_state_idle] / total, 2) if total else None


def compare(name, data, expected, repeats):
    problem = parse_problem(data)
    certify = lambda: solve(problem)
    enumerate_masks = lambda: exhaustive(problem)
    certificate, producer_stats = certify()
    witness, baseline_stats = enumerate_masks()
    check = lambda: check_certificate(problem, certificate)
    if (check() != expected or (witness is not None) != (expected == "sat")
            or (witness is not None and not witness_valid(problem, witness))):
        raise ValueError(f"methods disagree on {name}")
    methods = {"produce": certify, "enumerate": enumerate_masks}
    samples = {method: [] for method in (*methods, "check")}
    before = load_average()
    for repeat in range(repeats):
        order = ("produce", "enumerate") if repeat % 2 == 0 else ("enumerate", "produce")
        for method in order:
            _, elapsed = timed(methods[method])
            samples[method].append(elapsed)
        _, elapsed = timed(check)
        samples["check"].append(elapsed)
    after = load_average()
    peaks = {method: allocation_peak(function) for method, function in (*methods.items(), ("check", check))}
    return {
        "case": name, "dimension": problem.dimension, "layers": len(problem.hidden), "status": expected,
        "wall_time_ns": samples, "median_ns": {name: median(times) for name, times in samples.items()},
        "python_peak_allocated_bytes": peaks, "certificate_bytes_compact_json": serialized_size(certificate),
        "first_clipping": producer_stats, "activation_masks": baseline_stats,
        "load_average_before_timing": before, "load_average_after_timing": after,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=4)
    parser.add_argument("--case", action="append", help="select named cases")
    parser.add_argument("--mac-cpu-idle", action="store_true",
                        help="record host idle percentages with two-second before/after samples on macOS")
    args = parser.parse_args()
    cases = [(name, data, expected) for name, data, expected in examples()
             if not args.case or name in args.case]
    if args.repeats < 1 or not cases:
        parser.error("provide at least one repeat and a known case")
    if args.mac_cpu_idle and sys.platform != "darwin":
        parser.error("--mac-cpu-idle requires macOS")
    if args.mac_cpu_idle:
        before = mac_cpu_ticks()
        sleep(2)
        start = mac_cpu_ticks()
    result = {
        "platform": platform.platform(), "python": platform.python_version(),
        "logical_cpus": os.cpu_count(), "repeats": args.repeats,
        "cases": [compare(name, data, expected, args.repeats) for name, data, expected in cases],
    }
    if args.mac_cpu_idle:
        end = mac_cpu_ticks()
        sleep(2)
        after = mac_cpu_ticks()
        result["host_cpu_idle_percent"] = {
            "sample_before_2s": idle_percentage(before, start),
            "whole_run_including_one_benchmark_process": idle_percentage(start, end),
            "sample_after_2s": idle_percentage(end, after),
        }
    print(json.dumps(result, indent=2), file=sys.stdout)


if __name__ == "__main__":
    main()

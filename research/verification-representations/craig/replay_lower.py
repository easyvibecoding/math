"""Replay the directed interval certificate and check its rational margins."""

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import platform
import shutil
from statistics import median
import subprocess
import tempfile
from time import perf_counter

from trig_bounds import dyadic_bounds


def check_interpolation():
    pi_upper = Fraction(22, 7)
    levels = (Fraction("0.484"), Fraction("0.459"), Fraction("0.4524"))
    for candidate, variance_coefficient in (("0.4502", 25), ("0.4504", 16)):
        for level, q in enumerate(levels):
            h = pi_upper / (24 * 2**level)
            k = Fraction(1, 64 * 2**level)
            margin = q*q - (Fraction(candidate) + h*h/2)**2 - h*h - variance_coefficient*k*k
            if margin <= 0:
                raise RuntimeError(f"nonpositive interpolation margin at level {level+1}")
            print(f"g > {candidate}, level {level+1}, margin {margin}")


def main():
    default_compiler = os.environ.get("CXX") or shutil.which("clang++") or "g++"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default=default_compiler, help="Clang or GCC C++ compiler")
    parser.add_argument("--compare-floating", action="store_true", help="time the uncertified midpoint sweep")
    parser.add_argument("--repeats", type=int, default=1)
    parser.add_argument("--timing-json", type=Path)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    source_dir = Path(__file__).resolve().parent
    compiler_version = subprocess.check_output([args.compiler, "--version"], text=True).splitlines()[0]
    version = compiler_version.lower()
    flags = ["-O3", "-std=c++20", "-ffp-contract=off"]
    if "clang" in version:
        flags += ["-ffp-model=strict"]
    elif "gcc" in version or "g++" in version or "free software foundation" in version:
        flags += ["-frounding-math", "-fno-fast-math"]
    else:
        parser.error("choose a Clang or GCC compiler for directed interval arithmetic")
    expected = (source_dir / "lower_counts.jsonl").read_bytes()
    start = perf_counter()
    sine_data = "".join(f"{lo} {hi}\n" for lo, hi in (dyadic_bounds(j) for j in range(576))).encode()
    table_seconds = perf_counter() - start
    print(f"Exact rational sine table: {table_seconds:.3f} s", flush=True)
    with tempfile.TemporaryDirectory(prefix="craig-lower-") as tmp:
        exe = Path(tmp) / "verify_lower"
        start = perf_counter()
        subprocess.run([args.compiler, *flags, source_dir / "verify_lower.cpp", "-o", exe], check=True)
        compile_seconds = perf_counter() - start
        modes = ((), ("--floating",)) if args.compare_floating else ((),)
        readings = {"Uncertified midpoint" if mode else "Directed interval": [] for mode in modes}
        for trial in range(-1, args.repeats):
            offset = trial % len(modes)
            for option in modes[offset:] + modes[:offset]:
                start = perf_counter()
                actual = subprocess.check_output([exe, *option], input=sine_data)
                elapsed = perf_counter() - start
                mode = "Uncertified midpoint" if option else "Directed interval"
                if actual != expected:
                    raise RuntimeError(f"{mode} counts differ from lower_counts.jsonl")
                if trial == 0:
                    print(actual.decode(), end="")
                if trial >= 0:
                    readings[mode].append(elapsed)
        timings = {}
        for mode, values in readings.items():
            middle = median(values)
            print(f"{mode} median corner sweep: {middle:.3f} s")
            timings[mode] = {"samples_s": values, "median_s": middle,
                             "mad_s": median(abs(x-middle) for x in values)}
    check_interpolation()
    if args.timing_json:
        args.timing_json.write_text(json.dumps({
            "platform": platform.platform(), "python": platform.python_version(),
            "compiler": compiler_version, "compiler_flags": flags,
            "method_order": "one warmup per method, then alternating interval and midpoint",
            "compilation_s": compile_seconds, "sine_table_s": table_seconds, "methods": timings,
        }, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()

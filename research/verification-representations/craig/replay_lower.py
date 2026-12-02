"""Replay the directed interval certificate and check its rational margins."""

import argparse
from fractions import Fraction
import os
from pathlib import Path
import shutil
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
    args = parser.parse_args()
    source_dir = Path(__file__).resolve().parent
    version = subprocess.check_output([args.compiler, "--version"], text=True).lower()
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
    print(f"Exact rational sine table: {perf_counter()-start:.3f} s", flush=True)
    with tempfile.TemporaryDirectory(prefix="craig-lower-") as tmp:
        exe = Path(tmp) / "verify_lower"
        subprocess.run([args.compiler, *flags, source_dir / "verify_lower.cpp", "-o", exe], check=True)
        modes = ((), ("--floating",)) if args.compare_floating else ((),)
        for flags in modes:
            start = perf_counter()
            actual = subprocess.check_output([exe, *flags], input=sine_data)
            elapsed = perf_counter() - start
            mode = "Uncertified midpoint" if flags else "Directed interval"
            print(actual.decode(), end="")
            if actual != expected:
                raise RuntimeError(f"{mode} counts differ from lower_counts.jsonl")
            print(f"{mode} corner sweep: {elapsed:.3f} s")
    check_interpolation()


if __name__ == "__main__":
    main()

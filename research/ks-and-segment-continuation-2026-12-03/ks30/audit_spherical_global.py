#!/usr/bin/env python3
"""Independent rational replay of the universal disjoint-bases bound."""

import argparse
from fractions import Fraction as Q
import json
from math import isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
T = Q(93, 200)
DELTA = 1 - 2*T
LAMBDA = Q(57, 16000)


def ceil(value):
    return -((-value.numerator) // value.denominator)


def decimal_up(value):
    printed = ceil(10**8 * value)
    return f"{printed//10**8}.{printed%10**8:08d}"


def sqrt_upper(number):
    scale = 10**12
    root = isqrt(number.numerator * scale**2 // number.denominator)
    return Q(root if root**2 * number.denominator == number.numerator * scale**2 else root + 1, scale)


def upper_pair():
    """A left staircase after conditioning on the absolute third coordinate."""
    inverse6 = Q(1, 6)
    subdiv = 16384
    scale = 10**14
    accum = 0
    for i in range(subdiv):
        v2 = Q(i*i, subdiv*subdiv)
        w = DELTA * (1-v2) / (1-DELTA*v2)
        accum += ceil(scale * (w + inverse6*w**3 + w**5 / (1-w*w)))
    return 2 * sqrt_upper(DELTA) * Q(accum, scale*subdiv) / Q(314159, 100000)


def check(executable):
    def atan_bracket(base):
        partial = sum(Q((-1)**j, (2*j+1)*base**(2*j+1)) for j in range(8))
        return partial, partial + Q(1, 17*base**17)

    lo5, hi5 = atan_bracket(5)
    lo239, hi239 = atan_bracket(239)
    if not Q(314159, 100000) < 16*lo5 - 4*hi239 <= 16*hi5 - 4*lo239 < Q(314160, 100000):
        raise ValueError("the independent pi enclosure failed")
    run = subprocess.run([executable], check=True, capture_output=True, text=True)
    header, *rows = run.stdout.splitlines()
    bins, coordinates, scale = map(int, header.split())
    if (bins, coordinates, scale) != (96, 384, 10**13):
        raise ValueError("unexpected directed integration settings")
    area = {}
    for line in rows:
        i, j, joint, suppressed = map(int, line.split())
        if (i, j) in area or not (0 <= i < bins and 0 <= j < bins and
                                  0 <= joint <= scale and 0 <= suppressed <= scale):
            raise ValueError("invalid integral record")
        area[i, j] = (joint, suppressed)
    if len(area) != bins**2 or any(area[i, j] != area[j, i] for i, j in area):
        raise ValueError("the integral does not cover the symmetric domain")
    factors = [1 - 2*Q(i*i*bins*bins, (bins*bins+i*i)**2) for i in range(bins)]
    intercept, box = min((Q(joint + 5*suppressed, 5*scale) -
                          LAMBDA*(factors[i]+factors[j]+factors[i]*factors[j]-1), (i, j))
                         for (i, j), (joint, suppressed) in area.items())
    q = upper_pair()
    p = 3*sqrt_upper(T) - 2 + 3*q
    upper_zero = 10*p + 45*(q-intercept) - 30*LAMBDA
    defect_slope = -q + intercept + 2*LAMBDA
    nine = 9*p + 36*q
    if upper_zero >= 1 or defect_slope >= 0 or nine >= 1:
        raise ValueError("could not certify the universal bound")
    return {"threshold": str(T), "angles": bins, "coordinates": coordinates,
            "energy_slope": str(LAMBDA), "intercept": str(intercept), "lowest_box": box,
            "pair_upper": str(q), "maximum_failure_upper": str(upper_zero),
            "upward_decimal": decimal_up(upper_zero), "defect_coefficient": str(defect_slope),
            "at_most_nine_failure_upper": decimal_up(nine)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="c++")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="ks11-independent-sphere-") as directory:
        exe = Path(directory) / "sphere"
        subprocess.run([args.compiler, "-O3", "-std=c++17", HERE / "IndependentSpherical.cpp",
                        "-o", exe], check=True)
        result = check(exe)
    print(json.dumps(result, indent=2))

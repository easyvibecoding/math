#!/usr/bin/env python3
"""Produce or check exact v2 solver certificates for the synthetic axis threshold."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "width-two-relu"))

from check_certificate import check_certificate
from polyhedral_model import load_json, parse_problem


FORMAT = "synthetic-axis-threshold-v1"
CASES = (("99/100", "unsat"), ("1", "sat"), ("101/100", "sat"))


def problem_at(radius):
    r = Fraction(radius)
    return {
        "dimension": 1,
        "input": [[-1, str(r - 1)], [1, str(1 + r)]],
        # The affine prefix, first exit, and axis suffix in SyntheticAxis.lean.
        "hidden": [
            [[1, 3], [0, 1]],
            [[1, 0, 0], [0, 0, -1]],
            [[1, 2, -3], [0, 0, 1]],
        ],
        # The final state is nonnegative, so this inequality means equality.
        "target": [[1, 0, 0]],
    }


def generate():
    from verify_polyhedral import solve

    cases = []
    for radius, _ in CASES:
        problem = problem_at(radius)
        certificate, _ = solve(parse_problem(problem))
        cases.append({"radius": radius, "problem": problem, "certificate": certificate})
    return {"format": FORMAT, "cases": cases}


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def check(bundle):
    if not isinstance(bundle, dict) or bundle.keys() != {"format", "cases"} or bundle["format"] != FORMAT:
        raise ValueError("unrecognized synthetic-axis certificate bundle")
    entries = bundle["cases"]
    if not isinstance(entries, list) or len(entries) != len(CASES):
        raise ValueError("certificate bundle must contain all three fixed radii in order")

    outcomes = {}
    for (radius, expected), entry in zip(CASES, entries, strict=True):
        if not isinstance(entry, dict) or entry.keys() != {"radius", "problem", "certificate"}:
            raise ValueError(f"invalid case at radius {radius}")
        problem = problem_at(radius)
        if entry["radius"] != radius or canonical(entry["problem"]) != canonical(problem):
            raise ValueError(f"query differs from the fixed instance at radius {radius}")
        status = check_certificate(parse_problem(problem), entry["certificate"])
        if status != expected:
            raise ValueError(f"radius {radius} expected {expected}, received {status}")
        outcomes[radius] = status
    return outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("generate", "check"))
    parser.add_argument("bundle", type=Path)
    args = parser.parse_args()

    try:
        if args.action == "generate":
            bundle = generate()
            outcomes = check(bundle)
            args.bundle.write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")
        else:
            outcomes = check(load_json(args.bundle))
    except (ValueError, OSError, ArithmeticError) as error:
        parser.exit(1, f"rejected: {error}\n")
    print(json.dumps({"valid": True, "radii": outcomes}))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Produce an exact reachability certificate for a width-two ReLU network."""

import argparse
import json
import sys
from pathlib import Path

from exact_lp import minimize
from polyhedral_model import FORMAT, ZERO, branches, dot, enable_large_cli_rationals, load_json, parse_problem
from polyhedral_suffix import search_suffix


def solve(problem):
    """Return a proof certificate and counters for a parsed problem."""
    stats = dict(branches_examined=0, lp_calls=0, suffix_calls=0, peak_segments=0,
                 segments_over_suffix_layers=0)

    def optimize(rows, objective):
        stats["lp_calls"] += 1
        result = minimize(rows, objective)
        if result.status not in ("optimal", "infeasible"):
            raise ArithmeticError(f"unexpected LP status for bounded branch: {result.status}")
        return result

    def search(initial, branch):
        stats["suffix_calls"] += 1
        point, counts = search_suffix(initial, branch.suffix, branch.target)
        stats["peak_segments"] = max(stats["peak_segments"], max(counts))
        stats["segments_over_suffix_layers"] += sum(counts)
        return point

    def witness(point):
        return {"format": FORMAT, "status": "sat", "input": list(map(str, point))}, stats

    proofs = []
    origin = (ZERO, ZERO)
    zero_objective = (ZERO,) * problem.dimension
    for branch in branches(problem):
        stats["branches_examined"] += 1
        objective = branch.axes[0][1][:-1] if branch.axes else zero_objective
        first = optimize(branch.rows, objective)
        if first.status == "infeasible":
            proofs.append({"key": branch.key, "kind": "empty",
                           "weights": list(map(str, first.multipliers))})
            continue
        if branch.axes is None:
            return witness(first.point)
        if not branch.axes:
            if search((origin, origin), branch) is not None:
                return witness(first.point)
            proofs.append({"key": branch.key, "kind": "point", "point": list(map(str, first.point))})
            continue

        axis, affine = branch.axes[0]
        second = optimize(branch.rows, tuple(-a for a in objective))
        if second.status != "optimal":
            raise ArithmeticError("a feasible branch became infeasible when the objective changed")
        lo = dot(objective, first.point) + affine[-1]
        hi = dot(objective, second.point) + affine[-1]
        segment = ((lo, ZERO), (hi, ZERO)) if axis == 0 else ((ZERO, lo), (ZERO, hi))
        source = search(segment, branch)
        if source is not None:
            if lo == hi:
                return witness(first.point)
            t = (source[axis] - lo) / (hi - lo)
            return witness(tuple(x + t * (y - x) for x, y in zip(first.point, second.point, strict=True)))
        proofs.append({"key": branch.key, "kind": "axis",
                       "lower": {"value": str(lo), "weights": list(map(str, first.multipliers))},
                       "upper": {"value": str(hi), "weights": list(map(str, second.multipliers))}})
    return {"format": FORMAT, "status": "unsat", "branches": proofs}, stats


def main():
    enable_large_cli_rationals()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--stats", action="store_true", help="write counters to stderr")
    args = parser.parse_args()
    try:
        problem = parse_problem(load_json(args.instance))
        certificate, stats = solve(problem)
    except (ValueError, OSError, ArithmeticError) as error:
        parser.exit(2, f"error: {error}\n")
    print(json.dumps(certificate, indent=2))
    if args.stats:
        print(json.dumps(stats), file=sys.stderr)


if __name__ == "__main__":
    main()

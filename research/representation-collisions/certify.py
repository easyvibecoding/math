#!/usr/bin/env python3
"""Generate or independently check the fixed representation-collision queries."""

import argparse
import json
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


VERIFIER_DIRECTORY = Path(__file__).resolve().parents[1] / "width-two-relu"
sys.path.insert(0, str(VERIFIER_DIRECTORY))

from check_certificate import check_certificate
from polyhedral_model import load_json, parse_problem


FORMAT = "representation-collisions-v1"
LABELS = (-1, 1)
NEAR = Fraction(99, 100)
CONTACT = Fraction(1)
ABOVE = Fraction(101, 100)
WIDE = Fraction(3, 2)


@dataclass(frozen=True)
class Query:
    identifier: str
    problem: dict
    expected: str


def interval_rows(index, lower, upper):
    coefficients = [int(j == index) for j in range(2)]
    return [coefficients + [str(upper)], [-a for a in coefficients] + [str(-lower)]]


def slice_rows(lower, upper, label):
    return interval_rows(0, lower, upper) + interval_rows(1, label, label)


def error_target(readout, label, direction, threshold):
    weight_u, weight_label, bias = readout
    return [[-direction * weight_u, -direction * weight_label,
             str(direction * (bias - label) - threshold)]]


def loss_queries(group, radius, *, retain=False, readout=(1, 0, -3), rectangular=False):
    weight_u, weight_label, bias = readout
    layer = [[1, 0, 3], [0, 1, 1] if retain else [0, 0, 0]]
    for label in LABELS:
        lower, upper = (-1 - radius, 1 + radius) if rectangular else (label - radius, label + radius)
        inputs = slice_rows(lower, upper, label)
        # Throughout this benchmark the shifted first coordinate is positive.
        # Compute the expected threshold independently from the endpoint formula.
        endpoint_errors = (
            weight_u * (u + 3) + weight_label * (label + 1 if retain else 0) + bias - label
            for u in (lower, upper)
        )
        errors = tuple(endpoint_errors)
        for direction in (-1, 1):
            expected = "sat" if max(direction * error for error in errors) >= 1 else "unsat"
            identifier = f"{group}/{radius}/label={label:+d}/direction={direction:+d}"
            target = error_target(readout, label, direction, 1)
            yield Query(identifier, dict(dimension=2, input=inputs, hidden=[layer], target=target), expected)


def collision_query(radius, *, retain=False):
    # The two input coordinates are u_- and u_+; their labels are fixed.
    inputs = interval_rows(0, -1 - radius, -1 + radius)
    inputs += interval_rows(1, 1 - radius, 1 + radius)
    parallel_first_features = [[1, 0, 3], [0, 1, 3]]
    # Equality of the second features is a constant constraint on these slices.
    label_feature_gap = 2 if retain else 0
    target = [[1, -1, 0], [-1, 1, 0], [0, 0, -label_feature_gap]]
    identifier = f"{'retained-collision' if retain else 'collision'}/{radius}"
    expected = "sat" if radius >= 1 and not retain else "unsat"
    return Query(identifier, dict(dimension=2, input=inputs, hidden=[parallel_first_features],
                                  target=target), expected)


def readout_queries():
    # The unknown input (a, c) parameterizes a score a*u+c.
    labelled_points = ((-2, -1), (-1, 1), (1, -1), (2, 1))
    for omit, expected in ((None, "unsat"), (1, "sat")):
        margin = [[-label * u, -label, -1] for u, label in labelled_points if u != omit]
        identifier = "affine-unit-margin/all" if omit is None else "affine-unit-margin/omit-u=1"
        yield Query(identifier, dict(dimension=2, input=[], hidden=[], target=margin), expected)


def lipschitz_queries():
    threshold = Fraction(1, 2)
    for slope in (50, 100):
        layers = [[[1, 0, 3], [0, 0, 0]],
                  [[slope, 0, 1 - 3 * slope], [slope, 0, -1 - 3 * slope]]]
        for label in LABELS:
            lower, upper = label - NEAR, label + NEAR
            errors = tuple(max(-1, min(1, slope * u)) - label for u in (lower, upper))
            for direction in (-1, 1):
                expected = "sat" if max(direction * error for error in errors) >= threshold else "unsat"
                identifier = f"clipped-lipschitz/{slope}/label={label:+d}/direction={direction:+d}"
                target = error_target((1, -1, -1), label, direction, threshold)
                yield Query(identifier, dict(dimension=2, input=slice_rows(lower, upper, label),
                                             hidden=layers, target=target), expected)


def queries():
    for radius in (NEAR, CONTACT, ABOVE, WIDE):
        yield from loss_queries("fixed-loss", radius)
    for radius in (NEAR, CONTACT, ABOVE):
        yield collision_query(radius)
    yield collision_query(WIDE, retain=True)
    yield from loss_queries("rescue", WIDE, retain=True, readout=(0, 1, -1))
    yield from loss_queries("retained-but-ignored", WIDE, retain=True)
    yield from loss_queries("bad-readout", NEAR, readout=(-1, 0, 3))
    yield from loss_queries("rectangular-relaxation", NEAR, rectangular=True)
    yield from readout_queries()
    yield from lipschitz_queries()


def canonical_json(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def check_bundle(bundle):
    if type(bundle) is not dict or bundle.keys() != {"format", "queries"} or bundle["format"] != FORMAT:
        raise ValueError("unknown bundle format")
    entries = bundle["queries"]
    definitions = tuple(queries())
    if type(entries) is not list or len(entries) != len(definitions):
        raise ValueError("bundle must contain the complete fixed query suite")

    counts = Counter()
    for query, entry in zip(definitions, entries, strict=True):
        if type(entry) is not dict or entry.keys() != {"id", "problem", "certificate"}:
            raise ValueError(f"{query.identifier}: invalid query record")
        if entry["id"] != query.identifier or canonical_json(entry["problem"]) != canonical_json(query.problem):
            raise ValueError(f"{query.identifier}: query identifier or mathematics was changed")
        try:
            status = check_certificate(parse_problem(query.problem), entry["certificate"])
        except ValueError as error:
            raise ValueError(f"{query.identifier}: {error}") from error
        if status != query.expected:
            raise ValueError(f"{query.identifier}: expected {query.expected}, got {status}")
        counts[status] += 1
    return {"queries": len(definitions), "sat": counts["sat"], "unsat": counts["unsat"]}


def generate_bundle():
    from verify_polyhedral import solve

    entries = []
    for query in queries():
        certificate, _ = solve(parse_problem(query.problem))
        entries.append({"id": query.identifier, "problem": query.problem, "certificate": certificate})
    return {"format": FORMAT, "queries": entries}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("generate", "check"))
    parser.add_argument("bundle", type=Path)
    args = parser.parse_args()
    try:
        if args.action == "generate":
            bundle = generate_bundle()
            counts = check_bundle(bundle)
            args.bundle.write_text(json.dumps(bundle, indent=2) + "\n")
        else:
            counts = check_bundle(load_json(args.bundle))
    except (OSError, ValueError, ArithmeticError) as error:
        parser.exit(1, f"rejected: {error}\n")
    print(json.dumps({"valid": True, **counts}))


if __name__ == "__main__":
    main()

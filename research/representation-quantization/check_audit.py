#!/usr/bin/env python3
"""Check emitted groups, predictions, and collision-witness coordinates.

Full encoder replay is needed to verify that the recorded features came from
the model and dataset.
"""

import argparse
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path


DIMENSIONS = {"native": 128, "pca2": 2, "pca4": 4}
BIT_NAMES = tuple(f"b{bits:02d}" for bits in range(16, 0, -1))
HEAD_BITS = [16, 12, 8, 7, 6, 5, 4, 3, 2, 1]
HEAD_NAMES = ("raw", "clipped", *(f"b{bits:02d}" for bits in HEAD_BITS))
PAIRED = {
    "affine_refit_vs_frozen": ("affine_refit", "affine_frozen"),
    "nonlinear_refit_vs_frozen": ("nonlinear_refit", "nonlinear_frozen"),
    "nonlinear_vs_affine_refit": ("nonlinear_refit", "affine_refit"),
    "nonlinear_refit_vs_frozen_affine": ("nonlinear_refit", "affine_frozen"),
}
PROBE_NAMES = {head for pair in PAIRED.values() for head in pair}
COUNT_NAMES = {"occupied", "mixed", "mixed_rows", "opposite_pairs", "error_floor"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fields(value, names, context):
    require(type(value) is dict and value.keys() == set(names), f"{context}: unexpected keys")


def load(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, f"duplicate JSON key: {key}")
            result[key] = value
        return result

    return json.loads(path.read_text(), object_pairs_hook=unique)


def equal_int(actual, expected, context):
    require(type(actual) is int and actual == expected, f"{context}: expected {expected}")


def finite(value, context):
    require(type(value) in (int, float) and math.isfinite(value), f"{context}: nonfinite number")
    return value


def vector(values, length, valid, context):
    require(type(values) is list and len(values) == length and all(map(valid, values)),
            f"{context}: invalid vector")
    return values


def group_vector(values, length, context):
    groups = vector(values, length, lambda x: type(x) is int and x >= 0, context)
    occupied = set(groups)
    require(occupied == set(range(len(occupied))), f"{context}: noncanonical group IDs")
    return groups


def binary(value):
    return type(value) is int and value in (0, 1)


def partition_refines(fine, coarse, context):
    seen = {}
    for small, large in zip(fine, coarse, strict=True):
        require(seen.setdefault(small, large) == large, f"{context}: finer cell split")


def collision(groups, labels, ids, token_groups=None):
    cells = {}
    for row, (group, label) in enumerate(zip(groups, labels, strict=True)):
        cells.setdefault(group, ([], []))[label].append(row)
    mixed = [(index, sides) for index, sides in cells.items() if all(sides)]
    witness = None
    if mixed:
        group, sides = min(mixed)
        negative, positive = (min(side, key=ids.__getitem__) for side in sides)
        witness = {"negative_id": ids[negative], "positive_id": ids[positive]}
        if token_groups is not None:
            witness["group_id"] = group
            witness["same_token_group"] = token_groups[negative] == token_groups[positive]
    return {
        "occupied": len(cells), "mixed": len(mixed),
        "mixed_rows": sum(len(a) + len(b) for _, (a, b) in mixed),
        "opposite_pairs": sum(len(a) * len(b) for _, (a, b) in mixed),
        "error_floor": sum(min(len(a), len(b)) for _, (a, b) in mixed),
        "witness": witness,
    }


def check_collision(report, observed, context, added=None):
    fields(report, {*COUNT_NAMES, "witness"} if added is None else
           {*COUNT_NAMES, "witness", "new_opposite_pairs_over_clipped"}, context)
    for name in COUNT_NAMES:
        equal_int(report[name], observed[name], f"{context}/{name}")
    require(json.dumps(report["witness"], sort_keys=True) ==
            json.dumps(observed["witness"], sort_keys=True), f"{context}: wrong witness")
    if added is not None:
        equal_int(report["new_opposite_pairs_over_clipped"], added, f"{context}/new pairs")


def clipped_coordinates(values, dimension, context):
    encoded = vector(values, dimension, lambda item: type(item) is str, context)
    numeric = []
    for item in encoded:
        try:
            value = float.fromhex(item)
        except (ValueError, OverflowError) as error:
            raise ValueError(f"{context}: invalid hexadecimal coordinate") from error
        require(math.isfinite(value) and abs(value) <= 3 and value.hex() == item,
                f"{context}: coordinate must be canonical finite float hex in [-3, 3]")
        numeric.append(value)
    return numeric


def witness_codes(coordinates, bits):
    levels = 2**bits
    result = []
    for coordinate in coordinates:
        location = (Fraction.from_float(coordinate) + 3) * levels / 6
        result.append(min(levels - 1, location.numerator // location.denominator))
    return result


def check_first_witness(witness, bits, dimension, entries, indices, labels, token_groups, context):
    if bits is None:
        require(witness is None, f"{context}: witness supplied without a new collision")
        return
    fields(witness, {"bits", "negative_id", "positive_id", "code", "negative_code_at_one_more_bit",
                     "positive_code_at_one_more_bit", "same_token_group",
                     "clipped_l2_before_quantization", "negative_clipped_hex",
                     "positive_clipped_hex"}, context)
    equal_int(witness["bits"], bits, f"{context}/bits")
    negative_id, positive_id = witness["negative_id"], witness["positive_id"]
    require(type(negative_id) is str and type(positive_id) is str
            and negative_id in indices and positive_id in indices, f"{context}: unknown witness ID")
    a, b = indices[negative_id], indices[positive_id]
    require(labels[a] == 0 and labels[b] == 1, f"{context}: witness labels are not opposite")
    groups = entries[f"b{bits:02d}"]["groups"]
    clipped_groups = entries["clipped"]["groups"]
    require(groups[a] == groups[b] and clipped_groups[a] != clipped_groups[b],
            f"{context}: pair did not first merge from distinct clipped features")
    require(witness["same_token_group"] is (token_groups[a] == token_groups[b]),
            f"{context}: incorrect token grouping")
    negative_coordinates, positive_coordinates = (
        clipped_coordinates(witness[key], dimension, f"{context}/{key}")
        for key in ("negative_clipped_hex", "positive_clipped_hex")
    )
    distance = math.dist(negative_coordinates, positive_coordinates) / math.sqrt(dimension)
    reported_distance = finite(witness["clipped_l2_before_quantization"], context)
    require(distance > 0 and reported_distance > 0
            and math.isclose(distance, reported_distance, rel_tol=1e-12), f"{context}: wrong clipped distance")

    def code(name, depth):
        return vector(witness[name], dimension, lambda x: type(x) is int and 0 <= x < 2**depth,
                      f"{context}/{name}")

    coarse = code("code", bits)
    require(witness_codes(negative_coordinates, bits) == witness_codes(positive_coordinates, bits) == coarse,
            f"{context}: recorded coordinates do not give the common code")
    finer_names = ("negative_code_at_one_more_bit", "positive_code_at_one_more_bit")
    if bits == 16:
        require(all(witness[name] is None for name in finer_names),
                f"{context}: expected no finer code at 16 bits")
        return
    finer_groups = entries[f"b{bits + 1:02d}"]["groups"]
    require(finer_groups[a] != finer_groups[b], f"{context}: pair already collided one bit earlier")
    fine_negative, fine_positive = (code(name, bits + 1) for name in finer_names)
    require(fine_negative != fine_positive
            and [x >> 1 for x in fine_negative] == [x >> 1 for x in fine_positive] == coarse,
            f"{context}: finer codes are not distinct children of the common code")
    require(witness_codes(negative_coordinates, bits + 1) == fine_negative
            and witness_codes(positive_coordinates, bits + 1) == fine_positive,
            f"{context}: recorded coordinates do not give the finer codes")


def check_level(report, entry, groups, observed, labels, sources, heads, config, validation_n, context):
    fields(report, {"collision", "cross_label_distance", "heads", "paired_changes"}, context)
    fields(entry, {"groups", "predictions"}, f"{context}/audit")
    distance = report["cross_label_distance"]
    fields(distance, {"minimum", "median"}, f"{context}/distances")
    low = finite(distance["minimum"], f"{context}/minimum")
    med = finite(distance["median"], f"{context}/median")
    require(0 <= low <= med and (low == 0) == bool(observed["mixed"])
            and (med == 0) == (observed["mixed_rows"] > len(labels) // 2),
            f"{context}: distance-zero status disagrees with groups")
    fields(report["heads"], heads, f"{context}/heads")
    predictions = entry["predictions"]
    fields(predictions, heads, f"{context}/predictions")
    errors = {}
    for head in heads:
        where = f"{context}/{head}"
        row = report["heads"][head]
        expected_fields = {"errors", "error_rate", "errors_by_source"}
        if head != "pretrained_head":
            expected_fields.update(("lipschitz_upper_bound", "train_regularized_objective",
                                    "convex_objective_gap_upper_bound", "iterations",
                                    "validation_errors"))
        fields(row, expected_fields, where)
        if head != "pretrained_head":
            require(0 <= finite(row["lipschitz_upper_bound"], where) <= config["readout_cap"] + 1e-12
                    and finite(row["train_regularized_objective"], where) >= 0
                    and 0 <= finite(row["convex_objective_gap_upper_bound"], where) <= 1e-7
                    and type(row["iterations"]) is int and row["iterations"] >= 0
                    and type(row["validation_errors"]) is int
                    and 0 <= row["validation_errors"] <= validation_n, f"{where}: invalid fit summary")
        predicted = vector(predictions[head], len(labels), binary, where)
        partition_refines(groups, predicted, f"{where}/deterministic readout")
        missed = [guess != truth for guess, truth in zip(predicted, labels, strict=True)]
        errors[head] = missed
        total = sum(missed)
        require(total >= observed["error_floor"], f"{where}: below the collision floor")
        equal_int(row["errors"], total, f"{where}/errors")
        require(finite(row["error_rate"], where) == total / len(labels), f"{where}: wrong rate")
        fields(row["errors_by_source"], set(sources), f"{where}/sources")
        per_source = Counter(source for source, wrong in zip(sources, missed, strict=True) if wrong)
        for source in row["errors_by_source"]:
            equal_int(row["errors_by_source"][source], per_source[source], f"{where}/{source}")

    fields(report["paired_changes"], PAIRED, f"{context}/paired changes")
    for name, (new, old) in PAIRED.items():
        row = report["paired_changes"][name]
        fields(row, {"corrected", "new_errors"}, f"{context}/{name}")
        changes = Counter(zip(errors[old], errors[new], strict=True))
        equal_int(row["corrected"], changes[True, False], f"{context}/{name}/corrected")
        equal_int(row["new_errors"], changes[False, True], f"{context}/{name}/new errors")


def check(results, audit):
    require(results["format"] == "representation-quantization-v1", "unknown results format")
    fields(audit, {"format", "test_ids", "labels", "sources", "token_groups", "spaces"}, "audit")
    require(audit["format"] == "representation-quantization-audit-v1", "unknown audit format")
    n = results["test_n"]
    require(type(n) is int and n > 1, "invalid test size")
    ids = vector(audit["test_ids"], n, lambda x: type(x) is str and bool(x), "IDs")
    require(len(set(ids)) == n, "duplicate test ID")
    indices = {entry: index for index, entry in enumerate(ids)}
    labels = vector(audit["labels"], n, binary, "labels")
    require(set(labels) == {0, 1}, "test requires both labels")
    sources = vector(audit["sources"], n, lambda x: x in ("amazon", "imdb", "yelp"), "sources")
    token_groups = group_vector(audit["token_groups"], n, "token groups")
    check_collision(results["token_collisions_in_test"], collision(token_groups, labels, ids), "token groups")
    test_split = results["splits"]["test"]
    equal_int(test_split["rows"], n, "test rows")
    equal_int(test_split["positive"], sum(labels), "test positive count")
    fields(test_split["by_source"], {"amazon", "imdb", "yelp"}, "test split sources")
    for name in test_split["by_source"]:
        equal_int(test_split["by_source"][name], sources.count(name), f"test split/{name}")
    validation_n = results["splits"]["validation"]["rows"]
    require(type(validation_n) is int and validation_n > 0, "invalid validation size")

    config = results["config"]
    require(config["readout_bits"] == HEAD_BITS and config["audited_bits"] == list(range(16, 0, -1)),
            "missing or duplicated precision configuration")
    equal_int(config["score_tie_label"], 0, "tie label")
    require(finite(config["readout_cap"], "readout cap") > 0, "invalid readout cap")
    fields(results["spaces"], DIMENSIONS, "result spaces")
    fields(audit["spaces"], DIMENSIONS, "audit spaces")
    first = {}
    for space, dimension in DIMENSIONS.items():
        report = results["spaces"][space]
        entries = audit["spaces"][space]
        equal_int(report["dimension"], dimension, f"{space}/dimension")
        fields(report["collision_sweep"], BIT_NAMES, f"{space}/collision sweep")
        fields(report["head_sweep"], HEAD_NAMES, f"{space}/head sweep")
        fields(entries, ("raw", "clipped", *BIT_NAMES), f"{space}/audit levels")
        heads = PROBE_NAMES | ({"pretrained_head"} if space == "native" else set())

        previous = clipped_pairs = None
        first[space] = None
        for name in ("raw", "clipped", *BIT_NAMES):
            context = f"{space}/{name}"
            entry = entries[name]
            groups = group_vector(entry["groups"], n, context)
            if previous is not None:
                partition_refines(previous, groups, context)
            previous = groups
            observed = collision(groups, labels, ids, token_groups if name in HEAD_NAMES else None)
            if name == "clipped":
                clipped_pairs = observed["opposite_pairs"]
            added = None
            if name in BIT_NAMES:
                added = observed["opposite_pairs"] - clipped_pairs
                require(added >= 0, f"{context}: pair count below clipped")
                check_collision(report["collision_sweep"][name], observed, context, added)
                if added and first[space] is None:
                    first[space] = int(name[1:])
            if name in HEAD_NAMES:
                level = report["head_sweep"][name]
                check_collision(level["collision"], observed, context, added)
                check_level(level, entry, groups, observed, labels, sources, heads, config,
                            validation_n, context)
            else:
                fields(entry, {"groups"}, f"{context}/audit")
        reported_first = report["highest_bit_depth_with_new_cross_label_collision"]
        require(type(reported_first) is type(first[space]) and reported_first == first[space],
                f"{space}: wrong first new collision bit depth")
        require("first_new_collision_witness" in report, f"{space}: missing first collision witness field")
        check_first_witness(report["first_new_collision_witness"], first[space], dimension,
                            entries, indices, labels, token_groups, f"{space}/first collision")
    return {"valid": True, "test_n": n, "first_new_collision_by_space": first}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("audit", type=Path)
    args = parser.parse_args()
    try:
        outcome = check(load(args.results), load(args.audit))
    except (ValueError, OSError, KeyError, TypeError, OverflowError) as error:
        parser.exit(1, f"rejected: {error}\n")
    print(json.dumps(outcome))


if __name__ == "__main__":
    main()

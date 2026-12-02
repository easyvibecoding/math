#!/usr/bin/env python3
"""Run a fixed-encoder, fixed-split precision sweep and save exact group memberships."""

import argparse
from hashlib import file_digest, sha256
import json
import os
import platform
from pathlib import Path

for thread_setting in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                       "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[thread_setting] = "1"

import numpy as np

from geometry import (clip_features, clipping_counts, collision_counts, cross_label_distances,
                      quantize, representations)
from readouts import choose_centers, design_matrix, fit


LEVELS = (16, 12, 8, 7, 6, 5, 4, 3, 2, 1)
CAP = 6.0
RIDGE = 0.001
CENTER_COUNT = 48
CENTER_SEED = 20261202


def read_features(path):
    with np.load(path, allow_pickle=False) as data_file:
        data = {name: data_file[name] for name in data_file.files}
    features = data["features"]
    count = len(features)
    if features.shape != (count, 128) or not np.isfinite(features).all():
        raise ValueError("expected 128 finite pooled features per row")
    for name in ("labels", "ids", "sources", "split", "token_digest", "original_score"):
        if data[name].shape != (count,):
            raise ValueError(f"unexpected shape for {name}")
    if len(set(data["ids"])) != count or set(data["labels"]) != {0, 1}:
        raise ValueError("IDs must be distinct and labels must be binary")
    if set(data["split"]) != {"train", "validation", "test"}:
        raise ValueError("expected train, validation and test partitions")
    if (data["head_weight"].shape != (128,) or data["head_bias"].shape != ()
            or not np.isfinite(data["head_weight"]).all() or not np.isfinite(data["head_bias"])
            or not np.isfinite(data["original_score"]).all()):
        raise ValueError("expected a finite original margin and affine classifier")
    tokens_by_split = {name: set(data["token_digest"][data["split"] == name])
                       for name in ("train", "validation", "test")}
    if len(set.union(*tokens_by_split.values())) != sum(map(len, tokens_by_split.values())):
        raise ValueError("a token group crosses partitions")
    return data


def group_ids(rows):
    _, representative, groups = np.unique(rows, axis=0, return_index=True, return_inverse=True)
    return representative, groups.reshape(-1)


def new_collision_witness(z, bits, labels, ids, token_digest):
    coarser, _ = quantize(z, bits)
    _, groups = group_ids(coarser)
    clipped = clip_features(z)
    finer, _ = quantize(z, bits + 1) if bits < 16 else (None, None)
    for a in np.flatnonzero(labels == 0):
        candidates = np.flatnonzero((labels == 1) & (groups == groups[a]))
        for b in candidates:
            if np.array_equal(clipped[a], clipped[b]):
                continue
            return {
                "bits": bits, "negative_id": str(ids[a]), "positive_id": str(ids[b]),
                "code": coarser[a].tolist(),
                "negative_clipped_hex": [float(value).hex() for value in clipped[a]],
                "positive_clipped_hex": [float(value).hex() for value in clipped[b]],
                "negative_code_at_one_more_bit": None if finer is None else finer[a].tolist(),
                "positive_code_at_one_more_bit": None if finer is None else finer[b].tolist(),
                "same_token_group": bool(token_digest[a] == token_digest[b]),
                "clipped_l2_before_quantization": float(np.linalg.norm(clipped[a] - clipped[b]) / np.sqrt(z.shape[1])),
            }
    raise AssertionError("the reported new collision lacks a distinct pre-quantization pair")


def summarize_head(scores, groups, labels, sources):
    pred = np.asarray(scores > 0, dtype=np.int8)
    errors = pred != labels
    if len(np.unique(np.column_stack((groups, pred)), axis=0)) != len(np.unique(groups)):
        raise AssertionError("identical inputs to a deterministic readout gave different predictions")
    metrics = {
        "errors": int(errors.sum()),
        "error_rate": float(errors.mean()),
        "errors_by_source": {
            str(source): int(errors[sources == source].sum()) for source in np.unique(sources)
        },
    }
    return metrics, pred


def fitted(result):
    return {
        "lipschitz_upper_bound": float(result.lipschitz_bound),
        "train_regularized_objective": float(result.objective),
        "convex_objective_gap_upper_bound": float(result.gap),
        "iterations": int(result.iterations),
    }


def paired_changes(predictions, labels):
    pairs = {
        "affine_refit_vs_frozen": ("affine_refit", "affine_frozen"),
        "nonlinear_refit_vs_frozen": ("nonlinear_refit", "nonlinear_frozen"),
        "nonlinear_vs_affine_refit": ("nonlinear_refit", "affine_refit"),
        "nonlinear_refit_vs_frozen_affine": ("nonlinear_refit", "affine_frozen"),
    }
    changes = {}
    for name, (new, old) in pairs.items():
        old_correct = predictions[old] == labels
        new_correct = predictions[new] == labels
        changes[name] = {
            "corrected": int((~old_correct & new_correct).sum()),
            "new_errors": int((old_correct & ~new_correct).sum()),
        }
    return changes


def analyze_level(z, keys, name, data, masks, centers, frozen, transform, original_case):
    train, validation, test = masks
    scaled = z / np.sqrt(z.shape[1])
    labels = data["labels"]
    eval_labels = labels[test]
    source = data["sources"][test]
    representative, groups = group_ids(keys[test])
    collision = collision_counts(keys[test], eval_labels, data["ids"][test])
    distance = cross_label_distances(scaled[test], eval_labels)
    if (distance["minimum"] == 0) != (collision["mixed"] > 0):
        raise AssertionError("zero cross-label distance disagrees with the collision ledger")

    full_design = design_matrix(scaled, centers)
    affine_design = full_design[:, :z.shape[1]]
    by_method = {}
    predictive = {}
    for method, design in (("affine", affine_design), ("nonlinear", full_design)):
        refit = frozen[method] if name == "clipped" else fit(
            design[train], labels[train], z.shape[1], cap=CAP, ridge=RIDGE
        )
        for role, head in (("frozen", frozen[method]), ("refit", refit)):
            method_name = f"{method}_{role}"
            # Score one representative per exact key, then replay those
            # scores for the entire group. This also fixes the logit tie rule.
            scores = head.score(design[test][representative])[groups]
            metrics, pred = summarize_head(scores, groups, eval_labels, source)
            metrics.update(fitted(head))
            metrics["validation_errors"] = int(((head.score(design[validation]) > 0) != labels[validation]).sum())
            by_method[method_name] = metrics
            predictive[method_name] = pred

    if original_case:
        test_points = z[test][representative] * transform["scale"] + transform["mean"]
        if name == "raw":
            scores = data["original_score"][test][representative][groups]
        else:
            scores = (test_points @ data["head_weight"] + float(data["head_bias"]))[groups]
        metrics, pred = summarize_head(scores, groups, eval_labels, source)
        by_method["pretrained_head"] = metrics
        predictive["pretrained_head"] = pred

    if any(metrics["errors"] < collision["error_floor"] for metrics in by_method.values()):
        raise AssertionError("a head appeared to violate the exact collision lower bound")
    witness = collision["witness"]
    if witness is not None:
        rows_by_id = {example: i for i, example in enumerate(data["ids"][test])}
        a, b = (rows_by_id[witness[key]] for key in ("negative_id", "positive_id"))
        if groups[a] != groups[b] or eval_labels[a] != 0 or eval_labels[b] != 1:
            raise AssertionError("an opposite-label witness did not replay")
        witness["same_token_group"] = bool(data["token_digest"][test][a] == data["token_digest"][test][b])
        witness["group_id"] = int(groups[a])
    results = {
        "collision": collision, "cross_label_distance": distance,
        "heads": by_method, "paired_changes": paired_changes(predictive, eval_labels),
    }
    audit = {"groups": groups.tolist(), "predictions": {method: pred.tolist() for method, pred in predictive.items()}}
    return results, audit


def run(data):
    masks = tuple(data["split"] == key for key in ("train", "validation", "test"))
    train, _, test = masks
    labels = data["labels"]
    for mask in masks:
        if set(labels[mask]) != {0, 1}:
            raise ValueError("each split needs both labels")
    spaces, transforms = representations(data["features"], train, dimensions=(2, 4))
    sources = sorted(map(str, np.unique(data["sources"])))
    split_counts = {
        key: {
            "rows": int(mask.sum()), "positive": int(labels[mask].sum()),
            "by_source": {source: int((mask & (data["sources"] == source)).sum()) for source in sources},
        }
        for key, mask in zip(("train", "validation", "test"), masks, strict=True)
    }
    token_keys = np.array([np.frombuffer(bytes.fromhex(str(digest)), dtype=np.uint8)
                           for digest in data["token_digest"][test]])
    token_res = collision_counts(token_keys, labels[test], data["ids"][test])
    _, token_groups = group_ids(token_keys)
    ordered_test = list(zip(data["ids"][test].tolist(), labels[test].tolist(),
                            data["token_digest"][test].tolist(), strict=True))
    audit = {
        "format": "representation-quantization-audit-v1",
        "test_ids": data["ids"][test].tolist(), "labels": labels[test].tolist(),
        "sources": data["sources"][test].tolist(), "token_groups": token_groups.tolist(), "spaces": {},
    }
    result = {
        "format": "representation-quantization-v1",
        "embedding_provenance": json.loads(str(data["metadata"])),
        "environment": {"python": platform.python_version(), "platform": platform.platform(),
                        "numpy": np.__version__, "BLAS_threads": 1},
        "splits": split_counts, "test_n": int(test.sum()), "token_collisions_in_test": token_res,
        "test_order_sha256": sha256(json.dumps(ordered_test, separators=(",", ":")).encode("ascii")).hexdigest(),
        "config": {"clip": 3, "readout_bits": list(LEVELS), "audited_bits": list(range(16, 0, -1)),
                   "feature_scale_after_standardization": "divide by sqrt(dimension)",
                   "score_tie_label": 0, "readout_cap": CAP, "readout_ridge": RIDGE,
                   "rbf_centers": CENTER_COUNT, "rbf_seed": CENTER_SEED},
        "spaces": {},
    }
    for tag, z in spaces.items():
        dim = z.shape[1]
        clipped = clip_features(z)
        bg = clipped / np.sqrt(dim)
        centers = choose_centers(bg[train], count=CENTER_COUNT, seed=CENTER_SEED)
        design = design_matrix(bg[train], centers)
        frozen = {
            "affine": fit(design[:, :dim], labels[train], dim, cap=CAP, ridge=RIDGE),
            "nonlinear": fit(design, labels[train], dim, cap=CAP, ridge=RIDGE),
        }
        levels, individual = {}, {}
        for name, points in (("raw", z), ("clipped", clipped)):
            levels[name], individual[name] = analyze_level(
                points, points, name, data, masks, centers, frozen, transforms[tag], tag == "native"
            )
        clipped_pairs = levels["clipped"]["collision"]["opposite_pairs"]
        counts = {}
        previous = levels["clipped"]["collision"]["error_floor"]
        first_new = None
        for bits in range(16, 0, -1):
            name = f"b{bits:02d}"
            codes, midpoints = quantize(z, bits)
            if bits in LEVELS:
                levels[name], individual[name] = analyze_level(
                    midpoints, codes, name, data, masks, centers, frozen, transforms[tag], tag == "native"
                )
                counts[name] = levels[name]["collision"]
            else:
                counts[name] = collision_counts(codes[test], labels[test], data["ids"][test])
                _, group = group_ids(codes[test])
                individual[name] = {"groups": group.tolist()}
            if counts[name]["error_floor"] < previous:
                raise AssertionError("the collision floor decreased under nested coarsening")
            previous = counts[name]["error_floor"]
            counts[name]["new_opposite_pairs_over_clipped"] = counts[name]["opposite_pairs"] - clipped_pairs
            if counts[name]["new_opposite_pairs_over_clipped"] and first_new is None:
                first_new = bits
        result["spaces"][tag] = {
            "dimension": dim,
            "variance_retained": float(transforms[tag]["variance_retained"]),
            "test_clipping": clipping_counts(z[test]),
            "highest_bit_depth_with_new_cross_label_collision": first_new,
            "first_new_collision_witness": None if first_new is None else new_collision_witness(
                z[test], first_new, labels[test], data["ids"][test], data["token_digest"][test]
            ),
            "collision_sweep": counts, "head_sweep": levels,
        }
        audit["spaces"][tag] = individual
    return result, audit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--features", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--audit", type=Path, required=True)
    args = parser.parse_args()
    output, audit = run(read_features(args.features))
    with args.features.open("rb") as stream:
        output["feature_file_sha256"] = file_digest(stream, "sha256").hexdigest()
    args.output.write_text(json.dumps(output, indent=2, allow_nan=False) + "\n")
    args.audit.write_text(json.dumps(audit, separators=(",", ":"), allow_nan=False) + "\n")
    summary = {name: data["highest_bit_depth_with_new_cross_label_collision"]
               for name, data in output["spaces"].items()}
    print(json.dumps({"test_n": output["test_n"], "first_new_collision_by_space": summary}))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Extract frozen Tiny BERT features and a token-grouped UCI sentiment split."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import BadZipFile, ZipFile

import numpy as np


SENTIMENT_DIR = (
    Path(__file__).resolve().parents[1]
    / "verification-representations" / "neural" / "sentiment-stability"
)
sys.path.insert(0, str(SENTIMENT_DIR))
from runtime import (  # noqa: E402
    BATCH_SIZE, DEFAULT_MODEL_DIR, SEQUENCE_LENGTH, BertRuntime, digest, fetch_assets,
)


DATASET_DOI = "10.24432/C57604"
DATASET_URL = "https://archive.ics.uci.edu/static/public/331/sentiment%2Blabelled%2Bsentences.zip"
DATASET_SHA256 = "afc26626d710899948693e1a61405dce197f57ffa719fa1130d346b4cc095343"
DATASET_FILES = {
    "amazon": ("amazon_cells_labelled.txt", "47003fc0a0d4840b00e96e715b6189bad09e7443a3da41c4cbe12ffc79f86ae3"),
    "imdb": ("imdb_labelled.txt", "aef2e49e3da25714d61175e3a6e68eeef74a20a2f914318dc3be9947ea86512d"),
    "yelp": ("yelp_labelled.txt", "c76468b7b5c6e56a0804d728345c5f84aa2142ddb214420f61cc9cfd4c00d2ea"),
}
SPLIT_SALT = "representation-quantization-20261202-v1"


def verify_dataset(path):
    if not path.is_file() or digest(path) != DATASET_SHA256:
        raise ValueError(f"expected the pinned UCI ZIP at {path} (SHA-256 {DATASET_SHA256})")


def fetch_dataset(path):
    if path.exists():
        verify_dataset(path)
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=path.parent) as stage:
        archive = Path(stage) / "sentiment.zip"
        subprocess.run(
            ["curl", "--proto", "=https", "--proto-redir", "=https", "--fail", "--silent",
             "--show-error", "--location", "--max-time", "90", "--output", str(archive), DATASET_URL],
            check=True,
        )
        verify_dataset(archive)
        archive.replace(path)


def read_examples(path):
    """Read the three fixed ZIP members, retaining source row order and labels."""
    verify_dataset(path)
    with ZipFile(path) as archive:
        for source, (name, checksum) in DATASET_FILES.items():
            raw = archive.read(f"sentiment labelled sentences/{name}")
            if sha256(raw).hexdigest() != checksum:
                raise ValueError(f"unexpected contents of {name}")
            rows = []
            # The IMDb member contains Unicode next-line characters within
            # two examples. Actual record delimiters are ASCII LF or CRLF.
            for line in raw.decode("utf-8").split("\n"):
                if not line.strip():
                    continue
                text, label = line.rstrip("\r").rsplit("\t", 1)
                if label.strip() not in ("0", "1") or not text.strip():
                    raise ValueError(f"invalid row in {name}")
                rows.append((text.strip(), int(label)))
            if Counter(label for _, label in rows) != {0: 500, 1: 500}:
                raise ValueError(f"unexpected count or label balance in {name}")
            for index, (text, label) in enumerate(rows, 1):
                yield f"{source}:{index:04d}", source, text, label


def split_for(token_digest):
    assignment = sha256(f"{SPLIT_SALT}:{token_digest}".encode("ascii")).digest()
    bucket = int.from_bytes(assignment[:8], "big") % 10
    return "train" if bucket < 5 else "validation" if bucket < 7 else "test"


def encoded_rows(runtime, texts):
    rows = runtime.tokenizer(
        texts, add_special_tokens=True, padding=False, truncation=False, verbose=False,
        return_attention_mask=False, return_token_type_ids=False,
    )["input_ids"]
    truncated_count = sum(len(row) > SEQUENCE_LENGTH for row in rows)
    if truncated_count:
        rows = runtime.tokenizer(
            texts, add_special_tokens=True, padding=False, truncation=True, max_length=SEQUENCE_LENGTH,
            return_attention_mask=False, return_token_type_ids=False,
        )["input_ids"]
    return rows, truncated_count


def group_tokens(rows):
    groups = {}
    fingerprints = []
    for row in rows:
        fingerprint = sha256(json.dumps(row, separators=(",", ":")).encode("ascii")).hexdigest()
        if groups.setdefault(fingerprint, row) != row:
            raise ArithmeticError("distinct token sequences have the same SHA-256")
        fingerprints.append(fingerprint)
    return groups, fingerprints


def extract_pooled(runtime, groups):
    torch = runtime.torch
    model = runtime.model
    group_ids = sorted(groups)
    features = []
    original_scores = []
    batches = (len(group_ids) + BATCH_SIZE - 1) // BATCH_SIZE
    comparison_batches = {0, batches // 2, batches - 1}
    compared_rows = 0
    for batch_index, start in enumerate(range(0, len(group_ids), BATCH_SIZE)):
        batch = [groups[key] for key in group_ids[start:start + BATCH_SIZE]]
        token_ids = torch.full((BATCH_SIZE, SEQUENCE_LENGTH), runtime.pad_id, dtype=torch.long)
        mask = torch.zeros_like(token_ids)
        for slot, tokens in enumerate(batch + [runtime.filler] * (BATCH_SIZE - len(batch))):
            token_ids[slot, :len(tokens)] = torch.tensor(tokens, dtype=torch.long)
            mask[slot, :len(tokens)] = 1
        inputs = dict(input_ids=token_ids, attention_mask=mask, token_type_ids=torch.zeros_like(mask))
        with torch.inference_mode():
            pooled = model.bert(**inputs, return_dict=True).pooler_output
            logits = model.classifier(model.dropout(pooled))
            if batch_index in comparison_batches:
                full_logits = model(**inputs, return_dict=True).logits
                if not torch.equal(logits, full_logits):
                    raise ArithmeticError("pooled features do not reproduce the original logits")
                compared_rows += len(batch)
        features.append(pooled[:len(batch)].numpy())
        logits64 = logits[:len(batch)].numpy().astype(np.float64)
        original_scores.append(logits64[:, 1] - logits64[:, 0])
    return group_ids, np.concatenate(features), np.concatenate(original_scores), compared_rows


def encode(dataset, model_dir):
    examples = list(read_examples(dataset))
    identifiers, sources, texts, labels = zip(*examples, strict=True)
    runtime = BertRuntime(model_dir)
    rows, truncated_count = encoded_rows(runtime, list(texts))
    groups, token_digests = group_tokens(rows)
    splits = [split_for(key) for key in token_digests]
    group_ids, encoded, margins, compared_rows = extract_pooled(runtime, groups)
    indices = {key: index for index, key in enumerate(group_ids)}
    inverse = [indices[key] for key in token_digests]
    features, original_score = encoded[inverse], margins[inverse]
    if features.shape != (len(examples), 128) or not np.isfinite(features).all():
        raise ArithmeticError("expected finite original 128-dimensional pooled features")
    weights = runtime.model.classifier.weight.detach().numpy().astype(np.float64)
    bias = runtime.model.classifier.bias.detach().numpy().astype(np.float64)
    head_weight, head_bias = weights[1] - weights[0], bias[1] - bias[0]
    reconstructed = features.astype(np.float64) @ head_weight + head_bias
    max_margin_difference = float(np.max(np.abs(reconstructed - original_score)))
    if not np.allclose(reconstructed, original_score, rtol=1e-6, atol=2e-6):
        raise ArithmeticError("linear margin reconstruction differs from the frozen classifier")

    by_group = defaultdict(set)
    for token_key, label in zip(token_digests, labels, strict=True):
        by_group[token_key].add(label)
    split_counts = {
        split: {
            source: [sum(s == source and y == label and part == split
                         for s, y, part in zip(sources, labels, splits, strict=True)) for label in (0, 1)]
            for source in DATASET_FILES
        } for split in ("train", "validation", "test")
    }
    metadata = {
        "dataset": {"doi": DATASET_DOI, "url": DATASET_URL, "sha256": DATASET_SHA256,
                    "member_sha256": {source: checksum for source, (_, checksum) in DATASET_FILES.items()}},
        "model": {**runtime.describe(packed=True), "parameters": sum(p.numel() for p in runtime.model.parameters()),
                  "truncate": True, "feature": "BertModel.pooler_output",
                  "batch_slot": "packed in increasing SHA-256 token sequence order"},
        "split": {"salt": SPLIT_SALT, "bucket_rule": "u64be(sha256(salt+':'+token_digest)[:8]) mod 10",
                  "buckets": {"train": [0, 4], "validation": [5, 6], "test": [7, 9]},
                  "token_digest_rule": "sha256(ASCII compact JSON of truncated token IDs before padding)",
                  "counts_by_source_and_label": split_counts},
        "records": len(examples),
        "unique_token_sequences": len(groups),
        "mixed_label_token_sequences": sum(len(found) > 1 for found in by_group.values()),
        "truncated_records": truncated_count,
        "logits_bitwise_checked_records": compared_rows,
        "margin_reconstruction_max_abs_error": max_margin_difference,
    }
    return dict(features=features, labels=np.asarray(labels, dtype=np.int8), ids=np.asarray(identifiers),
                sources=np.asarray(sources), split=np.asarray(splits), token_digest=np.asarray(token_digests),
                original_score=original_score, head_weight=head_weight, head_bias=np.asarray(head_bias),
                metadata=np.asarray(json.dumps(metadata, sort_keys=True, allow_nan=False)))


def save_result(path, artifact):
    path.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=path.parent) as stage:
        staged = Path(stage) / "features.npz"
        np.savez_compressed(staged, **artifact)
        staged.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dataset", type=Path, required=True, help="local archive path")
    parser.add_argument("--output", type=Path, required=True, help="derived NPZ with no input texts")
    parser.add_argument("--model-dir", type=Path, default=DEFAULT_MODEL_DIR)
    parser.add_argument("--fetch", action="store_true", help="fetch the pinned public data and model assets")
    args = parser.parse_args()
    if args.output.resolve() == args.dataset.resolve() or args.output.resolve().parent == args.model_dir.resolve():
        parser.error("the output must be separate from the input archive and model directory")
    try:
        if args.fetch:
            fetch_dataset(args.dataset)
            fetch_assets(args.model_dir)
        artifact = encode(args.dataset, args.model_dir)
        save_result(args.output, artifact)
    except (ArithmeticError, BadZipFile, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"extraction failed: {error}\n")
    print(artifact["metadata"].item())


if __name__ == "__main__":
    main()

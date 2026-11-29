"""Replay the largest bracket holdout residuals with fixed activation supports."""

import argparse
from dataclasses import dataclass
import json
import math
from pathlib import Path

import torch

from joint_edit_holdout import (
    CIRCUITS, HIGH, LOW, choose_edits, encode_inputs, prediction_rows, score_at_cut,
)
from quote_interactions import load_model, scale_weights


@dataclass
class Gate:
    site: str
    indices: torch.Tensor
    at_cut: bool


def pick_run(path):
    artifact = json.loads(path.read_text())
    runs = artifact.get("runs", [artifact])
    return next(run for run in runs if run["protocol"]["fraction"] == 0.5)


def max_residual(prompt):
    return max(abs(row["effect"] - row["pair"]) for row in prompt["predictions"])


def record_gates(config, evaluate):
    original = config.maybe_activation_sparsity
    enabled = set(config.afrac_loctypes.split(","))
    gates = []
    at_cut = True

    def capture(x, site):
        nonlocal at_cut
        if site in enabled:
            indices = x.abs().topk(int(config.afrac * x.shape[-1]), dim=-1, sorted=False).indices
            gates.append(Gate(site, indices, at_cut))
        if site == "resid_post_attn":
            at_cut = False
        return original(x, site)

    config.maybe_activation_sparsity = capture
    try:
        baseline = evaluate()
    finally:
        del config.maybe_activation_sparsity
    return gates, baseline


def replay_gates(config, gates, condition, evaluate):
    original = config.maybe_activation_sparsity
    enabled = set(config.afrac_loctypes.split(","))
    cursor = 0

    def replay(x, site):
        nonlocal cursor
        if site not in enabled:
            return original(x, site)
        gate = gates[cursor]
        cursor += 1
        if gate.site != site or gate.indices.shape[:-1] != x.shape[:-1]:
            raise ValueError("Activation gate order or shape changed between forwards")
        use_fixed = condition == "all" or (condition == "cut" and gate.at_cut) or (
            condition == "suffix" and not gate.at_cut
        )
        if use_fixed:
            return torch.zeros_like(x).scatter_(-1, gate.indices, x.gather(-1, gate.indices))
        return original(x, site)

    config.maybe_activation_sparsity = replay
    try:
        result = evaluate()
        if cursor != len(gates):
            raise ValueError("Some baseline activation gates were not reached")
        return result
    finally:
        del config.maybe_activation_sparsity


@torch.no_grad()
def experiment(args):
    args.task = "bracket"
    args.calibration, args.holdout, args.public = 48, 64, 0
    run = pick_run(args.measurements)
    prompts = sorted(run["prompts"]["holdout"], key=lambda row: (-max_residual(row), row["index"]))[:8]
    torch.set_num_threads(args.threads)
    circuit = CIRCUITS["bracket"]
    inputs, low, high = encode_inputs(args, circuit)
    if run["protocol"]["circuit"]["model"] != circuit.model or any(
        inputs["holdout"][row["index"]][0] != row["text"] for row in prompts
    ):
        raise ValueError("The probe requires the recorded bracket holdout prompts")
    sequences = [inputs["holdout"][row["index"]][2] for row in prompts]
    tokens = torch.nn.utils.rnn.pad_sequence(sequences, batch_first=True)
    last = torch.tensor([len(row) - 1 for row in sequences])
    model = load_model(args.checkpoint)
    if model.config.afrac is None:
        raise ValueError("The probe requires a checkpoint with hard activation sparsity")
    cut = model.transformer.h[circuit.layer]
    edits = choose_edits(cut, circuit)
    at_cut = []

    def capture_input(_module, args):
        at_cut.extend(args)

    handle = cut.register_forward_pre_hook(capture_input)
    try:
        model(tokens)
    finally:
        handle.remove()

    def evaluate():
        return score_at_cut(model, at_cut, circuit.layer, last, high, low)[1].to(torch.float64)

    gates, baseline = record_gates(model.config, evaluate)
    weight = cut.attn.c_attn.weight
    results = {}
    for condition in ("natural", "cut", "suffix", "all"):
        margins = {}
        for mask in LOW + HIGH:
            selected = [edit for i, edit in enumerate(edits) if mask & (1 << i)]
            with scale_weights(weight, selected, 0.5):
                margins[mask] = replay_gates(model.config, gates, condition, evaluate)
        torch.testing.assert_close(margins[0], baseline, atol=1e-6, rtol=1e-6)
        ones = {mask: torch.ones(len(last)) for mask in HIGH}
        rows = prediction_rows(margins, ones)
        predictions = [
            {"mask": mask, "effect": effect.tolist(), "single": single.tolist(), "pair": pair.tolist()}
            for mask, (effect, single, pair, _scale) in rows.items()
        ]
        errors = [abs(p - f) for row in predictions for p, f in zip(row["pair"], row["effect"], strict=True)]
        results[condition] = {
            "rms_error": math.sqrt(sum(e * e for e in errors) / len(errors)),
            "max_error": max(errors), "queries": len(errors), "predictions": predictions,
        }
        print(f"{condition}: pair RMS error {results[condition]['rms_error']:.8g}", flush=True)
    return {
        "protocol": {"task": "bracket", "fraction": 0.5, "threads": args.threads,
                     "selection": "post hoc eight largest held-out prompt residuals",
                     "captured_cut_gates": sum(g.at_cut for g in gates),
                     "captured_suffix_gates": sum(not g.at_cut for g in gates)},
        "prompt_indices": [row["index"] for row in prompts],
        "results": results,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("checkpoint", "samples", "tokenizer", "measurements", "output"):
        parser.add_argument(f"--{field}", required=True, type=Path)
    parser.add_argument("--threads", default=4, type=int)
    args = parser.parse_args()
    if args.threads <= 0:
        parser.error("The thread count must be positive")
    result = experiment(args)
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")

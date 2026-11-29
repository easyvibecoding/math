"""Evaluate finite pair predictions on joint Transformer weight ablations."""

import argparse
from dataclasses import asdict, dataclass
from itertools import combinations
import json
import math
import os
from pathlib import Path
import platform
import random
import time

import torch

from quote_interactions import BASE, UPSTREAM, Edit, load_model, scale_weights


@dataclass(frozen=True)
class Circuit:
    model: str
    sample_path: str
    layer: int
    head: int
    key: int
    value: int
    readout: tuple[str, str]


CIRCUITS = {
    "quote": Circuit("csp_yolo1", "viz/csp_yolo1/single_double_quote/prune_v2/64/viz_data.pt",
                     10, 82, 657, 663, ("')", '")')),
    "bracket": Circuit("csp_yolo2", "viz/csp_yolo2/bracket_counting_beeg/prune_v4/k_optim/viz_data.pt",
                       4, 80, 1292, 1294, ("]\n", "]]\n")),
}
PROMPT_SEEDS = {"calibration": 173011, "holdout": 173012}
ALPHA = 0.10


def make_prompts(task, count, seed):
    rng = random.Random(seed)
    prompts = []
    for _ in range(count):
        positive = bool(rng.getrandbits(1))
        name = rng.choice(("values", "data", "scores", "items", "numbers", "results"))
        numbers = ", ".join(str(rng.randrange(1, 200)) for _ in range(rng.randrange(2, 10)))
        previous = f"{name} = [{numbers}]\n"
        if task == "quote":
            handler = rng.choice(("print", "logger.info", "errors.append", "messages.append"))
            quote = '"' if positive else "'"
            adjective = rng.choice(("Available", "Computed", "Current", "Final", "Selected", "Total"))
            noun = rng.choice(("answer", "count", "score", "value", "result", "weight"))
            text = f"{previous}{handler}({quote}{adjective} {noun}: {rng.randrange(1, 10000)}"
        else:
            # The two targets are one and two closing brackets followed by a newline.
            nested = "[" if positive else ""
            text = f"{previous}{name}_updated = [{nested}{numbers}, {rng.randrange(1, 10000)}"
        prompts.append((text, positive))
    return prompts


def encode_inputs(args, circuit):
    from circuit_sparsity.tiktoken_ext.tinypython import tinypython_2k
    from tiktoken import Encoding

    os.environ["TINYPYTHON_TOK_DIR"] = str(args.tokenizer.resolve())
    encoding = Encoding(**tinypython_2k())
    low, high = (encoding.encode(text) for text in circuit.readout)
    if len(low) != 1 or len(high) != 1:
        raise ValueError("Both task completions must be individual tokens")
    artifact = torch.load(args.samples, map_location="cpu", weights_only=True)
    tokens, mask = artifact["importances"]["task_samples"]
    if circuit.key not in list(mask[f"{circuit.layer}.attn.k"]):
        raise ValueError("Published mask does not mark the chosen key")
    if circuit.value not in list(mask[f"{circuit.layer}.attn.v"]):
        raise ValueError("Published mask does not mark the chosen value")
    splits = {}
    for name, count in (("calibration", args.calibration), ("holdout", args.holdout)):
        splits[name] = [
            (text, label, torch.tensor(encoding.encode(text)))
            for text, label in make_prompts(args.task, count, PROMPT_SEEDS[name])
        ]
    splits["public"] = [
        (None, None, row[:int(row.nonzero()[-1]) + 1])
        for row in tokens[:args.public]
    ]
    texts = [t for rows in splits.values() for t, _, _ in rows if t is not None]
    if len(set(texts)) != len(texts):
        raise ValueError("The chosen generated prompt splits contain duplicate text")
    return splits, low[0], high[0]


def choose_edits(block, circuit):
    weight = block.attn.c_attn.weight
    dim = block.attn.d_head
    width = block.attn.n_head * dim
    key_row = width + circuit.key
    key_col = int(weight[key_row].abs().argmax())
    key = Edit(key_row, key_col, float(weight[key_row, key_col]))
    if key.weight == 0:
        raise ValueError("The selected key has no nonzero incoming weight")
    first = 2 * width + circuit.head * dim
    last = first + dim
    value_edits = []
    for row_index, col in weight[first:last].nonzero().tolist():
        row = first + row_index
        value_edits.append(Edit(row, col, float(weight[row, col])))
    value_edits.sort(key=lambda e: (e.row != 2 * width + circuit.value, -abs(e.weight), e.row, e.column))
    if len(value_edits) < 4:
        raise ValueError("The selected head has fewer than four nonzero value weights")
    return (key, *value_edits[:4])


def choose_early_edits(model, samples):
    """Take two edges between marked post-MLP and residual channels."""
    mask = torch.load(samples, map_location="cpu", weights_only=True)["importances"]["task_samples"][1]
    weight = model.transformer.h[0].mlp.c_proj.weight
    edges = [
        Edit(row, column, float(weight[row, column]))
        for row in mask["0.mlp.resid_delta"]
        for column in mask["0.mlp.post_act"]
        if weight[row, column] != 0
    ]
    edges.sort(key=lambda edit: (-abs(edit.weight), edit.row, edit.column))
    if len(edges) < 2:
        raise ValueError("The published early MLP mask has fewer than two internal weights")
    return tuple(edges[:2])


def score_at_cut(model, inputs, layer, last, high, low):
    residual, *positional = inputs
    block = model.transformer.h[layer]
    mid = block.forward_attn_block(residual, *positional)
    x = block.forward_mlp_block(mid, *positional)
    for later in model.transformer.h[layer + 1:]:
        x = later(x, *positional)
    x = x[torch.arange(x.shape[0]), last]
    direction = model.lm_head.weight[high] - model.lm_head.weight[low]
    return mid, model.transformer.ln_f(x) @ direction


def mask_of(ids):
    return sum(1 << i for i in ids)


EDIT_IDS = range(5)
LOW = [mask_of(t) for order in range(3) for t in combinations(EDIT_IDS, order)]
HIGH = [mask_of(t) for order in range(3, 6) for t in combinations(EDIT_IDS, order)]


def score_table(model, circuit, edits, tokens, last, high, low, fraction):
    cut = model.transformer.h[circuit.layer]
    args_at_cut = []

    def capture(_module, args):
        args_at_cut.extend(args)

    handle = cut.register_forward_pre_hook(capture)
    try:
        original = model(tokens)[0][torch.arange(len(last)), last]
    finally:
        handle.remove()
    original_margin = original[:, high] - original[:, low]
    bias = model.final_logits_bias[high] - model.final_logits_bias[low]
    if model.bigram_table is not None:
        final = tokens[torch.arange(len(last)), last]
        bias = bias + model.bigram_table[final, high] - model.bigram_table[final, low]

    weight = cut.attn.c_attn.weight
    activations = {}
    margins = {}
    maximum_head_error = torch.zeros(len(last))
    valid_positions = torch.arange(tokens.shape[1])[None, :] <= last[:, None]
    for mask in LOW + HIGH:
        with scale_weights(weight, [edit for i, edit in enumerate(edits) if mask & (1 << i)], fraction):
            residual, margin = score_at_cut(model, args_at_cut, circuit.layer, last, high, low)
        if mask in LOW:
            activations[mask] = residual
        else:
            ids = [i for i in EDIT_IDS if mask & (1 << i)]
            base = activations[0]
            predicted = base + sum(activations[1 << i] - base for i in ids)
            if mask & 1:
                predicted += sum(
                    activations[1 | (1 << j)] - activations[1] - activations[1 << j] + base
                    for j in ids[1:]
                )
            error = ((residual - predicted).abs() * valid_positions[:, :, None]).flatten(1).amax(dim=1)
            maximum_head_error = torch.maximum(maximum_head_error, error)
        margins[mask] = margin.to(torch.float64)
        if mask == 0:
            torch.testing.assert_close(margin + bias, original_margin, atol=2e-4, rtol=2e-5)
    return activations, margins, original_margin, maximum_head_error


def cross_layer_table(model, circuit, early, late, tokens, last, high, low, fraction):
    early_weights = model.transformer.h[0].mlp.c_proj.weight
    late_weights = model.transformer.h[circuit.layer].attn.c_attn.weight
    margins = {}
    for mask in LOW + HIGH:
        with (
            scale_weights(early_weights, [edit for i, edit in enumerate(early) if mask & (1 << i)], fraction),
            scale_weights(late_weights, [edit for i, edit in enumerate(late, len(early)) if mask & (1 << i)], fraction),
        ):
            logits = model(tokens)[0][torch.arange(len(last)), last]
        margins[mask] = (logits[:, high] - logits[:, low]).to(torch.float64)
    return margins, margins[0], {mask: torch.ones(len(last)) for mask in HIGH}


def geometry(activations, last):
    """Geometry of the one-key, four-value polynomial at the attention cut."""
    length_mask = torch.arange(activations[0].shape[1])[None, :] <= last[:, None]

    def norm(vector):
        return (vector * length_mask[:, :, None]).flatten(1).norm(dim=1).to(torch.float64)

    base = activations[0]
    singles = {i: activations[1 << i] - base for i in EDIT_IDS}
    overlaps = {
        j: norm(activations[1 | (1 << j)] - activations[1] - activations[1 << j] + base)
        for j in range(1, 5)
    }
    single_norms = {i: norm(singles[i]) for i in EDIT_IDS}
    weights = {}
    for mask in HIGH:
        values = [i for i in range(1, 5) if mask & (1 << i)]
        has_key = bool(mask & 1)
        a = single_norms[0] + sum(overlaps[j] for j in values)
        b = {j: single_norms[j] + (overlaps[j] if has_key else 0) for j in values}
        triple = sum(b[i] * b[j] * b[k] for i, j, k in combinations(values, 3))
        curvature = sum(overlaps[i] * b[j] + b[i] * overlaps[j] for i, j in combinations(values, 2))
        if has_key:
            triple = triple + a * sum(b[i] * b[j] for i, j in combinations(values, 2))
        scale = triple + (curvature if has_key else 0)
        weights[mask] = torch.clamp(scale, min=1e-8)
    return weights


def prediction_rows(margins, weights):
    result = {}
    for mask in HIGH:
        ids = [i for i in EDIT_IDS if mask & (1 << i)]
        single = sum(margins[1 << i] - margins[0] for i in ids)
        pairs = sum(
            margins[mask_of((i, j))] - margins[1 << i] - margins[1 << j] + margins[0]
            for i, j in combinations(ids, 2)
        )
        effect = margins[mask] - margins[0]
        result[mask] = (effect, single, single + pairs, weights[mask])
    return result


def conformal(scores):
    position = math.ceil((len(scores) + 1) * (1 - ALPHA))
    if position > len(scores):
        raise ValueError("Too few calibration prompts for the requested coverage")
    return sorted(scores)[position - 1]


def summarize(splits):
    calibration = splits["calibration"]
    uniform = conformal([
        max(abs(row["effect"] - row["pair"]) for row in prompt["predictions"])
        for prompt in calibration
    ])
    scaled = conformal([
        max(abs(row["effect"] - row["pair"]) / row["scale"] for row in prompt["predictions"])
        for prompt in calibration
    ])
    summaries = {}
    for name, prompts in splits.items():
        if not prompts:
            continue
        queries = [row for prompt in prompts for row in prompt["predictions"]]
        errors = [abs(row["effect"] - row["pair"]) for row in queries]

        def rms(values):
            return math.sqrt(sum(x * x for x in values) / len(values))

        summaries[name] = {
            "prompts": len(prompts),
            "queries": len(queries),
            "baseline_correct": sum(prompt["correct"] is True for prompt in prompts) if name != "public" else None,
            "single_rms_error": rms([row["effect"] - row["single"] for row in queries]),
            "pair_rms_error": rms(errors),
            "pair_max_error": max(errors),
            "max_head_polynomial_error": max(
                (prompt["head_polynomial_error"] for prompt in prompts if prompt["head_polynomial_error"] is not None),
                default=None,
            ),
            "uniform_covered_prompts": sum(
                all(abs(row["effect"] - row["pair"]) <= uniform for row in prompt["predictions"])
                for prompt in prompts
            ),
            "geometry_covered_prompts": sum(
                all(abs(row["effect"] - row["pair"]) / row["scale"] <= scaled for row in prompt["predictions"])
                for prompt in prompts
            ),
            "geometry_mean_half_width": scaled * sum(row["scale"] for row in queries) / len(queries),
        }
    return {"alpha": ALPHA, "uniform_half_width": uniform, "geometry_multiplier": scaled, "splits": summaries}


@torch.no_grad()
def experiment(args):
    torch.set_num_threads(args.threads)
    circuit = CIRCUITS[args.task]
    inputs, low, high = encode_inputs(args, circuit)
    start = time.perf_counter()
    model = load_model(args.checkpoint)
    edits = choose_edits(model.transformer.h[circuit.layer], circuit)
    early = choose_early_edits(model, args.samples) if args.across_layers else ()
    if args.across_layers:
        edits = edits[:3]
    splits = {}
    for name, prompts in inputs.items():
        rows = []
        order = sorted(range(len(prompts)), key=lambda i: len(prompts[i][2]))
        for chunk in range(0, len(order), args.batch):
            ids = order[chunk:chunk + args.batch]
            sequences = [prompts[i][2] for i in ids]
            tokens = torch.nn.utils.rnn.pad_sequence(sequences, batch_first=True)
            last = torch.tensor([len(seq) - 1 for seq in sequences])
            if args.across_layers:
                margins, original, weights = cross_layer_table(
                    model, circuit, early, edits, tokens, last, high, low, args.fraction,
                )
                head_errors = [None] * len(ids)
            else:
                activations, margins, original, head_error = score_table(
                    model, circuit, edits, tokens, last, high, low, args.fraction,
                )
                weights = geometry(activations, last)
                head_errors = head_error.tolist()
            predictions = prediction_rows(margins, weights)
            for j, idx in enumerate(ids):
                text, label, _ = prompts[idx]
                rows.append({
                    "index": idx, "text": text, "tokens": int(last[j]) + 1,
                    "baseline_margin": float(original[j]),
                    "head_polynomial_error": head_errors[j],
                    "correct": bool((original[j] > 0).item()) == label if label is not None else None,
                    "low_order_margins": [float(margins[mask][j] - margins[0][j]) for mask in LOW],
                    "predictions": [
                        {"mask": mask, "effect": float(effect[j]), "single": float(single[j]),
                         "pair": float(pair[j]), "scale": float(scale[j])}
                        for mask, (effect, single, pair, scale) in predictions.items()
                    ],
                })
            print(f"{args.task} {args.fraction:g} {name}: {len(rows)}/{len(prompts)}", flush=True)
        splits[name] = sorted(rows, key=lambda row: row["index"])
    return {
        "protocol": {"circuit": asdict(circuit), "upstream": UPSTREAM, "base_url": BASE,
                     "checkpoint_bytes": (args.checkpoint / "final_model.pt").stat().st_size,
                     "fraction": args.fraction, "prompt_seeds": PROMPT_SEEDS, "token_ids": [low, high],
                     "torch": torch.__version__, "platform": platform.platform(),
                     "threads": args.threads, "batch": args.batch, "low_masks": LOW,
                     "across_layers": args.across_layers,
                     "elapsed_seconds": time.perf_counter() - start},
        "edits": (
            [{"layer": layer, "projection": name, **asdict(edit)}
             for layer, name, batch in ((0, "mlp.c_proj", early), (circuit.layer, "attn.c_attn", edits))
             for edit in batch]
            if args.across_layers else [asdict(edit) for edit in edits]
        ),
        "summary": summarize(splits),
        "prompts": splits,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--task", choices=CIRCUITS, required=True)
    for item in ("checkpoint", "tokenizer", "samples", "output"):
        parser.add_argument(f"--{item}", required=True, type=Path)
    parser.add_argument("--fraction", type=float, required=True)
    parser.add_argument("--across-layers", action="store_true")
    parser.add_argument("--calibration", type=int, default=48)
    parser.add_argument("--holdout", type=int, default=64)
    parser.add_argument("--public", type=int, default=32)
    parser.add_argument("--batch", type=int, default=12)
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    if not 0 < args.fraction <= 1 or min(args.batch, args.threads, args.holdout) < 1:
        parser.error("Use a fraction in (0, 1] and positive batch and holdout sizes")
    if args.calibration < 9 or not 0 <= args.public <= 32:
        parser.error("Use at least nine calibration prompts and between zero and 32 public prompts")
    if args.across_layers and args.task != "quote":
        parser.error("Cross-layer edits use the public quote circuit")
    result = experiment(args)
    args.output.write_text(json.dumps(result, separators=(",", ":"), allow_nan=False) + "\n")
    print(json.dumps(result["summary"], indent=2))


if __name__ == "__main__":
    main()

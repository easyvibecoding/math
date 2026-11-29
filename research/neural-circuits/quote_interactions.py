"""Measure finite paired edits of the released OpenAI csp_yolo1 quote circuit."""

import argparse
from contextlib import contextmanager
from dataclasses import dataclass, fields
import json
import math
import os
from pathlib import Path
import platform
import time

import torch


LAYER = 10
HEAD = 82
KEY_CHANNEL = 657
VALUE_CHANNEL = 663
UPSTREAM = "dbf1fe0d27b76c19e10d2a715f28c2e5da535e08"
BASE = "https://openaipublic.blob.core.windows.net/circuit-sparsity"
SAMPLES = f"{BASE}/viz/csp_yolo1/single_double_quote/prune_v2/64/viz_data.pt"
READOUTS = {"closing": ("')", '")'), "bare": ("'", '"')}


@dataclass(frozen=True)
class Edit:
    row: int
    column: int
    weight: float


def load_model(checkpoint):
    from circuit_sparsity.inference.gpt import GPT, GPTConfig

    raw = json.loads((checkpoint / "beeg_config.json").read_text())
    names = {field.name for field in fields(GPTConfig)}
    config = GPTConfig(**{name: value for name, value in raw.items() if name in names})
    config.grad_checkpointing = False
    config.flash = True
    with torch.device("meta"):
        model = GPT(config)
    state = torch.load(checkpoint / "final_model.pt", map_location="cpu", weights_only=True, mmap=True)
    if "final_logits_bias" not in state:
        state["final_logits_bias"] = torch.zeros(config.vocab_size)
    model.load_state_dict(state, strict=True, assign=True)
    return model.float().eval().requires_grad_(False)


def load_prompts(args):
    from circuit_sparsity.tiktoken_ext.tinypython import tinypython_2k
    from tiktoken import Encoding

    os.environ["TINYPYTHON_TOK_DIR"] = str(args.tokenizer.resolve())
    encoding = Encoding(**tinypython_2k())
    single, double = (encoding.encode(text) for text in READOUTS[args.readout])
    if len(single) != 1 or len(double) != 1:
        raise ValueError("Each quote completion must be one token")
    data = torch.load(args.samples, map_location="cpu", weights_only=True)
    tokens, activations = data["importances"]["task_samples"]
    if list(activations[f"{LAYER}.attn.k"]) != [KEY_CHANNEL]:
        raise ValueError("The released sample artifact does not select the expected key")
    if list(activations[f"{LAYER}.attn.v"]) != [VALUE_CHANNEL]:
        raise ValueError("The released sample artifact does not select the expected value")
    prefixes = [row[: int((row != 0).nonzero()[-1]) + 1] for row in tokens[: args.prompts]]
    return prefixes, single[0], double[0]


def strongest_edges(weight, row, count):
    ranked = torch.argsort(weight[row].abs(), descending=True, stable=True)
    edits = [Edit(row, col, float(weight[row, col])) for col in ranked[:count].tolist()]
    if len(edits) != count or any(edit.weight == 0 for edit in edits):
        raise ValueError(f"Channel {row} has fewer than {count} nonzero weights")
    return edits


def prefix_residual(model, tokens):
    x = model.transformer.wte(tokens) + model.transformer.wpe.weight[: tokens.shape[1]]
    for block in model.transformer.h[:LAYER]:
        x = block(x)
    return x


def suffix_score(model, mid, last, direction):
    x = model.transformer.h[LAYER].forward_mlp_block(mid)
    for block in model.transformer.h[LAYER + 1 :]:
        x = block(x)
    x = x[torch.arange(x.shape[0]), last]
    return model.transformer.ln_f(x) @ direction


def attention_factors(block, prefix, keys, values, fraction):
    """Extract baseline route, changed routes, and changed value directions."""
    attn = block.attn
    x = block.ln_1(prefix)
    width, dim = attn.n_head * attn.d_head, attn.d_head
    q, k, v = [part[..., HEAD * dim : (HEAD + 1) * dim] for part in attn.c_attn(x).split(width, dim=-1)]
    key_slot = KEY_CHANNEL - HEAD * dim
    scale = 1.0 / math.sqrt(dim)
    scores = (q @ k.transpose(-2, -1)) * scale
    causal = torch.ones_like(scores[0], dtype=torch.bool).tril()

    def soft_route(logits):
        return logits.masked_fill(~causal, -torch.inf).softmax(dim=-1)

    route = soft_route(scores)
    dk = torch.stack([-fraction * edit.weight * x[..., edit.column] for edit in keys])
    difference = (q[..., key_slot].unsqueeze(-1) * dk.unsqueeze(-2)) * scale
    routes = soft_route(scores + difference) - route
    dv = torch.stack([-fraction * edit.weight * x[..., edit.column] for edit in values])
    out_weight = attn.c_proj.weight[:, HEAD * dim : (HEAD + 1) * dim]
    out_column = out_weight[:, VALUE_CHANNEL - HEAD * dim]
    return route, routes, v, dv, out_weight, out_column


@contextmanager
def scale_weights(weight, edits, fraction):
    for edit in edits:
        weight[edit.row, edit.column] = (1 - fraction) * edit.weight
    try:
        yield
    finally:
        for edit in edits:
            weight[edit.row, edit.column] = edit.weight


def quantiles(values):
    data = torch.tensor(values, dtype=torch.float64)
    quantile_values = torch.quantile(data, data.new_tensor([0.5, 0.9, 1.0])).tolist()
    return dict(zip(("median", "p90", "max"), quantile_values, strict=True))


def summarize(rows, controls, triples, head_errors, full_errors, baseline_errors):
    actual = torch.tensor([row["interaction"] for row in rows], dtype=torch.float64)
    linear = torch.tensor([row["linear_prediction"] for row in rows], dtype=torch.float64)
    rms = float(actual.square().mean().sqrt())
    err = float((actual - linear).square().mean().sqrt())
    added = torch.tensor([row["suffix_mix"] for row in rows], dtype=torch.float64)
    carried = actual - added
    relevant = actual.abs() >= 0.01
    shortlisted = linear.abs() >= 0.01
    triple_effect = torch.tensor([row["interaction"] for row in triples], dtype=torch.float64)
    correlation = torch.corrcoef(torch.stack([actual, linear]))[0, 1]
    return {
        "tests": len(rows),
        "interaction_rms": rms,
        "local_transmitted_rms": float(carried.square().mean().sqrt()),
        "suffix_mix_rms": float(added.square().mean().sqrt()),
        "linear_prediction_rms_error": err,
        "zero_prediction_rms_error": rms,
        "linear_prediction_pearson": float(correlation) if correlation.isfinite() else None,
        "absolute_interaction": quantiles(actual.abs().tolist()),
        "absolute_suffix_mix": quantiles(added.abs().tolist()),
        "above_0_01_logit": int(relevant.sum()),
        "linear_screen_at_0_01_logit": {
            "kept": int(shortlisted.sum()),
            "hits": int((relevant & shortlisted).sum()),
            "misses": int((relevant & ~shortlisted).sum()),
        },
        "sign_agreement_above_0_01": (
            float((actual[relevant].sign() == linear[relevant].sign()).double().mean())
            if relevant.any() else None
        ),
        "value_value_control": quantiles([abs(row["interaction"]) for row in controls]),
        "key_value_value_triples": {
            "tests": len(triples),
            "interaction_rms": float(triple_effect.square().mean().sqrt()),
            "absolute_interaction": quantiles(triple_effect.abs().tolist()),
            "above_0_01_logit": int((triple_effect.abs() >= 0.01).sum()),
            "direct_forward_max_residual_error": max(row["head_residual_error"] for row in triples),
        },
        "direct_forward_max_residual_error": max(head_errors),
        "direct_forward_max_logit_margin_error": max(full_errors),
        "original_model_max_baseline_margin_error": max(baseline_errors),
    }


@torch.no_grad()
def experiment(args):
    torch.manual_seed(170041)
    torch.set_num_threads(args.threads)
    model = load_model(args.checkpoint)
    prompts, single, double = load_prompts(args)
    direction = model.lm_head.weight[double] - model.lm_head.weight[single]
    block = model.transformer.h[LAYER]
    width = block.attn.n_head * block.attn.d_head
    weight = block.attn.c_attn.weight
    keys = strongest_edges(weight, width + KEY_CHANNEL, args.key_edits)
    values = strongest_edges(weight, 2 * width + VALUE_CHANNEL, args.value_edits)
    ids = sorted(range(len(prompts)), key=lambda i: len(prompts[i]))
    rows, controls, triples, margins = [], [], [], []
    head_errors, full_errors, baseline_errors = [], [], []
    start = time.perf_counter()
    for batch_start in range(0, len(ids), args.batch):
        batch = ids[batch_start : batch_start + args.batch]
        tokens = torch.nn.utils.rnn.pad_sequence([prompts[i] for i in batch], batch_first=True)
        last = torch.tensor([len(prompts[i]) - 1 for i in batch])
        prefix = prefix_residual(model, tokens)
        base = block.forward_attn_block(prefix)
        with torch.enable_grad():
            point = base.detach().requires_grad_()
            initial_scores = suffix_score(model, point, last, direction)
            (gradient,) = torch.autograd.grad(initial_scores.sum(), point)
        initial = initial_scores.detach()
        final_token = tokens[torch.arange(len(batch)), last]
        logits_bias = (model.final_logits_bias[double] - model.final_logits_bias[single]).expand(len(batch))
        if model.bigram_table is not None:
            logits_bias = logits_bias + model.bigram_table[final_token, double] - model.bigram_table[final_token, single]
        full_logits = model(tokens)[0][torch.arange(len(batch)), last]
        direct_initial = full_logits[:, double] - full_logits[:, single]
        torch.testing.assert_close(direct_initial, initial + logits_bias, atol=3e-4, rtol=3e-5)
        baseline_errors.append(float((direct_initial - initial - logits_bias).abs().max()))
        margins.extend(
            {"prompt": i, "tokens": int(last[j]) + 1, "double_minus_single": float(direct_initial[j])}
            for j, i in enumerate(batch)
        )
        route, dr, v, dv, projection, column = attention_factors(block, prefix, keys, values, args.fraction)
        delta_k = torch.einsum("kbts,bsd->kbtd", dr, v) @ projection.T
        delta_v = torch.einsum("bts,vbs->vbt", route, dv).unsqueeze(-1) * column
        local = torch.einsum("kbts,vbs->kvbt", dr, dv)

        def score(residual):
            return suffix_score(model, residual, last, direction)

        def reference(edits):
            with scale_weights(weight, edits, args.fraction):
                return block.forward_attn_block(prefix)

        def single_scores(edits, changes):
            result = []
            for edit, delta in zip(edits, changes, strict=True):
                direct = reference((edit,))
                torch.testing.assert_close(direct, base + delta, atol=3e-4, rtol=3e-5)
                result.append(score(direct))
            return torch.stack(result)

        single_k = single_scores(keys, delta_k)
        single_v = single_scores(values, delta_v)
        additive_v = base + delta_v[0] + delta_v[1]
        direct_value = reference(values[:2])
        torch.testing.assert_close(direct_value, additive_v, atol=3e-4, rtol=3e-5)
        joint_value_score = score(direct_value)
        value_control = joint_value_score - single_v[0] - single_v[1] + initial
        controls.extend({"prompt": i, "interaction": float(value_control[j])} for j, i in enumerate(batch))
        sensitivity = gradient @ column
        for k, key in enumerate(keys):
            pair_scores = []
            for v_id, value in enumerate(values):
                additive = base + delta_k[k] + delta_v[v_id]
                joint = additive + local[k, v_id].unsqueeze(-1) * column
                additive_score = score(additive)
                # Run an independent weight-edit reference for every pair.
                direct = reference((key, value))
                joint_score = score(direct)
                pair_scores.append(joint_score)
                head_errors.append(float((direct - joint).abs().max()))
                torch.testing.assert_close(direct, joint, atol=3e-4, rtol=3e-5)
                if (k, v_id) in ((0, 0), (len(keys) - 1, len(values) - 1)):
                    predicted_score = score(joint)
                    full_errors.append(float((predicted_score - joint_score).abs().max()))
                    torch.testing.assert_close(predicted_score, joint_score, atol=3e-4, rtol=3e-5)
                singles = single_k[k] + single_v[v_id] - initial
                linear = (local[k, v_id] * sensitivity).sum(-1)
                head_final = local[k, v_id, torch.arange(len(batch)), last]
                for ix, prompt in enumerate(batch):
                    rows.append({
                        "prompt": prompt, "key_edit": k, "value_edit": v_id,
                        "head_last_token": float(head_final[ix]),
                        "interaction": float((joint_score - singles)[ix]),
                        "head_transmitted": float((joint_score - additive_score)[ix]),
                        "suffix_mix": float((additive_score - singles)[ix]),
                        "linear_prediction": float(linear[ix]),
                        "key_single_change": float((single_k[k] - initial)[ix]),
                        "value_single_change": float((single_v[v_id] - initial)[ix]),
                    })
            # The joint head change has two K-V terms and zero third-order term.
            expected_triple = additive_v + delta_k[k] + (local[k, 0] + local[k, 1]).unsqueeze(-1) * column
            direct_triple = reference((key, *values[:2]))
            torch.testing.assert_close(direct_triple, expected_triple, atol=3e-4, rtol=3e-5)
            residual_error = (direct_triple - expected_triple).abs().flatten(1).amax(dim=1)
            pair_only = (
                pair_scores[0] + pair_scores[1] + joint_value_score
                - single_k[k] - single_v[0] - single_v[1] + initial
            )
            triple_effect = score(direct_triple) - pair_only
            triples.extend(
                {"prompt": i, "key_edit": k, "value_edits": [0, 1],
                 "interaction": float(triple_effect[j]), "head_residual_error": float(residual_error[j])}
                for j, i in enumerate(batch)
            )
        print(f"processed {batch_start + len(batch)} of {len(ids)} prompts", flush=True)

    return {
        "provenance": {
            "checkpoint": f"{BASE}/models/csp_yolo1/final_model.pt",
            "checkpoint_bytes": (args.checkpoint / "final_model.pt").stat().st_size,
            "upstream_source_commit": UPSTREAM, "samples": SAMPLES,
            "config": model.config.tokenizer_name, "layer": LAYER, "head": HEAD,
            "key_channel": KEY_CHANNEL, "value_channel": VALUE_CHANNEL,
            "readout": args.readout, "readout_text": dict(zip(("single", "double"), READOUTS[args.readout])),
            "single_quote_token": single, "double_quote_token": double,
            "torch": torch.__version__, "environment": platform.platform(),
            "processor": platform.processor(), "threads": args.threads, "batch": args.batch,
            "seed": 170041, "ablation_fraction": args.fraction,
            "elapsed_seconds": time.perf_counter() - start,
        },
        "keys": [edit.__dict__ for edit in keys],
        "values": [edit.__dict__ for edit in values],
        "summary": summarize(rows, controls, triples, head_errors, full_errors, baseline_errors),
        "prompts": sorted(margins, key=lambda item: item["prompt"]),
        "value_controls": sorted(controls, key=lambda item: item["prompt"]),
        "pairs": sorted(rows, key=lambda item: (item["key_edit"], item["value_edit"], item["prompt"])),
        "triples": sorted(triples, key=lambda item: (item["key_edit"], item["prompt"])),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", required=True, type=Path)
    parser.add_argument("--tokenizer", required=True, type=Path)
    parser.add_argument("--samples", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--prompts", type=int, default=32)
    parser.add_argument("--key-edits", type=int, default=5)
    parser.add_argument("--value-edits", type=int, default=3)
    parser.add_argument("--batch", type=int, default=4)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--fraction", type=float, default=1.0)
    parser.add_argument("--readout", choices=READOUTS, default="closing")
    args = parser.parse_args()
    if min(args.key_edits, args.prompts, args.batch, args.threads) < 1 or args.value_edits < 2:
        parser.error("Use positive counts and at least two value edits")
    if not 0 < args.fraction <= 1:
        parser.error("Use an ablation fraction in (0, 1]")
    result = experiment(args)
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    print(json.dumps(result["summary"], indent=2))


if __name__ == "__main__":
    main()

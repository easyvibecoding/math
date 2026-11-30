# Pairwise Recovery of Joint Edits in Feedforward Circuits

English · [繁體中文](README.zh-TW.md)

Chia Chuan Hsu (許嘉銓) and GPT-6.2 Sol · November 30, 2026

A weight edit can leave an output unchanged on its own and matter once other weights are edited. How many experiments does it take to predict a joint edit you have never tried?

In one fixed affine circuit with **100 edits**, 30 were silent when tried alone. Randomized edit magnitudes recovered the full response in **5,483 exact measurements**, with at most 32 edits active per measurement. In the signed family this example comes from, an on/off-only learner can need **over a billion measurements** in the worst case.

[Silent-edit paper (PDF)](silent-queries.pdf) · [Lean 4](SilentQueries.lean) · [Transformer experiments](#released-transformer-experiment)

## Mathematical results

- In a fixed affine feedforward graph, the exact alternating difference for a set of independent edge edits is a product along their ordered chain. Shortest-path distances give the minimum observable edit count and the output span for an edit budget.
- With a nonzero singleton response at every edit and a known topological order, singleton and pair responses determine the scalar response at every edit magnitude, including for sets of three or more edits. Among $n$ available edits with at most $h$ silent singletons, the sharp worst-case measurement order is $\min(n,h+2)$.
- At a fixed-input attention head, the joint key–value effect factors into a routing change times a value change. Two value edits have zero local pair interaction. One key edit and two value edits have zero local third-order interaction. A nonlinear continuation can create both effects.

Lean checks the recurrence-level chain identity, pair recovery, splitting a chain through a visible edit, and a counterexample with one silent edit. It also checks the attention product, its rank bound by the number of positions, the vanishing head triple and the exact output split. The paper derives the affine graph model and proves the shortest-path, span, worst-case measurement order, refined rank, and curvature statements. [Pairwise recovery paper (PDF)](paper.pdf) · [Lean 4](NeuralInterventions.lean)

The ordered transfer product follows from classical sensitivity analysis. Crochiere and Oppenheim give the single-branch sensitivity in equation (27) and its exact finite nonrecursive form in equation (33). The identification results ask which unknown responses can be reconstructed from scalar output measurements. [1975 paper, pp. 587–588](https://dsp-group.mit.edu/wp-content/uploads/2024/11/RCrochiere0475.pdf#page=7)

## Silent edits and measurement count

With $h$ silent edits, binary measurements can require $2^h$ queries for signed graphs. Given the edit order, randomized intermediate amplitudes recover the response with high probability in $O(n^2)$ exact scalar queries, with at most $\min(n,h+2)$ edits active in any one experiment. When response coefficients are nonnegative, deterministic binary recovery also uses $O(n^2)$ queries. [Exact verification data](silent-query-verification.json)

Lean checks the conditional reconstruction and the transcript argument for the deterministic binary lower bound. The manuscript proves the existence and discovery of the contexts and gives the randomized query bounds.

The related conductance study asks how many internal variables one exact model needs to cover its permitted edits. [Sparse conductance study](../path-solve/sparse-edits.pdf)

```bash
lake build SilentQueries
python3 -B research/neural-circuits/verify_silent_queries.py \
  | diff -u research/neural-circuits/silent-query-verification.json -
```

## Released Transformer experiment

Can an interaction appear after the attention head? We tested that on OpenAI's released quote-completion circuit by editing the checkpoint weights at layer 10, head 82, selected using the public 64-node mask. Over all 32 released prompts, we compared interactions predicted inside the head with those measured at the output. The readout was the logit difference for the closing tokens `")` and `')`. [OpenAI paper and task definitions](https://cdn.openai.com/pdf/41df8f28-d4ef-43e9-aed2-823f9393e470/circuit-sparsity-paper.pdf) · [OpenAI release](https://github.com/openai/circuit_sparsity/tree/dbf1fe0d27b76c19e10d2a715f28c2e5da535e08) · [Closing-token measurements](quote-closing-results.json)

| Result | Measurement |
|---|---|
| Key–value pairs | 1,440 tests across 25%, 50%, and 100% weight removal. Full-removal linear prediction error was 4.46% of the observed RMS. |
| Exploratory key–value screen | Kept 373 of 1,440 tests at a 0.01-logit threshold, capturing 355 of the 360 measured effects at or above the threshold. All 360 signs were predicted correctly. |
| Value-only pairs | 96 controls. The largest final interaction was 0.21309 logit despite a zero interaction at the head. |
| One key plus two values | 480 tests. Eighteen final third-order effects exceeded 0.01 logit, with a maximum magnitude of 0.05178. All corresponding head terms are zero. |

The same interventions measured with bare quote tokens yielded maximum value-pair and triple interactions of 0.19848 and 0.04646 logit, respectively. The measurements cover one circuit and repeated prompts. The threshold evaluation is in-sample. [Bare-quote measurements](quote-results.json)

## Shared parameters and held-out tests

Two edge occurrences per parameter can hide a joint effect until every parameter is changed, even with visible singletons. With $m$ ordered edits of width $r$ and $r-1$ parallel anchor edits on each side, invertible singleton context matrices allow exact recovery in $r^2(1+m+\binom m2)$ scalar measurements, each changing at most four parameters. The count is worst-case optimal, and four-way measurements are sometimes necessary. The paper gives an error bound for noisy context matrices and a conditional smoothness bound for nonlinear pair prediction. [Follow-up paper](shared-edits.pdf) · [Lean 4](SharedInterventions.lean)

The nonlinear experiment uses five weights, 16 baseline/single/pair evaluations per prompt, and 16 independently measured joint supports of sizes three to five. It examines two checkpoints and a separate set of quote edits across two layers. Prompt-level bands calibrated on generated prompts are tested on additional generated prompts and on the public visualization samples. The public examples test transfer to a different distribution. [Quote runs](joint-quote-results.json) · [Bracket runs](joint-bracket-results.json) · [Cross-layer run](joint-cross-layer-results.json)

On eight selected bracket prompts, fixing the baseline hard masks in the continuation reduces pair prediction RMS error from 0.28942 to 0.03092 logit. Fixing the masks of the chosen attention block gives 0.29197 logit. The eight examples were selected after inspection of the natural-model residuals. [Hard-mask replay](frozen-topk-results.json)

## Reproduce

From the repository root with the repository's Lean toolchain, run the proof target and exact arithmetic verifier. The verifier compares small signed graphs, including 16,128 chain differences and 6,392 reconstructions at independent edit magnitudes. The GitHub Actions workflow also audits proof dependencies and builds the PDF. [Toolchain setup](../../README.md#verify-and-build)

```bash
lake build NeuralInterventions
python3 -B research/neural-circuits/verify_neural_interventions.py \
  | diff -u research/neural-circuits/verification.json -
```

For the full Transformer run, use Python 3.12 on Ubuntu 24.04, including WSL 2, or macOS on Apple Silicon. The checkpoint download is 642 MB. The published measurements used CPU-only execution on arm64 macOS with PyTorch 2.7.1, four threads, and batches of four. The runs share seed 170041.

```bash
work="$(mktemp -d)"
base=https://openaipublic.blob.core.windows.net/circuit-sparsity
source=dbf1fe0d27b76c19e10d2a715f28c2e5da535e08
mkdir "$work/upstream" "$work/checkpoint" "$work/tokenizer"
curl -fLSs "https://codeload.github.com/openai/circuit_sparsity/tar.gz/$source" \
  -o "$work/source.tar.gz"
tar -xzf "$work/source.tar.gz" --strip-components=1 -C "$work/upstream"
for file in beeg_config.json final_model.pt; do
  curl -fLSs "$base/models/csp_yolo1/$file" -o "$work/checkpoint/$file"
done
for file in encoder.json vocab.bpe; do
  curl -fLSs "$base/tinypython/$file" -o "$work/tokenizer/$file"
done
curl -fLSs "$base/viz/csp_yolo1/single_double_quote/prune_v2/64/viz_data.pt" \
  -o "$work/quote-samples.pt"

python3.12 -m venv "$work/venv"
py="$work/venv/bin/python"
if [[ "$(uname -s)" == Linux ]]; then
  "$py" -m pip install --index-url https://download.pytorch.org/whl/cpu torch==2.7.1
else
  "$py" -m pip install torch==2.7.1
fi
"$py" -m pip install tiktoken==0.9.0 blobfile==3.0.0

for readout in closing bare; do
  for fraction in 0.25 0.5 1; do
    PYTHONPATH="$work/upstream" "$py" -B research/neural-circuits/quote_interactions.py \
      --checkpoint "$work/checkpoint" --tokenizer "$work/tokenizer" \
      --samples "$work/quote-samples.pt" --readout "$readout" --fraction "$fraction" \
      --output "$work/quote-$readout-$fraction.json"
  done
done
```

Each output includes the prompts' indices, the changed weight coordinates, and every measured interaction. Compare its `summary` with the matching readout and fraction in the recorded runs. Floating-point rounding can vary across Torch builds and CPU architectures. [Closing-token measurements](quote-closing-results.json) · [Bare-quote measurements](quote-results.json)

## Reproduce the shared-weight study

Lean checks recovery from context matrices, the four-way obstruction, the matrix error identity, the finite pair remainder and the hard-mask counterexample. The manuscript supplies the physical realization, adaptive query lower bound, norm bounds and conformal analysis.

```bash
lake build SharedInterventions
python3 -B research/neural-circuits/verify_shared_interventions.py \
  | diff -u research/neural-circuits/shared-verification.json -
```

Use the Python environment, tokenizer, upstream code and first checkpoint downloaded above. Download the second checkpoint and its public bracket-counting samples. The second checkpoint is 1.68 GB. The experiment uses PyTorch 2.7.1 on an arm64 CPU with four threads and batches of 12. It uses generated seeds 173011 and 173012 for calibration and holdout.

```bash
mkdir "$work/bracket-checkpoint"
for file in beeg_config.json final_model.pt; do
  curl -fLSs "$base/models/csp_yolo2/$file" -o "$work/bracket-checkpoint/$file"
done
curl -fLSs "$base/viz/csp_yolo2/bracket_counting_beeg/prune_v4/k_optim/viz_data.pt" \
  -o "$work/bracket-samples.pt"

for fraction in 0.5 1; do
  PYTHONPATH="$work/upstream" "$py" -B research/neural-circuits/joint_edit_holdout.py \
    --task quote --checkpoint "$work/checkpoint" --tokenizer "$work/tokenizer" \
    --samples "$work/quote-samples.pt" --fraction "$fraction" \
    --output "$work/joint-quote-$fraction.json"
  PYTHONPATH="$work/upstream" "$py" -B research/neural-circuits/joint_edit_holdout.py \
    --task bracket --checkpoint "$work/bracket-checkpoint" --tokenizer "$work/tokenizer" \
    --samples "$work/bracket-samples.pt" --fraction "$fraction" \
    --output "$work/joint-bracket-$fraction.json"
done
PYTHONPATH="$work/upstream" "$py" -B research/neural-circuits/joint_edit_holdout.py \
  --task quote --across-layers --checkpoint "$work/checkpoint" \
  --tokenizer "$work/tokenizer" --samples "$work/quote-samples.pt" --fraction 1 \
  --output "$work/joint-cross-layer.json"
PYTHONPATH="$work/upstream" "$py" -B research/neural-circuits/freeze_topk_probe.py \
  --checkpoint "$work/bracket-checkpoint" --tokenizer "$work/tokenizer" \
  --samples "$work/bracket-samples.pt" --measurements "$work/joint-bracket-0.5.json" \
  --output "$work/frozen-topk.json"
```

Each output includes the generator settings, the actual edited coordinates, the 16 low-order scores and the 16 held-out responses per prompt. Match the task, fraction and layer setting when comparing results.

## Zenodo DOI

- Pairwise Recovery of Joint Edits in Feedforward Circuits · [10.5281/zenodo.24682432](https://doi.org/10.5281/zenodo.24682432)
- Joint Weight Edits with Shared Parameters: Exact Recovery and Nonlinear Error · [10.5281/zenodo.24682444](https://doi.org/10.5281/zenodo.24682444)
- Learning Silent Edits with Bounded-Support Queries · [10.5281/zenodo.24682485](https://doi.org/10.5281/zenodo.24682485)

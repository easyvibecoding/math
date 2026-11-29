# Pairwise Recovery of Joint Edits in Feedforward Circuits

English · [繁體中文](README.zh-TW.md)

Chia Chuan Hsu (許嘉銓) and GPT-6.2 Sol · November 30, 2026

[Paper (PDF)](paper.pdf) · [Lean 4](NeuralInterventions.lean) · [Closing-token measurements](quote-closing-results.json)

In a fixed affine feedforward graph, editing two weights can have a joint effect that is invisible when either weight is changed alone. The sparse conductance study uses an undirected interaction graph for a related problem. Here a directed graph of baseline transfer gains determines which independent edge edits can interact and how many are needed to affect the output. [Sparse conductance study](../path-solve/sparse-edits.pdf)

## Mathematical results

- The exact alternating difference for a set of edits is a product along their ordered chain. Shortest-path distances give the minimum observable edit count and the output span for an edit budget.
- With a nonzero singleton response at every edit and a known topological order, singleton and pair responses determine the scalar response at every edit magnitude, including for sets of three or more edits. With $h$ silent singletons, measurements through order $h+2$ suffice, and examples attain that bound.
- At a fixed-input attention head, the joint key–value effect factors into a routing change times a value change. Two value edits have zero local pair interaction. One key edit and two value edits have zero local third-order interaction. A nonlinear continuation can create both effects.

Lean checks the recurrence-level chain identity, pair recovery, splitting a chain through a visible edit, and a counterexample with one silent edit. It also checks the attention product, its rank bound by the number of positions, the vanishing head triple and the exact output split. The paper derives the affine graph model and proves the shortest-path, span, worst-case measurement order, refined rank, and curvature statements.

## Released Transformer experiment

We selected layer 10, head 82 using the public 64-node quote circuit mask for OpenAI's weight-sparse Transformer. We edited the actual checkpoint weights over all 32 released prompts and measured the logit difference between the task's two closing tokens, `")` and `')`. [OpenAI paper and task definitions](https://cdn.openai.com/pdf/41df8f28-d4ef-43e9-aed2-823f9393e470/circuit-sparsity-paper.pdf) · [OpenAI release](https://github.com/openai/circuit_sparsity/tree/dbf1fe0d27b76c19e10d2a715f28c2e5da535e08)

| Result | Measurement |
|---|---|
| Key–value pairs | 1,440 tests across 25%, 50%, and 100% weight removal. Full-removal linear prediction error was 4.46% of the observed RMS. |
| Exploratory key–value screen | Kept 373 of 1,440 tests at a 0.01-logit threshold, capturing 355 of the 360 measured effects at or above the threshold. All 360 signs were predicted correctly. |
| Value-only pairs | 96 controls. The largest final interaction was 0.21309 logit despite a zero interaction at the head. |
| One key plus two values | 480 tests. Eighteen final third-order effects exceeded 0.01 logit, with a maximum magnitude of 0.05178. All corresponding head terms are zero. |

The same interventions measured with bare quote tokens yielded maximum value-pair and triple interactions of 0.19848 and 0.04646 logit, respectively. The measurements cover one circuit and repeated prompts. The threshold evaluation is in-sample. [Bare-quote measurements](quote-results.json)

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

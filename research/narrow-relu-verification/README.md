# Verification and Zero Counting in Narrow ReLU Networks

English · [繁體中文](README.zh-TW.md)

[Version 1 paper](paper.pdf) · [Single-file TeX](paper.tex) · [Independent PDF review](REVIEW.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25007525)

For explicitly layered, rational ReLU networks with one input and an affine scalar readout, the classification depends on hidden width and the input domain.

| Input domain | Task and width | Complexity |
|---|---|---|
| A rational closed interval | Zero existence at width at most two | P |
| The full interval $[0,1]$ | Zero existence at width at most three | NP-complete with weights and biases in $\{-1,0,1,2\}$ |
| The full interval $[0,1]$ | Counting isolated zeros at width at most three | #P-complete under parsimonious reductions with the same four coefficients |
| Radix-four words of length $n$ over $\{1,3\}$ | Zero existence at width at most two | NP-complete with unary or binary $n$ |

The width-two algorithm propagates the exact connected image as a quadratic number of segments. The width-three reduction uses two inverse branches to put accepting words in one-to-one correspondence with zeros. Negative decision instances of that reduction produce the constant-one output. The appendix also treats rational polyhedral verification and unary-bounded iteration at width two.

The manuscript combines two earlier preprints. Each keeps its own DOI and proof artifacts. The related-work discussion credits the earlier width-three decision reduction and identifies the original questions about width two and continuous counting. [Width-two preprint v2](https://doi.org/10.5281/zenodo.24747196) · [Width-three preprint v2](https://doi.org/10.5281/zenodo.24766957) · [Bournez et al., Section 6](https://arxiv.org/html/2610.06092v1#S6) · [AFTD OP-75](https://rainwangphy.github.io/aftd-platform/blog/2026-11-16-op-75/)

## Reproduce

Run from the repository root with Python 3.10 or later and Lean 4.19.0 with the pinned Mathlib dependencies. The commands apply on Ubuntu 24.04, macOS, and WSL 2 with Ubuntu.

~~~sh
python3 -B research/width-two-relu/check.py
python3 -B research/width-two-relu/check_discrete.py
python3 -B research/width-two-relu/check_polytope.py
python3 -B research/width-three-relu-counting/fixed_alphabet.py |
  diff -u research/width-three-relu-counting/verification.json -
lake build WidthTwoReLU WidthThreeFixedAlphabet CollisionFloor SyntheticAxis
python3 -B scripts/check-claim-index.py
bash scripts/build-papers.sh /tmp/math-paper-preview research/narrow-relu-verification/paper.tex
~~~

Lean checks the width-two carrier, first-clipping and digit identities. It checks the width-three coefficient alphabet, one-input-per-word equivalence, constant-one guarantee and sublevel-interval facts. The manuscript proves the complexity classifications, rational bit costs and the polyhedral reduction. The Python commands replay exact finite instances. [Width-two proofs and replay](../width-two-relu/README.md) · [Width-three proofs and replay](../width-three-relu-counting/README.md)

<!-- claim: RELU3.FIXED-ALPHABET lean-and-exact -->
<!-- claim: NARROW-RELU.WIDTH-THRESHOLD paper -->

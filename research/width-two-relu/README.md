# An Input-Domain Separation for Width-Two ReLU Verification

English · [繁體中文](README.zh-TW.md) · [Combined publication](../narrow-relu-verification/README.md)

Does a single-input ReLU network with two neurons per hidden layer ever output zero? With explicit rational layer weights, the answer is decidable in polynomial time on a closed rational interval. On the finite radix-four domain of length-$n$ words over $\{1,3\}$, the same decision is NP-complete even with binary $n$. [Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](WidthTwoReLU.lean)

The interval verifier propagates the connected image from layer to layer. After $L$ layers it needs at most $1+\binom{1+2L}{2}$ segments. Each new layer adds only two possible carrier lines beyond the affine images of the old ones. Merging collinear pieces preserves gaps, which can affect zero existence.

The discrete reduction uses four width-two layers per digit to accumulate a nonnegative Subset Sum instance. The invariant tracks the remaining digits and the selected total in one scalar. For weights $(2)$ and target $1$, neither legal input gives zero, while $7/24$ is a root on the interval. This example uses exactly the same network in both queries.

The models and open questions are from Bournez, Cohen, Cohen and Wurm. General exact layerwise propagation predates this work. The proof bounds the representation after merging for this input dimension and hidden width. [Bournez et al., Sections 2, 4 and 6](https://arxiv.org/abs/2610.06092v1) · [Xiang, Tran and Johnson](https://arxiv.org/abs/1712.08163)

Version 2 extends the continuous result to explicitly specified rational polyhedral input and output sets in arbitrary dimensions. The first layer that clips any coordinate sends each relevant branch to an interval on a coordinate axis. Exact LP gives its endpoints, and the interval verifier handles the suffix. The same proof gives polynomial-time bounded reachability with a unary horizon for iterations of a rational width-two self-map. For unrestricted input dimension with inequalities as input, polyhedral verification is P-complete under log-space reductions. [Iterated model, Section 6](https://arxiv.org/html/2611.02840v1#S6)

For implementation and independent certificates, see the [exact polyhedral verifier](polyhedral-verifier.md).

## Reproduce

Run from the repository root with Python 3.10 or later and the pinned Lean version.

```bash
python3 -B research/width-two-relu/verify.py research/width-two-relu/gap.json
python3 -B research/width-two-relu/check.py
python3 -B research/width-two-relu/check_discrete.py
python3 -B research/width-two-relu/check_polytope.py
python3 -B research/width-two-relu/discrete.py 1 2
lake build WidthTwoReLU
lake env lean -DwarningAsError=true research/ProofAudit.lean
```

The JSON verifier uses the full interval $[0,1]$. Each hidden row and the output row is `[weight_x, weight_y, bias]`. The optional `input_affine` has two rows `[slope, intercept]` and defaults to $x\mapsto(x,0)$. Use integers or exact rational strings such as `"1/4"`.

The planar follow-up compares 240 exact cases with exhaustive mask refinement. On a triangle with a coupled linear constraint, replacing the triangle by its coordinate box invents a zero. The earlier checks use seed 20261202 where applicable. They compare the reachable set at every layer of 640 networks, check 1,555 encoded Subset Sum assignments and compare 1,600 interval queries with exact enumeration. The binary-length stress tests use $n=10^{100}$. The gap example has exact range $[1/4,3/4]$. Local replay used macOS 27.2.1 on arm64 with Python 3.15.2 and Lean 4.19.0.

Lean verifies the carrier bound, continuity and preconnectedness, the quadratic $m\le k^2$ bound for normalized closed pieces on $k$ carriers, the digit update and full accumulator identities, and the decomposition at the first clipping layer. The paper supplies the sharper bound, linear programming reduction, bit complexity, and binary-$n$ certificate argument.

## Zenodo

- [v2, December 2, 2026](https://doi.org/10.5281/zenodo.24747196)
- [v1, December 2, 2026](https://doi.org/10.5281/zenodo.24745254)

## Proof-chain pilot

The local manuscript and Lean source correspond to [v2](https://doi.org/10.5281/zenodo.24747196). The original single-input study is archived as [v1](https://doi.org/10.5281/zenodo.24745254). The [claim index](../claim-index.json) and [audit instructions](../claim-index.md) link each claim to its evidence.

<!-- claim: RELU2.CARRIERS lean -->
<!-- claim: RELU2.FIRST-EXIT lean -->
<!-- claim: RELU2.DIGIT-ACCUMULATOR lean -->
<!-- claim: RELU2.DOMAIN-SEPARATION paper -->
<!-- claim: RELU2.POLYHEDRAL paper -->

- `RELU2.CARRIERS`, `RELU2.FIRST-EXIT` and `RELU2.DIGIT-ACCUMULATOR` cover the stated geometric and accumulator lemmas in Lean.
- `RELU2.DOMAIN-SEPARATION` and `RELU2.POLYHEDRAL` point to the complexity proofs in the manuscript and to exact replays on finite instances.

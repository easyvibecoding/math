# Rank-Two PSD Completion over Rational Data Is NP-Complete

[繁體中文](README.zh-TW.md)

Chia Chuan Hsu 許嘉銓 and GPT-6.2 Sol · November 30, 2026

Can vectors in the plane realize a set of exact pairwise correlations? A certificate needs only one direction bit per specified pair, even when every planar realization contains irrational numbers. The verifier groups the factors of each cycle product by square class and tests the product with rational arithmetic.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4](RankTwoPSDCompletion.lean) · [Exact verification](verify_cycle_reduction.py)

## Results

- With a specified rational diagonal and rational edge entries, existence of a **real** PSD completion of rank at most two is in NP. This answers the rank-two case of the question in §5 of Eisenberg-Nagy, Laurent and Varvitsiotis. Their general-graph NP-hardness result already applied to a unit diagonal. [2013 paper](https://ir.cwi.nl/pub/22241/)
- The problem is NP-complete on a **single cycle**, even with unit diagonal, nonnegative correlations at most 1/√2, and rational sine magnitudes. The Gaussian-prime reduction from Exact Cover by 3-Sets supplies rational Gram representations in three dimensions and at full rank. It addresses the bit-size issue in ENV's Remark 3.1. Tanigawa also reports single-cycle hardness, citing ENV. [ENV preprint](https://arxiv.org/pdf/1203.6602#page=13) · [Tanigawa §4.4](https://arxiv.org/pdf/1603.08370#page=21)
- Deciding whether the implicit **cycle polynomial** Γₙ vanishes on an input rational correlation tuple is NP-complete. Laurent, Mascarin and Telen describe that polynomial and its connection to rank-two completions in Remark 2.7 and equation (16) of their May 2026 preprint. Our reduction applies inside the cycle elliptope. [The Algebraic Boundary of Graph Elliptopes](https://arxiv.org/abs/2605.02484)

## Verification

Lean proves the purity implication of the quadratic-products lemma as `pure_quadratic_factors`. It constructs the splitting field, proves the sign action is faithful and the characters distinct, and classifies the possible power-of-two roots. It also checks the exact-cover exponent identity, the quarter-turn adjustment, and the equivalence between a zero product and a vanishing signed factor. The manuscript gives the parity and sign criterion, the spanning-forest equivalence, the Gaussian-prime construction, and the Turing bit-complexity analysis.

The dependency-free Python check compares 69 small exact-cover instances with exhaustive signed-cycle checks. It also verifies their 69 rational three-dimensional witnesses and eight products of quadratic factors. [Expected output](verification.json)

Run from the repository root with the pinned Lean toolchain and Python 3.10 or later. These commands work on Ubuntu, macOS, and WSL with Ubuntu.

```bash
lake build RankTwoPSDCompletion
python3 -B research/rank-two-psd-completion/verify_cycle_reduction.py \
  | diff -u research/rank-two-psd-completion/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

The NP verifier also appears in [the sparse-realization companion manuscript](../path-solve/sparse-realization-complexity.pdf), with the implementation in [rational_planar_gram.py](../path-solve/rational_planar_gram.py).

## Zenodo DOI

- Rank-Two PSD Completion over Rational Data Is NP-Complete · [10.5281/zenodo.24682208](https://doi.org/10.5281/zenodo.24682208)

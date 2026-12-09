# Counting zeros at hidden width three

English · [繁體中文](README.zh-TW.md) · [Zenodo v2](https://doi.org/10.5281/zenodo.24766957) · [Combined publication](../narrow-relu-verification/README.md)

Counting isolated zeros on the **entire** interval [0,1] is #P-complete for explicitly layered, single-input ReLU networks of hidden width at most three. Every weight and bias, including the affine readout, can come from `{-1, 0, 1, 2}`. The reduction produces a finite set of isolated zeros in one-to-one correspondence with the indexed Subset Sum solutions. It also gives a decision gap. A YES network attains zero. A NO network is identically one.

The fold has two inverse branches preserving [1/3,2/3]. Working backwards from 1/2 yields exactly one input per binary word. A third register carries the subset sum. Binary doubling lets the same fixed coefficients encode all item sizes and the target.

[Paper PDF](paper.pdf) · [TeX source](paper.tex) · [Lean 4](WidthThreeFixedAlphabet.lean) · [Exact replay data](verification.json)

The same network gives an exact continuous probability. If $S$ subsets of the $n$ items attain the target, then a uniform input has output at most $1/2$ with probability $S/(8\cdot4^n)$. The theorem also gives PP-hardness of comparing that probability with a rational threshold supplied as input.

The earlier AFTD construction already gives continuous width-three decision hardness with explicit binary coefficients. Bournez et al. give parsimonious counting on a finite quadradic domain and ask about lifting it to the real interval. This result counts isolated real zeros and applies to instances whose zero sets are finite. The output's zero-set measure and majority over a prescribed encoding are separate questions. [Bournez et al., 2026](https://arxiv.org/html/2610.06092v1#S6) · [AFTD OP-75](https://rainwangphy.github.io/aftd-platform/blog/2026-11-16-op-75/)

## Replay

Run from this folder to compare the compiler against exact input partitioning. The oracle checks 82 sublevel measures, finds all 105 roots, and verifies that all 29 NO networks are identically one on [0,1]. One negative case and one positive case use 501-bit weights.

```sh
python3 -B fixed_alphabet.py | diff -u verification.json -
python3 -B fixed_alphabet.py --emit 1 1 1
xelatex -halt-on-error paper.tex
xelatex -halt-on-error paper.tex
```

From a Mathlib checkout with Lean 4.19 and Mathlib's cache, run `lake env lean -DwarningAsError=true /path/to/WidthThreeFixedAlphabet.lean`. Lean checks the width-three affine layer semantics, coefficient alphabet, the unique-word characterisation, constant NO output, and sublevel-interval membership and disjointness. The paper gives the source reduction, polynomial bit costs and interval lengths. The Python result is an independent bounded replay of the generated arrays.

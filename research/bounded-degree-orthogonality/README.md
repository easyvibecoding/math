# The Compactness Threshold for Countable Orthogonal Graphs

English · [繁體中文](README.zh-TW.md)

[Paper](paper.pdf) · [Zenodo DOI v2](https://doi.org/10.5281/zenodo.24692580) · [Version 1 DOI](https://doi.org/10.5281/zenodo.24691398) · [Degree-four chain](DegreeFourChain.lean) · [Degree bounds and multiplication chart](DegreeFourCells.lean) · [Arithmetic Lean lemmas](BoundedArithmetic.lean) · [Chain certificates](degree-four-verification.json) · [Circuit certificates](arithmetic-verification.json)

**Four is the smallest maximum degree for both failure of compactness and analytic completeness.** With at most three neighbors per vertex, realizability of every finite induced subgraph implies realizability of the whole countable graph. On computable graphs under this degree bound, both the edge-only and faithful decisions reduce to checking all finite prefixes.

At degree four, a repeating 22-vertex block gives a computable connected bipartite graph without four-cycles. All finite pieces have faithful rational placements. The full graph has no placement even under the edge-only convention. Each pair of successive links forces the squared scalar to drop by at least two in the forward direction.

At maximum degree four, both realization problems are $\Sigma^1_1$-complete even on connected bipartite graphs without four-cycles and with faithful rational finite realizability promised. The tree reduction compiles $z=x+y$ into $x=zu$ and $y=z(1-u)$. Swapping the zero and one pins of a wire gives $1-u$ without increasing its degree. The rational certificates cover equal and unequal sums. The copy cell now lists its radial directions in the calibrated $0,\infty,1,s$ order, including for fractional values.

## Verification

- Lean checks the degree-four chain, including the exact rational block, finite scalar witnesses, and nonexistence of an infinite placement.
- For the analytic reduction, Lean checks the reference swap, addition via two products, fractional witnesses, the multiplication chart, the rational copy incidences, and the degree budgets of the cells and connectors.
- The manuscript proves the subcubic compactness and complexity bounds, exact geometric extensions, and the full reduction from trees. Deterministic rational arithmetic verifies five chain prefixes up to 265 vertices and two degree-four arithmetic circuits with 553 and 523 vertices.

## Reproduce

Run from the repository root on Ubuntu 24.04, macOS or WSL 2 with the pinned Lean toolchain and Python 3.10 or newer.

```sh
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/bounded-degree-orthogonality/verify_degree_four.py | diff -u research/bounded-degree-orthogonality/degree-four-verification.json -
python3 -B research/bounded-degree-orthogonality/verify_bounded_arithmetic.py | diff -u research/bounded-degree-orthogonality/arithmetic-verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

The local exact-arithmetic checks ran on macOS 27.2.1 on arm64. The manuscript uses XeLaTeX with a CJK font.

Chia Chuan Hsu 許嘉銓 and GPT-6.2 Sol · v2, December 1, 2026

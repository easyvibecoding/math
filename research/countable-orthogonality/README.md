# Countable Orthogonal Realizability in Three Dimensions

English · [繁體中文](README.zh-TW.md)

[Paper](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24689088) · [Lean 4](CountableOrthogonality.lean) · [Exact arithmetic results](verification.json)

Can every finite piece of a graph fit in three dimensions while the whole graph cannot? Yes. We construct a countable connected bipartite graph with no four-cycles. Every finite induced subgraph has a faithful orthogonal placement. The whole graph has no placement with distinct projective directions.

The stronger construction turns a tree of finite natural-number words into such a graph. A global placement exists precisely when the tree has an infinite branch. A placement determines a branch, and the proof gives a continuous choice of placement for each branch. For computable graphs, the decision problem is $\Sigma^1_1$-complete even under the promise that all finite induced subgraphs can be placed. There is also a computable graph admitting a faithful placement whose coordinates admit no uniformly computable sequence of rational approximations.

## Proof and verification

- Lean establishes the countable projective-plane graph and field-embedding equivalence, the real sign-system equivalence with an infinite tree branch, and the full compactness counterexample via a countable subfield of the hyperreals.
- The manuscript proves the uniform computable field and graph construction, analytic completeness and the continuous retraction onto the branch space. The construction uses projective-plane incidence graphs of infinite degree.
- The Python script checks 4,368 prefix comparisons and 346 finite square thresholds with exact fractions. It also checks the amplification needed when a positive coefficient is small.

## Reproduce

Run from the repository root with the pinned Lean toolchain and Python 3.10 or newer. The commands run on Ubuntu 24.04, macOS and WSL 2.

```sh
lake build CountableOrthogonality
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/countable-orthogonality/verify_tree_signs.py | diff -u research/countable-orthogonality/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

The checked result file was generated on macOS 27.2.1 on arm64. The example sweep is deterministic. The paper uses XeLaTeX and a CJK font.

Chia Chuan Hsu 許嘉銓 and GPT-6.2 Sol · v1, November 30, 2026

# Simultaneous Gaps in Separation, Adaptable and Single-Conflict Colouring

English · [繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Manuscript](paper.tex) · [Review](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119634)

Chia Chuan Hsu · 12 December 2026

**Both gaps can be arbitrarily large on the same connected graph.** Write S for separation choosability, A for adaptable choosability and C for the single-conflict chromatic number. Theorem 1 answers [Problems 2.7 and 2.11](https://arxiv.org/pdf/2509.13913v1#page=5). For every integer k ≥ 0 a finite connected simple graph satisfies S + k < A and A + k < C. The unboundedness of C − A alone was already known.

The graph has a set of roots joined to many disjoint copies of a bipartite graph. In the adaptable problem every choice at the roots can be made to cost one whole copy a prescribed set of colours. For separated lists, an edge whose ends still share a colour can have lost no common colour. This gives enough capacity to assign each such edge to one endpoint and avoid its shared colour.

## Proof map

| Paper | Evidence |
|---|---|
| Lemma 2 | [GapSeparation.lean](GapSeparation.lean) proves `avoid_of_degree` by Hall matching. |
| Lemma 3 | [GapDefs.lean](GapDefs.lean) and [SimultaneousGaps.lean](SimultaneousGaps.lean) define the lists and the graph and prove `good_iff_local`, `sep_lift_iff`, `exact_lift` and `gap_of_estimates`. |
| Theorem 1 | [GapBase.lean](GapBase.lean) and [GapArithmetic.lean](GapArithmetic.lean) give finite counts and integer bounds. [GapTheorem.lean](GapTheorem.lean) proves `SimultaneousGaps.unbounded`, including finiteness and connectedness. |
| Theorem 4 | Written proof. For each fixed pair of nonnegative integers p, h and every sufficiently large s the triple is exactly (s, s+p, s+p+h), even with ordinary chromatic number at most three, ordinary list chromatic number s+p and vertex connectivity s−1. This leaves the smallest feasible s open. |

## Reproduction

From the repository root on Ubuntu 24.04, WSL 2 or macOS, use Lean 4.19.0 and XeLaTeX. The local check ran on Apple M2, macOS arm64. No experimental input is required.

```sh
lake build GapTheorem
bash scripts/build-papers.sh /tmp/math-papers research/simultaneous-colouring-gaps/paper.tex
```

The proof audit after `lake build` is `lake env lean -DwarningAsError=true research/ProofAudit.lean`. The declared axioms for the main result are propext, Classical.choice and Quot.sound. See also the [separated list thresholds](../separated-list-thresholds/README.md) and the [planar example](../planar-conflict-gap/README.md).

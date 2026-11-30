# Three-dimensional orthogonal embeddability

English · [繁體中文](README.zh-TW.md)

Chia Chuan Hsu (許嘉銓) and GPT-6.2 Sol · November 30, 2026

CG-Open16 asks whether a graph can be represented by distinct vectors in three dimensions, with perpendicular vectors at the ends of every edge. The cited Arends–Ouaknine–Wampler problem identifies opposite vectors on the same line. The literal wording also allows distinct coordinates on a shared direction. The integrated paper proves ∃ℝ-completeness under both readings and spells out the scope of each reduction. [Paper (PDF)](paper.pdf) · [CG-Open16](https://arxiv.org/html/2407.18006v1) · [Original definition, Section 2](https://people.mpi-sws.org/~joel/publications/ks11.pdf#page=5)

The follow-up proves universality for realization schemes and gives a graph that forces irrational coordinates. [Orthogonal Realization Spaces](../orthogonal-realization-spaces/README.md)

## Results by vector convention

| Edge-only decision | Hard graph class proved in the paper |
|---|---|
| Distinct projective directions | Connected bipartite graphs without four-cycles |
| Distinct unit vectors, with antipodes allowed | Connected bipartite graphs |
| Weak orthogonality, with repeated nonzero directions allowed | General graphs |
| Distinct nonzero coordinate vectors of arbitrary length | General graphs |
| Distinct coordinate vectors of arbitrary length, with zero allowed | General graphs |

A faithful representation additionally requires every distinct nonadjacent pair to be nonorthogonal. All five faithful decisions are ∃ℝ-complete on connected bipartite graphs without four-cycles.

## How the reductions fit together

- **Distinct directions.** A rank-three matroid gives a graph of points and lines. Assigning distinct directions recovers the exact incidences. A projective coordinate change gives a faithful embedding. [Matroid hardness](https://dmtcs.episciences.org/en/articles/10810) · [Lean basis-list reduction](MatroidOrthogonality.lean)
- **Repeated directions.** Guarded projective joins and meets compile bounded real arithmetic into weak orthogonality. This proof is shared with the grounded-star conductance paper. Rescaling gives distinct nonzero coordinates. Two disjoint copies also handle the case with zero allowed. [Shared proof source](weak-orthogonality.tex) · [Conductance companion](../path-solve/sparse-edits.pdf) · [Lean arithmetic reduction](../path-solve/SparseEditHardness.lean)
- **Distinct unit coordinates.** Two copies of each vertex can use opposite unit vectors. Hall's theorem recovers a choice of distinct directions from any solution on the copied graph. [Lean convention transfers](OrthogonalConventions.lean)

## Verify

Lean checks both graph reductions, their representation equivalences, the stated graph and size bounds for the matroid reduction, and the arithmetic construction's size bounds. It also checks the convention transfers and proves that a faithful assignment on the matroid graph automatically uses distinct nonzero directions. The source hardness results are cited in the paper, which also gives the bit-complexity and graph-restriction arguments for the transfers.

```bash
lake build MatroidOrthogonality OrthogonalConventions SparseEditHardness HardnessFeasibility
lake env lean -DwarningAsError=true research/ProofAudit.lean
```

## Zenodo DOI

- Three-Dimensional Orthogonal Embeddability Is ∃ℝ-Complete · [10.5281/zenodo.24682369](https://doi.org/10.5281/zenodo.24682369)

# Three-dimensional orthogonal embeddability

English · [繁體中文](README.zh-TW.md)

Chia Chuan Hsu (許嘉銓) · December 2, 2026 revision

The paper proves ∃ℝ-completeness for the embeddability convention that CG-Open16 cites. Each vertex must use a distinct projective direction, and hardness holds even on connected bipartite graphs without four-cycles. The same graph class also gives faithful hardness. The compendium's literal distinct-coordinate reading allows shared directions, and the paper gives hardness for arbitrary lengths both with and without zero. [Paper (PDF)](paper.pdf) · [CG-Open16](https://arxiv.org/html/2407.18006v1) · [Original definition, Section 2](https://people.mpi-sws.org/~joel/publications/ks11.pdf#page=5)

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
- **Distinct unit coordinates.** Two copies of each vertex can use opposite unit vectors. Hall's theorem recovers distinct directions from a solution. The construction preserves connectedness and bipartiteness and introduces a four-cycle over each input edge. [Lean convention transfers](OrthogonalConventions.lean)

## Dawar–Shah's projector construction

On the outputs of their consistency construction, the maximum cliques are triangles. A weak representation gives rank-one projectors satisfying both conditions in Definition 5.2. The literal term encoding in Proposition 6.7 permits coincident operands, so the manuscript gives an undefined term whose graph has an exact rank-one witness. It also gives a five-cycle wheel for the unrestricted-rank implication of Lemma 6.6. The weak hardness proof here uses the guarded arithmetic construction. [LICS paper](https://doi.org/10.4230/LIPIcs.LICS.2026.37) · [Detailed proof, §6.1](https://arxiv.org/html/2602.24164v1#S6.SS1)

## Verify

Lean checks both graph reductions, their representation equivalences, the stated graph and size bounds for the matroid reduction, and the arithmetic construction's size bounds. It also checks the convention transfers and proves that a faithful assignment on the matroid graph automatically uses distinct nonzero directions. The manuscript gives the complexity-class arguments using published source hardness. [Lean 4 verifies both Dawar–Shah counterexamples](DawarShahCounterexamples.lean), including the exact parse graph and triangle completion, Definition 5.2 on the CKE outputs, and the absence of a rank-one assignment on the wheel. The theorems apply to every finite simple factor with at least two vertices.

```bash
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
```

## Zenodo versions

- v2 (December 2, 2026), revised manuscript · [10.5281/zenodo.24738458](https://doi.org/10.5281/zenodo.24738458) · [Hexagon 2612.00273v1](https://hexagonmath.org/abs/2612.00273v1)
- v1 (November 30, 2026), original manuscript · [10.5281/zenodo.24682369](https://doi.org/10.5281/zenodo.24682369)

# Three-dimensional orthogonal embeddability

English · [繁體中文](README.zh-TW.md)

Chia Chuan Hsu (許嘉銓) and GPT-6.2 Sol · November 30, 2026

Can you give every vertex its own direction in three-dimensional space so that the directions at the ends of each edge are perpendicular? We prove that even for **connected bipartite graphs without a four-cycle**, this is as hard as deciding whether a system of real polynomial constraints has a solution. The result also holds when every nonedge must have nonperpendicular directions. [Paper (PDF)](paper.pdf) · [Lean 4](MatroidOrthogonality.lean)

## Why distinct directions matter

On a four-cycle, both vertices of one side can use the same direction if repetition is allowed. With distinct directions on that side, the other two vertices must both use the unique direction perpendicular to them. This is the obstruction that Arends, Ouaknine and Wampler point out in the embeddability problem cited by CG-Open16. Their convention identifies all nonzero multiples of a vector, including opposite signs. [Original problem](https://people.mpi-sws.org/~joel/publications/ks11.pdf) · [CG-Open16 in the compendium preprint](https://arxiv.org/html/2407.18006v1)

## The reduction

Start with a simple rank-three matroid and make a bipartite graph of its points and lines. If an unlisted point lay on a line, it and any listed point on that line would have two different joining lines. Distinct directions for the line vertices prohibit that coincidence. The graph therefore recovers the exact collinear triples. A change of projective coordinates separates the point rays from the line normals and avoids accidental orthogonality within each part. [Rank-three representability](https://dmtcs.episciences.org/en/articles/10810) · [Prior construction of the point–line system](https://eurocg2024.math.uoi.gr/data/uploads/paper_39.pdf)

If “distinct vectors” means distinct coordinate triples of arbitrary length, individual rescaling already makes nonzero vectors different. That reading gives the repeated-direction variant studied in the conductance manuscript. [Sparse conductance paper, Section 5](../path-solve/sparse-edits.pdf)

## Verify

Lean builds the graph from the explicit basis list of a simple rank-three matroid. It checks both representation equivalences, the connected bipartite graph with no four-cycle, and the quadratic size bound. It also checks the polynomial feasibility formulation and the arbitrary-length coordinate conventions. The published hardness of the source matroid problem and the bit-operation analysis are in the manuscript. Run from the repository root. [Basis-list reduction](MatroidOrthogonality.lean) · [Coordinate conventions](OrthogonalConventions.lean)

```bash
lake build MatroidOrthogonality OrthogonalConventions HardnessFeasibility
lake env lean -DwarningAsError=true research/ProofAudit.lean
```

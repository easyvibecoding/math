# Arbitrarily Large Planar Obstructions to Three-Dimensional Orthogonal Realization

English · [繁體中文](README.zh-TW.md)

[Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean 4](OrthogonalCycleObstructions.lean) · [Exact witness checker](verify.py) · [Zenodo v2](https://doi.org/10.5281/zenodo.24766943)

For every `m >= 5`, two cycles and a row of triangles give a planar graph with `3m` vertices, maximum degree four, and pathwidth at most five. Every edge asks for perpendicular rays in three dimensions. The squared overlap of the two rays at each position can only decrease around the inner cycle. Closing the cycle forces equality everywhere, and equality forces two distinct vertices to share a ray.

Delete any inner-cycle edge and the remaining graph admits distinct rational directions. Every nonrealizable subgraph must therefore include the entire inner cycle. This gives arbitrarily large minimal obstructions even among planar, three-colourable, square-free graphs of maximum degree at most four and pathwidth at most five. The exclusion applies with real or complex rays. The realizations require orthogonality on edges and permit additional orthogonalities on nonedges.

The related fixed proof and more recent infinite snark families are discussed in the paper. The deletions here bound the size of any forbidden subgraph from below. [Uijlen–Westerbaan, Proposition 22](https://arxiv.org/html/1412.8544v1#S3) · [Svozil, Theorem 11 and Supplement S3.2.1](https://arxiv.org/html/2607.04289v3)

## Reproduce

From the repository root with Lean 4.19.0, Mathlib, Python 3, and XeLaTeX available:

```sh
lake build OrthogonalCycleObstructions
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/orthogonal-cycle-obstructions/verify.py | diff -u research/orthogonal-cycle-obstructions/verification.json -
python3 -B research/orthogonal-cycle-obstructions/verify.py --witness 7 6 > /tmp/open-orthogonality-cycle.json
python3 -B research/orthogonal-cycle-obstructions/verify.py --check-witness /tmp/open-orthogonality-cycle.json
bash scripts/build-papers.sh /tmp/math-papers
```

Lean checks the full real nonrealizability statement for the defined graph, the squared-overlap identity, and projective injectivity of one open-chain transfer. The paper proves the uniform rational construction, the complex extension, and the graph properties. The Python replay checks 149 explicit edge-deletion witnesses with exact integer arithmetic. The optional faithfulness count describes the emitted witnesses.

# Gluing Fixed Three-Dimensional Orthogonal Realizations

[繁體中文](README.zh-TW.md) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24686347)

How many motions are left after two orthogonal configurations agree on their common directions? A single shared ray leaves continuous rotations, enough to avoid collisions. Two nonorthogonal shared rays leave two projective choices per piece, which gives a parity problem. Two orthogonal shared rays leave four choices.

In the four-choice case, edge-only assembly with one private ray per piece is polynomial-time decidable. Two private rays already suffice for NP-completeness. The reduction sends a source edge to a piece and its endpoints to the two private ray orbits. It also gives integer templates for which every piece has eight vertices and the union is a tree. The hardness applies to assembly by isometries of the supplied coordinates.

## Artifacts

- [Paper (PDF)](paper.pdf) and [LaTeX source](paper.tex)
- [Lean 4 proof](OrthogonalGluing.lean)
- [Exact integer verifier](verify_gluing.py) and [recorded results](verification.json)

Lean verifies that four projective choices exhaust the boundary-fixing real isometries of the two coordinate axes. It proves that the constructed graph is a tree and that the explicit templates assemble with distinct directions exactly when the input edges admit a proper four-edge colouring. The general interface theorem, the complexity consequences, and the faithful extension have proofs in the paper.

The verifier checks all orientations of each integer piece and every pair of orientations across pieces. A colouring gives a faithful 98-vertex assembly for $K_{4,4}$. Four matchings can cover at most eight of the ten edges of $K_5$, so its 62-vertex instance cannot be assembled.

## Reproduction

Run from the repository root with Lean 4.19.0, Python 3.10 or later, and XeLaTeX. The local checks used macOS arm64. GitHub Actions run the same verifier on Ubuntu 24.04.

```sh
lake build OrthogonalGluing
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/orthogonal-gluing/verify_gluing.py \
  | diff -u research/orthogonal-gluing/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

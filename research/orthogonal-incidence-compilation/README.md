# Sharing Nonincidence Guards in Orthogonal Realizations

[繁體中文](README.zh-TW.md)

Which missing point–line incidences need extra vertices to enforce them? A three-edge path through two existing labels already rules out its missing endpoint pair in any direction-injective three-dimensional orthogonal embedding. For the remaining pairs, an auxiliary line can serve several pairs with the same point, and an auxiliary point can serve several pairs with the same line.

A minimum vertex cover of the residual pairs selects the shared vertices. If there are $r$ residual pairs and the cover has size $\tau$, the resulting graph adds **$r+\tau$ vertices and $2r+\tau$ edges**, optimal for this construction. The 21-vertex quadratic-field graph needs no additional vertices. Twenty isolated incidences need 400 new vertices, compared with 760 using a separate path for each residual pair.

The manuscript also proves that forgetting the shared vertices in the realization scheme is a smooth surjection with fibers that are nonempty open subsets of a product of projective lines.

## Artifacts

- [Paper (PDF)](paper.pdf) and [LaTeX source](paper.tex)
- [Lean 4 compilation and exact restriction](IncidenceCompilation.lean) and [Lean 4 geometric extension](SharedIncidenceGeometry.lean)
- [Incidence compiler](compile_incidence.py), [certificate verifier](verify_compilation.py), and [recorded results](verification.json)
- [Orthogonal realization spaces](../orthogonal-realization-spaces/) and [Hermitian orthogonality](../hermitian-orthogonality/)

Lean proves three-edge forcing, exact restriction, the vertex count, and the matching lower bound. It verifies the coordinate-preserving geometric extension and the embedding equivalence for an explicitly scheduled plan over an infinite field. The manuscript constructs the schedule for arbitrary plans and proves the scheme statement, graph properties, and existence of an optimal cover. The executable verifier checks a matching and a cover of the same size, all 512 labelled $3\times3$ incidence tables, and an integer-coordinate example that uses both sharing orientations.

## Reproduction

Run from the repository root with the pinned Lean toolchain and Python 3.10 or later. The PDF script uses XeLaTeX. Linux CI runs on Ubuntu 24.04. The local certificate was reproduced on macOS arm64.

```sh
lake build IncidenceCompilation SharedIncidenceGeometry
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/orthogonal-incidence-compilation/verify_compilation.py \
  | diff -u research/orthogonal-incidence-compilation/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

The compiler accepts `{"points":["A","B"],"lines":{"x":["A"],"y":["B"]}}`. Each line lists all points incident to it in the input. The output records the residual pairs, cover and matching, and the compiled graph with separate point and line label sets.

```sh
python3 -B research/orthogonal-incidence-compilation/compile_incidence.py incidences.json
```

## Zenodo DOI

- Sharing Nonincidence Guards in Orthogonal Realizations · [10.5281/zenodo.24682146](https://doi.org/10.5281/zenodo.24682146)

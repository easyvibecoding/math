# Strict Segment Representability at Maximum Degree Eight

English · [繁體中文](README.zh-TW.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.24766444)

A strict segment representation assigns one segment to each hyperedge. Exactly its designated vertices lie on that segment, and two segments can share at most one point. Crossings at unmarked points are allowed. Deciding whether such a representation exists is \(\exists\mathbb R\)-complete even when each hyperedge contains three vertices and every vertex lies on at most eight hyperedges. [Proof and TeX source](paper.tex) · [PDF](paper.pdf)

The reduction keeps the ordering segments of Dobler, Kobourov, Mondal, and Nöllenburg and uses a chain of auxiliary point pairs to force collinearity. The published theorem gives degree sixteen and the preceding sentence gives twelve. On an explicit six-line input, the original output attains sixteen and the new output attains eight. The calculation concerns the degrees produced by those two reductions. [Original theorem, page 10](https://dmtcs.episciences.org/en/articles/15876/download#page=10)

| Six-line output | Vertices | Hyperedges | Maximum degree |
| --- | ---: | ---: | ---: |
| Published consecutive triples | 123 | 168 | 16 |
| Auxiliary pairs | 543 | 648 | 8 |
| Auxiliary pairs with all edges of size three | 567 | 648 | 8 |

## Reproduction

Run from this directory with Python 3. The checker computes intersections over the rationals, propagates the anchor collinearities, and counts incidences in all three outputs.

```sh
python3 -B strict_segment_degree.py | diff -u expected.json -
```

Use the `math` checkout with Lean 4.19.0 and its pinned Mathlib dependencies to type-check the Lean file. Pass the absolute path of this artifact directory as `$ARTIFACT`.

```sh
lake env lean -DwarningAsError=true "$ARTIFACT/StrictSegmentDegree.lean"
```

Lean verifies the eight-edge Pappus incidence table, both degree bounds, propagation along the auxiliary pairs under the collinear-triple premise, and the six parallel-base interpolation identities. The finite-avoidance argument and the complexity reduction are written proofs. [Lean source](StrictSegmentDegree.lean)

Build the standalone TeX file with two runs of `pdflatex -interaction=nonstopmode -halt-on-error paper.tex`.

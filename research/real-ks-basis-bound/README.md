# At Least Ten Complete Bases in Real Three-Dimensional Kochen–Specker Sets

English · [繁體中文](README.zh-TW.md)

[Zenodo v2 DOI](https://doi.org/10.5281/zenodo.24766941)

Every finite set of distinct real rays in three dimensions with at most nine complete orthogonal bases has a \(010\)-colouring. The proof chooses one high-scoring ray per basis from a random spherical direction. Two rays that belong only to the same basis cannot both be selected, so their edge needs no conflict check. Counting the remaining checks and bounding their probability leaves a positive chance of obtaining a valid colouring.

A real KS set with exactly ten bases also requires \(e+30-A\geq69\), where \(e\) is the number of orthogonal pairs after removing rays in no base and \(A\) counts the basis edges with two private endpoints. The global minimum in **rays** is still in \([25,31]\). The certified lower bound on rays and the earlier bound of nine complete bases are in [Li and Ganesh](https://arxiv.org/html/2611.35799v1). The [coordinate witness](ck31.json) comes from [Kernaghan's public data](https://github.com/michaelkernaghan/contextuality/blob/3f1bd3d695757775c4e5c3d676bbdb8a0f6336fa/results/two_symbol_theorem.json).

- [Paper](paper.pdf) and [LaTeX source](paper.tex)
- [Lean 4](BasisBound.lean) proves the common-neighbour edge count, the shared-incidence bound, the \(t=12/25\) pair integral estimate, and the formal colouring implication from the event bounds. The paper derives the spherical sampling law and relates the graph inputs to ray geometry.
- [Exact replay](verify.py) checks the rational constants, the 31-ray witness and its 31 deletion colourings. It also checks the 20 non-basis edges for indispensability when the listed bases stay fixed. An attempted identification of two rays gives either a loop or a four-cycle. The replay branches over both possible diagonal identifications of each four-cycle and refutes all 465 initial identifications. This tests contractions of the fixed witness with all its perpendicularities preserved.

## The 25-ray search

If a KS set on 25 rays exists, every ray is in a basis. Otherwise those outside all bases could be removed, yielding a KS set on at most 24 rays. With ten bases there are 30 incidences, leaving excess incidence five. Delete the degree-one rays in the bipartite ray–basis incidence graph. Any remaining cycle has length at least ten. A cycle then spends all five units of excess on five shared rays of degree two, giving one type. In the acyclic case each connected component with excess \(j\) has \(j+1\) bases. The replay enumerates those small incidence trees and combines their types as multisets with total excess five. This gives 45 forest types and one cyclic type. The result classifies the basis patterns independently of the optional perpendicular pairs between rays.

## Reproduce

Run from the repository root with the pinned Lean toolchain and Python 3.10 or later.

```sh
lake build BasisBound
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/real-ks-basis-bound/verify.py | diff -u research/real-ks-basis-bound/verification.json -
python3 -B research/real-ks-basis-bound/ten_bases.py | diff -u research/real-ks-basis-bound/ten-bases-counts.json -
```

# A 25-ray real Kochen–Specker set requires at least eleven complete bases

English · [繁體中文](README.zh-TW.md) · [Zenodo v2](https://doi.org/10.5281/zenodo.24766942)

A 25-ray 010-uncolourable set of distinct real projective rays, if it exists, must have **at least eleven orthogonal bases**. The 25-to-26 lower-bound problem remains open. The proof excludes every ten-basis forest by an inequality and the only cyclic skeleton by counting common neighbours. It uses the established exclusion through 24 rays to remove disconnected or uncovered cases. [Paper](paper.pdf) · [TeX](paper.tex) · [Li–Ganesh](https://arxiv.org/abs/2611.35799)

Choose a high-scoring shared ray first whenever a basis contains one. No selected private ray can conflict with a selected ray from its own basis. If there are $S$ shared–shared basis edges and $r$ edges outside bases, the spherical first-moment coefficient becomes $3b+r+S$. Disjoint bases admit at most one cross edge. Counting the pairs already occupied by fixed edges or shared rays gives (3b+r+Sle n+inom b2). For $n=25,b=10$, this is at most 70, whereas a forest KS candidate requires at least 71. In the cyclic case the five isolated bases would need ten common-neighbour pairs; only five can be used. [Exact rows and floating-free bounds](verification.json)

**Reproduce** from this directory with Python 3.10+ and the repository's Lean 4.19.0/Mathlib environment. The archived v1 source uses Latin Modern, the AMS packages, booktabs and hyperref. The current repository source can compile with the engine’s default fonts where Latin Modern is unavailable. On a system with XeLaTeX the same standalone source can also be compiled. Run TeX until references settle.

```sh
python3 -B verify.py | diff -u verification.json -
python3 -B ten_bases.py
lake env lean -DwarningAsError=true PriorityCapacity.lean
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The verifier recomputes the two strict probability bounds with directed rational arithmetic, independently compares the 46 labelled patterns to the earlier unlabelled enumeration, checks 45 forest inequalities and the single cyclic pattern, and enumerates all 243 assignments of five neighbours to three recipients. At eleven bases the necessary coefficient is at least 64. Lean checks existence and safety of the shared-first choice, the arithmetic capacity implication, and the stated combinatorial lemmas. The geometric slot count, spherical derivation and passage from actual rays to the two cases are manuscript arguments. [Lean source](PriorityCapacity.lean) · [Axiom readback](lean-axioms.txt)

The companion evidence replays a published order-24 transversal, compares four planar obstructions to the old catalogue on a fixed stream, and retains the independently checked Boolean certificate for the cyclic case. The manuscript proof of the main theorem does not require SAT. [Companion checks](evidence/README.md)

The ten-basis starting point and enumeration are available in the earlier research folder linked in the paper. GPT-6.2 Astra assisted with the new derivation, implementation, audit and manuscript. The numerical integration reuses the preceding spherical-overlap calculation. [Earlier paper](https://doi.org/10.5281/zenodo.24766941)

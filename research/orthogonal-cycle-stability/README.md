# Sharp Parity-Dependent Stability for Planar Orthogonality Obstructions

English · [繁體中文](README.zh-TW.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.24765602)

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean 4](OrthogonalCycleStability.lean) · [Rational checker](verify.py)

Fix a minimum separation \(\delta\) between rays in the planar cycle obstruction \(D_m\). An edge must then have absolute inner product at least \(\delta^3/2500\), even when every edge may deviate from orthogonality. The bound improves to \(\delta^3/4\) if the outer triangles and spokes are exact. At each fixed even length this cubic order is attained. At each fixed odd length the best order is linear, with an explicit lower bound of \(\delta/(10000m^3)\).

Lean 4 checks both real cubic bounds, including local correction of approximate frames for the all-edge theorem. The paper proves the complex extension, the odd lower bound, and the constructions for each length. The checker replays 18 rational witnesses and rejects a modification to a protected edge. The graph requires perpendicularity on the prescribed edges only.

## Reproduce

Run from the repository root with Lean 4.19.0, Python 3, and XeLaTeX.

~~~sh
lake build OrthogonalCycleStability
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/orthogonal-cycle-stability/verify.py | diff -u research/orthogonal-cycle-stability/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
~~~

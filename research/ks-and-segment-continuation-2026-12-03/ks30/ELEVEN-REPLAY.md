# Eleven-basis proof record

[English overview](README.md) · [繁體中文](README.zh-TW.md) · [Paper](eleven-bases.pdf)

## Completeness

| Basis configuration | Reason every basis can be met |
|---|---|
| Fewer than ten complete bases | Append distinct bases to reach ten, then restrict the independent set to the original union. |
| Ten bases and at most 28 covered rays | The ascending greedy pass handles any sharing pattern. Energy counts each of the thirty ray–basis incidences. |
| Ten bases and 29 covered rays | At least two bases intersect. The same bound with at least one omitted pair gives a failure upper bound of 0.99582680. |
| Ten bases and 30 covered rays | All bases are disjoint. The same bound applies for every cross-edge pattern. |
| Rays outside any complete basis | Select rays from the union of the specified complete bases and give every other ray value zero. |

The main proof uses the spherical estimates for disjoint pairs with a cross orthogonality and the ascending greedy lemma for intersecting bases. The same total order determines every preliminary maximum and the greedy processing order, including ties. If a kept lower ray blocks a tentative maximum, it belongs to the basis that maximum was meant to meet. Independence then gives exactly one kept ray in each basis. Shared rays can meet several bases simultaneously.

## Numerical replay

Run from this directory with Python 3.10+ and a C++17 compiler supporting unsigned 128-bit integers. The primary driver uses the Python standard library, and the independent driver compiles the adjacent C++ source.

~~~sh
python3 -B analytic_global.py | diff -u evidence/analytic-global.json -
python3 -B audit_spherical_global.py | diff -u evidence/independent-global.json -
~~~

Both programs recompute all tangent rectangles. The primary program divides the high-high region into squared-coordinate boxes contained in the triangle. The independent program covers it in absolute height and conditional split coordinates. Each counts only signs for which the desired inequalities hold across the entire box, rounds lower area contributions down, and recomputes its upper bound on the two-high probability. Their certified upper bounds over all 46 possible counts of pairs outside \(E\) are 0.99979999 and 0.99776869, rounded upwards. Both outputs matched the existing records for revision 2. The independent driver also reproduced its output from a clean directory containing only `audit_spherical_global.py` and `IndependentSpherical.cpp`. The replay used Apple silicon macOS, Python 3.15.2 and Apple Clang 21. [Primary exact result](evidence/analytic-global.json) · [Independent exact result](evidence/independent-global.json)

For the shared-ray case, add `defect_coefficient` to `maximum_failure_upper` in the independent record. The coefficient is negative, so this bounds every \(d\ge 1\). The resulting fraction is strictly below 0.99582680.

## Lean 4 and the manuscript

From the repository root with its pinned Lean 4.19.0 toolchain and Mathlib dependencies:

~~~sh
case_dir=research/ks-and-segment-continuation-2026-12-03/ks30
lake env lean -DwarningAsError=true "$case_dir/ElevenReduction.lean"
lake env lean -DwarningAsError=true "$case_dir/FrameEnergy.lean"
~~~

`KS30.rayOrthogonal_noCommonPair` proves the unique common perpendicular property in real dimension three. `KS30.greedyKeep_spec` tracks which earlier retained choice blocks a discarded ray. `KS30.greedy_overlapping_transversal` proves exact one-ray coverage for the algorithm given compatible tentative maxima on disjoint bases. `KS30.eleven_basis_lower_bound_from_picks` uses those maxima as its probability input and proves the lower-bound implication for the full list of triples. A two-basis rational example checks the scores and shows the effect of reversing the greedy order.

`KS30.ten_basis_fourth_moment`, `KS30.occupied_pair_energy`, `KS30.weighted_miss_count`, `KS30.failure_bound_from_occupied_pairs`, and `KS30.primary_certificate_arithmetic` verify the energy and scalar estimates with explicit hypotheses. The spherical measure calculation and its link to the interval integration rules are written proofs in the manuscript. [Lean axiom readback](evidence/eleven-lean-axioms.txt)

Run `pdflatex -halt-on-error -interaction=nonstopmode eleven-bases.tex` twice from this directory to compile the paper. [TeX source](eleven-bases.tex)

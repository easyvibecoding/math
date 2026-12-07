# Marker additions preserve the right-side escape at rank four

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex) · [Previous two-bridge construction](../README.md) · [Triangle attachments and chart changes](../triangle-core/README.md)

With `PR` and `QS` present, the eight core supports are saturated. The only possible direct additions are matchings between the eight outer marker supports. **All 326 admissible matchings have exact rational realizations** preserving both full shared orders, the positive left-hand conditions, and the signs \(x(RW)<0,\ y(SW)<0\). The replay checks 71 maximal matchings and every partial matching is obtained by deletion.

The proposed four-contact blocker `AC, BD, EG, FH` has a literal 64-point, 32-segment witness. The right-hand coordinates are \(x(RW)=-1/100\) and \(y(SW)=-1/20\). The same escape can be retained after adding any number of new supports that peel at degree at most two while keeping the old sixteen supports.

In the oriented axes, the two block separations give \(r<p,\ s<q\). Exact countermodels show that the position relative to the origin and the four within-block comparisons are additional geometric conditions. The new Lean theorem proves the side change with no ordering assumption between the two left center marks. The old support graph contains a \(K_{3,3}\) subdivision, so these are examples outside the split-planar class. The remaining gap concerns attachments that survive peeling, changed incidences and the general recognition problem. [Dobler et al., §7](https://arxiv.org/html/2411.13985v4#S7)

## Reproduce

From this directory, with Python 3.12 and the standard library.

~~~sh
set -o pipefail
python3 -B replay.py | diff -u results.json -
~~~

[Marker certificates](marker-certificates.json) give integer line equations for each maximal matching. [Guard certificates](guard-certificates.json) reconstruct the new realizations that separate the geometric hypotheses. [Results](results.json) contain the full four-chord coordinates, endpoints and incidence lists, the finite coverage and the subdivision paths. The replay was checked with Python 3.12.8 on arm64 macOS.

From the repository root, run Lean 4.19.0 and compile the manuscript.

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/joint-bridges/JointBridges.lean
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/joint-bridges/marker-blockers/MarkerCoverage.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/seam-reuse/joint-bridges/marker-blockers/paper.tex
~~~

[Lean on the side change](../JointBridges.lean) proves the weakened sign implication from the separated blocks and affine equations. [Lean on the matching counts](MarkerCoverage.lean) checks the finite enumeration. The written proof gives the geometry, matching coverage by deletion and reverse insertion. Exact rational verification checks the literal incidences.

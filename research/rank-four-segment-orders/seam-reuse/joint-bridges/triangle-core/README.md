# Triangle attachments and projective chart changes

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex) · [Previous marker additions](../marker-blockers/README.md) · [Four-cycle attachments and upper-sign guards](../four-cycle/README.md)

Add a marked triangle \(U,V,T\) to the sixteen-support seam with \(PR,QS\). The old marker lines \(E,F,G,H\) each contribute one contact. Two attach to \(U\), one to \(V\), and one to \(T\). The new degrees \(4,3,3\) survive relative degree-two peeling.

**All 384 prescriptions have exact rational realizations.** The replay checks six port allocations and 27 fully split prescriptions per allocation. Allowing any new line to be unsplit gives 162, 162, 54 and 6 cases with respectively zero, one, two and three unsplit lines. The witnesses preserve all 60 old points, both complete seam orders, and \(x(RW)=-1/100,\ y(SW)=-1/20\). A fully split witness has 73 points and 38 segments.

The whole marked graph is used in the symmetry check. Normalizing the names of the three new supports is the only reduction used. Additional bare-graph symmetries fail the old block prescriptions.

The exact denominator \(h=40x+40y-1\) separates the unmarked \(O=Y\cap Z\) from all 60 points and six protected references in one old realization. The map \((-x/h,-y/h)\) preserves the two marked orders and flips both axis signs relative to \(O\). The left positive condition fails in each chart. In the common positive-left witness, three old true marks have \(O\) in their convex hull and certify that this denominator operation cannot separate it.

The inherited \(K_{3,3}\) subdivision places the examples outside the split-planar class. This covers the single triangular core with the stated ports and budget. The unrestricted recognition problem remains open. [Dobler et al., §7](https://arxiv.org/html/2411.13985v4#S7)

## Reproduce

From this directory, use Python 3.12 and the standard library.

~~~sh
set -o pipefail
python3 -B replay.py | diff -u results.json -
~~~

[Triangle certificates](triangle-certificates.json) give 63 exact arrays of three line coefficients in order \(U,V,T\). [Results](results.json) contain the case counts, full original segment mappings for two examples, the transformed chart, and the convex combination. Candidate discovery used rational samples in the four admissible tails and rational slopes, with seed 2026120681. The replay tests the resulting integer coefficients deterministically. Tested on arm64 macOS with Python 3.12.8.

From the repository root.

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/joint-bridges/triangle-core/TriangleChart.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/seam-reuse/joint-bridges/triangle-core/paper.tex
~~~

[Lean](TriangleChart.lean) checks the counts and chart inequalities. The exact rational replay checks the lifted hypergraphs and the complete transformed segment incidence.

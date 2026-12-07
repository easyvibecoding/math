# Joint contact orders for rank-four segment realizations

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex) · [Interval insertion](../README.md)

[Follow-up on forcing a within-block comparison from incidences](../../in-block-orders/README.md)

Two private triangles can share both remote supports, with one new mark per triangle on each support. The joint feasible region has a finite description by open vertical intervals with fractional-linear boundaries. Under a fixed background, a strict comparison on each shared support reduces to univariate tests of degree at most two. The test constructs rational placements and exact rank-four, degree-two segment lifts.

In the 16-support fixture, each of two comparisons can hold separately under the prescribed full orders, and their conjunction fails. The same fixed lines admit the grouped instance when the extra order restrictions are relaxed. The three literal lifts each have 58 points and 32 segments. The earlier two-port negative control is also replayed.

A path that shares one support at a time needs at most two threshold windows per seam, one for each allowed split orientation. The decision has polynomial bit complexity for a rational fixed background. Rational thresholds can distinguish infinitely many prefixes. A cyclic construction gives strict descent around any number of patches, and changing one seam order allows a literal witness under the same fixed background. The constructions use specified contact orders and leave unrestricted recognition open.

## Reproduce

From this directory, use Python 3.12.

~~~sh
set -o pipefail
python3 -B marked_fixture.py | diff -u fixture.json -
python3 -B replay.py | diff -u results.json -
~~~

[Fixture data](fixture.json) contains the fixed lines, marked graph, both partial-order witnesses, and the grouped lift. [Results](results.json) include the 35-support marked path, compact witnesses through 64 interval patches, generic midpoint bit growth, and marked cycle lifts with one reversed order. Replay uses the Python standard library. The saved output was checked with Python 3.12.8 on arm64 macOS.

From the repository root.

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/nine-line-cuts/joint-ports/JointPorts.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/nine-line-cuts/joint-ports/paper.tex
~~~

[Lean](JointPorts.lean) verifies the scalar comparison, threshold, ratio and cyclic descent lemmas. The full strip construction and the fixed-layout geometry have written proofs. The exact Python replay checks the marked-coordinate cases.

# Joint bridges for rank-four segment realizations

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex) · [Previous seam](../README.md) · [Marker additions preserve the escape](marker-blockers/README.md)

Add `PR` and `QS` to the sixteen-support marked seam. The four incident supports each use one spare contact, and all old marks and splits survive on restriction. In particular \(R\) keeps \(RY,RW,RS\).

Choose axes \(Y:x=0,\ Z:y=0\) in each layout. Under \(y(PY)>y(RY)>0,\ x(QZ)>x(SZ)>0\), \(0<x(PX)<x(QX)\) and \(0<y(QX)<y(PX)\), the two bridges jointly force

\[
0<-x(RS)<-x(PQ),\qquad x(RW)<0,\qquad y(SW)<0 .
\]

Both crossing distances have exact ratio formulas in the four private slopes. The theorem allows both center lines to move. Its positive-left condition is an explicit geometric hypothesis.

| Added contacts | Exact realization |
| --- | --- |
| Only `PR` | Both prescribed shared orders and the positive placement at both centers |
| Only `QS` | Both prescribed shared orders and the positive placement at both centers |
| `PR` and `QS` | Same shared orders and left condition, with \(x(RW)=-1/100,\ y(SW)=-1/20\) and crossing distances \(2/25<9/20\) |
| `PR` and `QS`, independent witness | Same shared orders, with a different placement at the left center |

The single-contact witnesses have 59 points and 32 segments each. Each combined witness has 60 points and 32 segments. The proof concerns the combined incidence constraints within the specified region. Whether to force that region by incidences or use the forced changes of side in a reduction remains open. [Dobler et al., §7](https://arxiv.org/html/2411.13985v4#S7)

## Reproduce

From this directory, with Python 3.12 and the standard library.

~~~sh
set -o pipefail
python3 -B replay.py | diff -u results.json -
~~~

[Results](results.json) give the exact support lines, points, endpoint pairs and incidence lists. The checker tested under arm64 macOS and Python 3.12.8 also attempts to add the other mark to each single-contact layout and requires a split failure.

From the repository root.

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/joint-bridges/JointBridges.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/seam-reuse/joint-bridges/paper.tex
~~~

[Lean](JointBridges.lean) proves the slope ordering, ratio comparison and right-hand signs from the affine inputs and separated blocks. The written argument derives those inputs from the marked layout. The four segment representations are checked by the exact replay.

One fresh-context native consultation with explicit model override `gpt-6.2-astra` completed on agent `/root/astra_rank_four_joint_seam`. It supplied the sign lemma and an independent witness for the combined instance. The extension derives the crossing-distance inequality, verifies both single-contact controls and supplies a combined witness retaining the left conditions.

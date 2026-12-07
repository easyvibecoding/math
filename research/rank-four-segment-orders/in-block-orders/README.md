# Forcing a within-block contact order at rank four

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex) · [Previous joint seam](../nine-line-cuts/joint-ports/README.md) · [Seam reuse and the ratio counterexample](../seam-reuse/README.md)

A five-support carrier with seven marked contacts forces \(p_1\) before \(p_2\) when the block \(\{p_1,p_2\}\) is oriented before \(\{p_3,p_4\}\). The affine triangle proof applies to every legal realization of the original hypergraph with all supports free to move. Both orders of the second block have exact lifts with 16 points and 9 segments.

If either of the two compared contacts belongs to an opposite support with at most two marked contacts, that support can be reinserted to realize either order. This gives the matching minimum of five supports and seven marked contacts for this forced comparison in the simple carrier model. At the previous seam, directly adding the comparator makes the \(R\) support degree five. A standalone add-on that reserves room for both \(RW\) and \(RS\) must share at least one of those contacts to enforce the order.

## Reproduce

From this directory, use Python 3.12.

~~~sh
set -o pipefail
python3 -B witnesses.py | diff -u results.json -
~~~

[Results](results.json) contain the original incidence lists, rational coordinates and endpoints, both second-block orders, three separate releases that allow the first block to flip, and the prior seam's degree budget. Replayed under arm64 macOS and Python 3.12.8 with the standard library.

From the repository root.

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/in-block-orders/WithinBlock.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/in-block-orders/paper.tex
~~~

[Lean](WithinBlock.lean) checks the affine implication, exclusive-point separation and two-sided interval choice. The manuscript gives the literal geometric proof and the degree bound. The unrestricted recognition complexity remains open.

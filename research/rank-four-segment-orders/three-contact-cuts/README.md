# Three-contact cuts in rank-four segment representation

English · [繁體中文](README.zh-TW.md) · [Local draft](paper.pdf) · [TeX](paper.tex) · [Six-contact obstruction for fixed receivers](large-ray-interfaces/README.md)

A cut of one or two contacts factors into its sides. Three contacts also factor whenever each side uses at least two distinct supporting lines. Fixed generic layouts can be joined by choosing contact points in any prescribed open windows on the two sides and aligning three points by an affine map. In three-connected carriers, every three-edge cut with two nonsingleton sides automatically satisfies this condition. Triangle chains joined by matchings therefore admit all legal splits at every length.

A fully marked separating triangle in a three-connected carrier of maximum degree four has two sides. Each side contributes one distinct private contact per boundary support, alongside the two shared corner marks. If either side is nonsingleton, its three-contact cut factors. Two singleton sides give the known triangular bipyramid. Separating marked triangles are pairwise vertex-disjoint. With the marked path \(XY,YZ\) and two nonsingleton sides, a minimal obstruction surviving the factorization has attachment counts \((2,1,1)\) and \((1,1,2)\).

The five-line comparison fits the original budget. With two interior dividers fixed at \(u,v\), the shared marks and two probes enforce \(u>v\). The exact omission examples show what fails when one selector contact or one of the real triangle corners is removed. All three boundary supports are saturated. A repeatable triangular-prism chain factors at every seam and does not impose a relation between the two fixed boundary shapes in the three-contact test.

Theorem 6 joins arbitrarily many far contacts by one affine map when each side’s assigned rays lie in an open half-plane. For a matching of four contacts it gives a precise projective criterion using seven labelled affine point types. Corollary 7 eliminates a four-edge matching cut whenever even one port can choose its end. Corollary 8 proves realizability of all 6,561 full split choices for two complete four-support pieces linked by a matching. The fixed-ray negative example uses disjoint type sets beyond an explicit threshold. Three rational positive drawings check 3,788 literal incidences and nonincidences. [TailFrames.lean](TailFrames.lean) checks the reversible-ray enumeration and the barycentric denominator. Corollary 9 covers both sides of a four-edge matching cut when each has at most five supports, and removes a wheel side against any other side.

The four-contact analysis now permits two contacts on one receiver and gives additional factorization rules. [Repeated receivers](repeated-rays/README.md)

[One-sided virtual corner](one-sided-corner/README.md) glues a four-contact matching when one shore admits a compatible corner and the other has a generic drawing of its restriction.

## Reproduce

From the repository root:

~~~sh
set -o pipefail
topic=research/rank-four-segment-orders/three-contact-cuts
python3 -B "$topic/replay.py" | diff -u "$topic/results.json" -
python3 -B "$topic/ray-glue-replay.py" | diff -u "$topic/ray-glue-results.json" -
lake env lean -DwarningAsError=true "$topic/TriangleCuts.lean"
lake env lean -DwarningAsError=true "$topic/TailFrames.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$topic/paper.tex"
~~~

The replay uses Python's standard library and the existing exact linear feasibility routine. It verifies all 2187 prescriptions of the smallest opposite-heavy carrier by reconstructing exact layouts. It also checks cut patterns with repeated endpoints, four chains through eight layers, 49 fixed-divider comparisons, contact omissions, the four-window affine obstruction and the residual cut counts. It checks the chain and comparison witnesses as literal point-on-segment incidences. Lean checks three-point alignment, the direction determinant, contact counting and the right-exterior threshold. The geometric genericity and graph arguments are in the paper.

The smallest opposite-heavy carrier has private pairs \(PQ\) and \(RS\).
The contact lists are \(XP,XQ,YP,ZQ\) and \(ZR,ZS,YR,XS\), with the
two private edges \(PQ,RS\). The replay checks all 2187 prescriptions
using 417 exact seven-line layouts assembled from five-line samples.
The next marked-path case has two private supports on one side and a
triangle of three on the other. The doubly attached private support can use \(XZ\) or \(YZ\) in a surviving three-connected carrier. The two surviving carriers are settled by the [eight-line follow-up](../eight-line-cuts/README.md). The general rank-four complexity question remains open. [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)

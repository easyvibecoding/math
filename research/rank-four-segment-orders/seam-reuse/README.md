# Forcing orders at a saturated rank-four seam

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex) · [Previous within-block comparison](../in-block-orders/README.md) · [Joint bridge constraints](joint-bridges/README.md)

The old support \(Y\) already uses all four contacts. In the direction with block \(\{EY,RY\}\) before \(\{PY,FY\}\), the target order is \(EY<RY<PY<FY\). Keep \(RY,RW,RS\) on \(R\), allow the other supports to move, and retain exact point–segment incidence.

| Test | Result |
| --- | --- |
| Five-support \(K_5-01\) comparator | The two blocks force the full order on support 4 and permit arbitrary spacing after fixing its two outer points. The prescribed overlay reuses five marks and needs four new ones, taking \(E,R,P,F\) from three to five marks each. No marked \(K_4\) or \(K_5-e\) comparator can use \(YR\) or \(YP\) in a compatible augmentation. |
| Standalone add-ons inheriting the old marks and splits | Forcing both within-block comparisons needs at least **ten supports**. After peeling, at most nine supports leave ten compatible matchings. Each admits the rational order \(EY<RY<FY<PY\). |
| Full augmentation with new mark \(PR\) | It preserves both \(RW\) and \(RS\) under the cap of four. One exact witness has the intended orders on \(Y,Z\) but gives \(\Xi_L=2/5>9/100=\Xi_R\), reversing the comparison from the fixed-background argument. Moving only \(F\) gives a second witness that reverses the second block. Each lift has 59 points and 32 segments. |

The lower bound concerns standalone marked subgraphs of a contact- and split-preserving augmentation. The full sixteen-support tests concern the specified one-mark augmentation. General recognition and the existence of a compatible construction forcing the normalized comparison with a freely moving background remain open. [Dobler et al., §7](https://arxiv.org/html/2411.13985v4#S7)

## Reproduce

From this directory, run the rational verifier with Python 3.12 and the standard library.

~~~sh
set -o pipefail
python3 -B replay.py | diff -u results.json -
~~~

[Results](results.json) give the contact mapping and planar embedding of the chosen comparator, the complete boundary check, and the rational coordinates, endpoints and exact incidence sets of the full witnesses. [Boundary certificates](boundary-certificates.json) give the line coefficients for every matching. The checker reuses the existing literal segment verifier. Replayed with Python 3.12.8 on arm64 macOS.

From the repository root, check Lean 4.19.0 and compile the manuscript.

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/seam-reuse/SeamReuse.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/seam-reuse/paper.tex
~~~

[Lean](SeamReuse.lean) checks the five-support order inequality, the common-neighbour bound, the finite degree-cap test and the ratio calculation. The geometric peeling and the reductions to literal segments use the written proofs and the exact replay.

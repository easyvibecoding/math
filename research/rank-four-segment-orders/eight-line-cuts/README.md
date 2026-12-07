# Two eight-line carriers and an adjacent-pair elimination rule

English · [繁體中文](README.zh-TW.md) · [Local draft](paper.pdf) · [TeX](paper.tex)

Every legal block prescription is realizable on both eight-line carriers with marked path \(XY,YZ\) and private sides of sizes two and three. These are the \(U\)-to-\(XZ\) and \(U\)-to-\(YZ\) cases left by the [three-contact cut result](../three-contact-cuts/README.md). The two carriers have 6,561 labelled prescriptions each. Their degree-preserving symmetries give 3,321 and 6,561 orbits. The stored integer-line certificates contain 655 and 1,262 generic layouts, respectively.

Both graphs contain adjacent pairs of degree-three supports of the form \(P:X,Y,Q\) and \(Q:X,Z,P\). Place their intersections on \(X\) at \(a,d\), and put their mutual contact at \((r,\tau)\) as \(\tau\) tends to zero. The limiting marked orders are \((a,0,r)\) and \((d,1,r)\) in a normalized triangle. A remote window endpoint imposes one explicit sign on this motion. If each remote window contains the old corner strictly and the windows on \(X\) are the half-lines of one divider, the pair can always be reinserted. This gives an exact deletion rule under those hypotheses, including cases with an unmarked triangle crossing and cases in three-connected carriers of unbounded size.

In each eight-line carrier 2,916 fully prescribed instances fail both unchanged-corner conditions for the two adjacent pairs. The certificate verifier proves their feasibility along with every other prescription. This supplies a precise boundary of the simple deletion rule. The next marked-path case has at least nine supports when both sides are nonsingleton. A concrete next case has two private triangles and one doubly attached support on each side joined to \(X,Z\). General rank-four recognition remains open. [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)

## Replay

From the repository root, with Python 3.12 and Lean 4.19.0:

~~~sh
set -o pipefail
topic=research/rank-four-segment-orders/eight-line-cuts
python3 -B "$topic/verify.py" | diff -u "$topic/results.json" -
python3 -B "$topic/verify.py" --all-literal | diff -u "$topic/literal-results.json" -
python3 -B "$topic/flat_pair.py" | diff -u "$topic/flat-results.json" -
python3 -B "$topic/build_certificates.py" | diff -u "$topic/certificates.json" -
lake env lean -DwarningAsError=true "$topic/AdjacentPair.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$topic/paper.tex"
~~~

Run `python3 -B "$topic/verify.py" --case XZ --witness 00000000` to emit integer support lines and rational points and segments for an individual labelled prescription. The default verifier checks every marked order and all 1,917 distinct layouts. The full literal run lifts one witness per orbit and tests the actual point-segment incidence relation. The generator combines earlier five- and six-line samples using fixed seed `2026120608`. Lean verifies the scalar and order lemmas in the local insertion proof. The geometric genericity and graph arguments are in the paper.

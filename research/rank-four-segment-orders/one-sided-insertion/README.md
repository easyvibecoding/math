# One-sided reinsertion at rank four

English · [繁體中文](README.zh-TW.md) · [Local PDF](paper.pdf) · [TeX](paper.tex) · [Remote chord criterion and four-support deletion](../remote-chords/README.md)

## A. Fixed-input buffered comparison

The exact endpoint encoding keeps every required and forbidden membership and requires distinct points and distinct unordered endpoint pairs. Its tests include overlapping segments, a crossing without a marked point, and a singleton segment. The specified five-line block pattern on `K5−12` keeps its literal two segments per support and its private overlap marks. Its normalized polynomial consequences give `unsat`; the earlier analytic proof and Lean check establish impossibility independently. The positive control changes only the split on line 5 and supplies an exact rational model. [Five-line obstruction](../../value-ranked-extensions-2026-12-03/segments/README.md)

In the new fixed input the right signal moves to `(-1/4,-1)`, outside both parallel input guides. Its oriented areas with the unchanged left signal are `−1/2,+5/2`. The earlier parameter choice would make the right comparison carrier parallel to its auxiliary. A different choice of intermediate data extends the inputs with all 12 earlier marks and the endpoints of all six old segments fixed, and all 820 literal incidence tests pass. This is one exact extension. In two independent bounded runs, the three free-search cases reached the 6.5 s wall deadline; solver `unknown` with any other reason is reported separately. The supplied rational models give `sat`. The negative `unsat` uses the original incidence table plus the justified normalized consequences. [Previous comparator](../seam-reuse/joint-bridges/side-comparison/README.md) · [Proof and models](comparison-audit.json) · [Solver logs](solver-runs.json)

## B. Adjacent degree-three supports

Suppose the supports `P,Q` are adjacent and have other contacts `PX,PY,QX,QZ`. If the `QZ` window contains `XZ` in its interior, only `Q` needs to approach `X`. The sign of its slope supplies either extreme contact on `P`, and choosing the two marks on `X` supplies the desired singleton on `Q`. The `PY` window can be arbitrarily far from `XY`. The rule holds for any generic layout of the reduced carrier and uses only the original blocks on `X`. When `XZ` is marked in the `QZ` block on `Z`, or `Z` is free, this gives a deletion equivalence.

A modified prism family gives arbitrarily large three-connected mixed-degree carriers with no nontrivial cut of at most three contacts. Under the marked-corner condition every block prescription on the family is rationally realizable. The twelve-support control has `b>1/2` on `Y`, with the old corner at zero. The reduced layout extends for all nine pairs of extreme singletons. Each full drawing has 44 points and 24 segments. The selected contact fractions are `3/125` and `29/31`. The endpoint sign test in the PDF describes where the limit stops applying. [Exact drawings](insertion-results.json) · [Previous interval test](../nine-line-cuts/README.md)

Lean checks the half-line choices, rational contact identities and extremality and sign conditions. The geometric construction, labelled deletion equivalence and prism argument are in the written proof. The general recognition problem remains open. [Lean](OneSidedInsertion.lean) · [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)

## Replay

Run from the Math repository root. The exact replay requires only Python 3.12 or later. The optional solver audit used Z3 4.15.4 and Python 3.15 on arm64 macOS. [Pinned Z3 package](https://pypi.org/project/z3-solver/4.15.4.0/)

```sh
dir=research/rank-four-segment-orders/one-sided-insertion
python3 -B "$dir/audit_comparison.py" > /tmp/rank4-comparison-audit.json
cmp "$dir/comparison-audit.json" /tmp/rank4-comparison-audit.json
python3 -B "$dir/replay.py" > /tmp/rank4-insertion.json
cmp "$dir/insertion-results.json" /tmp/rank4-insertion.json
# Uses an environment with z3-solver==4.15.4.0 already available
python3 -B "$dir/audit_comparison.py" --solve --timeout-ms 5000 --wall-ms 6500
lake env lean -DwarningAsError=true "$dir/OneSidedInsertion.lean"
lake env lean -DwarningAsError=true research/value-ranked-extensions-2026-12-03/segments/FiveLineObstruction.lean
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

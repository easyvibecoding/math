# Certified entrywise approximation for rank-two Gram cycles

English · [繁體中文](README.zh-TW.md) · [Zenodo collection DOI](https://doi.org/10.5281/zenodo.24756519)

For a cycle with rational correlations and unit diagonal, let \(D(c)\)
be the smallest maximum change in a specified entry needed to admit a
positive semidefinite completion of rank at most two. For rational
\(0<\varepsilon\le2\), the solver gives rational bounds
\(L\le D(c)\le U\) with \(U-L\le\varepsilon\). It gives rational planar
unit vectors attaining error \(U\). It uses
\(O((n/\varepsilon)\log^2(2+1/\varepsilon))\) rational comparisons and
requires no phase catalogue.

[Working note and proofs](note.pdf) · [Source](note.tex) · [Lean mesh lemmas](CircleMesh.lean) · [Exact replay](verification.json)

## Why the approximation is certified

A rational circle net of \(4m\) points has chord covering radius \(1/m\).
Both endpoints of an edge can move to the net at a cost of at most
\(2/m\) in their dot product. On the finite net, an accepted predecessor
lies in an interval on each of two semicircles. Exact binary searches
and range queries identify the feasible interval efficiently. Bisection
gives a mesh lower bound from an infeasible discrete threshold and an
upper bound from an explicit witness. Subtracting \(2/m\) from the
mesh lower bound gives the continuous lower certificate.

In angular \(\ell_p\) distance, the optimum is exactly
\(\rho/n^{1-1/p}\), where \(\rho\) is the smallest circular residual
of any signed sum of the input arccosines. The upper proof
distributes an optimal winding residual equally among the signed
angles, then folds each angle back to \([0,\pi]\). The corresponding
entrywise lower and upper bounds are \(1-\cos(\rho/n)\) and
\(2\sin(\rho/(2n))\). No floating-point trigonometry is used in the
entrywise algorithm.

## Exact and promised-gap decisions

The approximation gives a polynomial-time decision when the promised
entry-distance gap is fixed or inverse polynomial. Exact rank-two cycle
feasibility is a separate test. The exact angular sign criterion appears
in Eisenberg-Nagy, Laurent and Varvitsiotis. The Lissajous and algebraic
descriptions appear in Laurent, Mascarin and Telen. The existing rational
cycle reduction supplies explicit exact hardness and describes its
arithmetic scope. This note derives distance and algorithmic claims
within the single-cycle entry metric.
[Signed cycle criterion, Lemmas 2.1 and 3.2](https://arxiv.org/pdf/1203.6602) ·
[Lissajous description, Remark 2.7](https://arxiv.org/html/2605.02484v1) ·
[Existing explicit rational reduction](https://doi.org/10.5281/zenodo.24682208)

## Replay

~~~sh
track=research/six-track-followups-2026-12-03/gram
python3 -B "$track/verify.py" --check "$track/verification.json"
work=$(mktemp -d)
python3 -B "$track/verify.py" --epsilon 1/16 0 0 0 > "$work/triangle.json"
python3 -B "$track/verify.py" --check-certificate "$work/triangle.json" --epsilon 1/16 0 0 0
lake env lean -DwarningAsError=true "$track/CircleMesh.lean"
~~~

The saved run covers 500 interval decisions against an independent
dense recurrence, including equality boundary cases. Four altered
certificates are rejected. The Lean proof covers the rational
parametrization, the chord bound, and the Gram-entry perturbation
inequality. The winding formula, mesh search and bit bound are proved
in the working note.

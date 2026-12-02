# Complete-basis qutrit contexts in a fixed phase palette

English · [繁體中文](README.zh-TW.md)

Keeping all 57 projective rays in the unit-coordinate Eisenstein palette, the minimum number of one-step pair-completion rays needed for a complete-basis contradiction is **36**. The resulting witness has 93 rays and 58 complete contexts. The lower bound applies to the full three-lineage menu of 108 candidate additions. It assumes that every original ray and every complete basis on the selected rays is retained. [Exact checker](verify.py) · [Certificate and witness](certificate.json)

## Which KS model?

A context here is an actual orthogonal triple of distinct rays in \(\mathbb C^3\). Each ray has one shared Boolean value, and each included triple must sum to one. Stray orthogonal pairs impose no constraint in this model. If the third ray completing such a pair is included and occurs in just its own context, the extended exactly-one equation enforces the pair's at-most-one constraint. Conversely, any valuation satisfying the pair constraint extends uniquely at that third ray.

Cabello's *Simplest Kochen–Specker Set*, arXiv v3, imposes both orthogonal-pair exclusion and exactly-one on bases. Its 33 rays support 14 complete bases. The same 14 bases alone have 15,552 assignments in the exact enumeration here. Navara and Svozil's arXiv v3, Definitions 1–2, uses complete contexts and reconstructs three 69-ray, 50-context lineages inside a 165-ray, 130-context union. Each lineage is the earlier Pavičić–Megill hypergraph. The complete-basis threshold of 36 within the repository's separate **real** bounded-integer menu uses different coordinates and a different objective. [Cabello, v3](https://arxiv.org/html/2508.07335v3) · [Navara–Svozil, v3](https://arxiv.org/html/2509.08636v3) · [Pavičić–Megill, v4, Table I](https://arxiv.org/pdf/2202.08197v4) · [Existing real-coordinate experiment](../../hermitian-orthogonality/README.md)

The distinction between the 33-ray reduction and its 69-ray completion is already explicit in the literature. The result here minimizes the number of added private completion rays across all three lineages. The 58-context count applies with the full 57-ray core retained. Minimizing the total number of contexts after arbitrary core deletions or in a larger palette with subsequent completion rounds is a different problem. [Pavičić, *On Simplest Kochen–Specker Sets*](https://arxiv.org/html/2512.10483v1)

## Finite theorem and certificate

Let \(\omega^2+\omega+1=0\), with \(\omega\ne1\). Normalize the first nonzero coordinate to \(1\) in each nonzero vector over \(\{0,\pm1,\pm\omega,\pm\omega^2\}\) and identify by ray. This gives 57 core rays. For each orthogonal core pair not in any complete core basis, allow one added ray in its unique common perpendicular direction. Take all complete contexts induced on the union of the core and the selected additions.

**Proposition.** Exactly 36 additions are necessary and sufficient for this scenario to have no Boolean exactly-one assignment. The check below is exhaustive over the declared menu.

1. **Coordinates.** Exact Eisenstein arithmetic gives 22 core bases. They comprise the coordinate basis, nine bases each containing a coordinate axis and two rays supported in its perpendicular coordinate plane, and twelve bases partitioning the 36 fully supported rays. The remaining 108 orthogonal pairs join a ray supported on two coordinates to one supported on all three. Their perpendicular completions are 108 distinct rays. Enumeration of all orthogonal triples on all 165 rays verifies that each added ray belongs to one basis, namely the unique triple completing its own pair. This implies the same context inventory for every subset of additions.
2. **Fix the value-one axis.** Its three associated coordinate-plane bases force their two other rays to zero. The other six coordinate-plane bases each choose one of their two rays. These binary choices give 64 boundary states. A candidate completion can only constrain the two-coordinate endpoint when its perpendicular axis was not chosen as the value-one axis. Each candidate is therefore active under two of the three axis choices.
3. **Cover the boundary states.** With the 64 boundary values fixed, a fully supported ray is forbidden when it has a selected completion adjacent to a value-one endpoint. All three fully supported rays in a basis must be forbidden to obstruct that basis. A boundary state extends if every one of the twelve fully supported bases has some allowed ray. The checker represents each local forbidden-basis predicate by a 64-bit mask. For a fixed axis there are two active endpoints per fully supported ray. The six endpoints of a fully supported basis belong to six distinct live binary pairs. There are three nonempty choices of active edges at each basis ray. This gives 27 potentially useful options per basis, with 3, 4, 5, or 6 selected edges. The respective upper bounds on mask sizes are 8, 12, 18, and 27. An option with an empty choice at any ray covers no boundary state and can be dropped.
4. **Lower bound.** For one axis, partition each budget up to 23 into local costs of 3–6, since each selected completion belongs to a unique fully supported basis. Enumerate assignments to distinct bases and unions of their masks. Skip any branch where the number already covered plus the sum of the remaining single-basis bounds is below 64. The exact replay finds no full cover. Coordinate permutations preserve the whole candidate menu, so every axis needs at least 24 active completions. Each selected completion contributes to exactly two of these three counts. Thus at least \(3\cdot24/2=36\) additions are necessary.
5. **Upper bound.** Take the 36 completions incident to the twelve fully supported rays of the Fourier lineage. The checker reconstructs this set directly by the exponents of the coordinates modulo three, discarding signs. It verifies that these additions cover all 64 states for each of the three axes, at cost 24 active additions per axis. The other two lineages' original core rays and their contexts stay present. The certificate lists the selected core pair indices in deterministic order.

The checker establishes the arithmetic inventory, tests all 64-state unions up to the relevant budget, and verifies the 36-addition witness. The geometry-to-search proof is above. This finite calculation has no Lean formalization here. [Rerunnable certificate](certificate.json)

**Corollary with optional core rays and contexts.** In any subfamily of the reconstructed 130 contexts, unsatisfiability requires at least 36 private completion contexts. Otherwise restoring the missing core while keeping the same private contexts would preserve the contradiction with fewer than 36 additions. One 69-ray lineage attains the private-context bound with 36 added contexts and 14 core contexts. The 58-context count above concerns the mandatory 22-context core.

## Angle gap and scope

On the explicit 93-ray witness the smallest strictly positive squared overlap of two distinct rays is \(1/36\). Let \(P,Q\) denote their normalized rank-one projectors, and suppose their approximations \(P',Q'\) are still rank-one projectors with \(\|P'-P\|_{\rm op},\|Q'-Q\|_{\rm op}\le\eta\). Then
\[
 |\operatorname{tr}(P'Q')-\operatorname{tr}(PQ)|\le 2\eta.
\]
This follows by adding and subtracting \(\operatorname{tr}(PQ')\) and bounding each term against a rank-one projector of trace one. If \(\eta<1/144\), thresholding measured squared overlaps at \(1/72\) recovers the exact orthogonality graph under this mathematical perturbation model. The conclusion concerns adjacency reconstruction for approximate projectors. A laboratory test of noncontextuality would also need a model of measurement errors, outcome statistics and operational equivalences. The lower bound uses this complex realization. It makes no claim about real realizability of arbitrary incidence-preserving alternatives.

## Replay

From the repository root, run the following with Python 3.10 or later. Only the standard library is used.

~~~sh
topic=research/six-track-screening-2026-12-03/qutrit-contexts
python3 -B "$topic/verify.py" --check "$topic/certificate.json"
~~~

The local macOS arm64 run using Python 3.15.2 completed certificate generation in about 13 seconds. The runtime is a reproducibility note for this finite enumeration.

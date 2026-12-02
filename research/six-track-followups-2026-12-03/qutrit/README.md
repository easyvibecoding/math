# Exact minimum in the 165-ray qutrit menu

English · [繁體中文](README.zh-TW.md) · [Zenodo collection DOI](https://doi.org/10.5281/zenodo.24756519)

**The minimum is 50 complete contexts, and the minimum number of used rays is 69**, among all subcollections of the 130 complete bases in the fixed 165-ray qutrit menu. Core rays and contexts may be omitted. Both objectives have the same three labeled minimizers, the previously published 69-ray lineages. The new certificate is the lower bound and equality classification for this specific menu. [Working note](note.pdf) · [Machine-readable receipt](certificate.json)

## Which problem

One Boolean value belongs to each projective ray. Every retained complete orthogonal triple must have exactly one true ray. We may omit any triple and impose no extra constraint on a pair outside the retained triples. The fixed stated geometry is over the complex Eisenstein palette. [Prior exact reconstruction of the menu](../../six-track-screening-2026-12-03/qutrit-contexts/README.md)

Navara and Svozil give the 165-ray inventory, its 130 contexts, and the three 69-ray, 50-context uncolorable lineages. Their v1 abstract calls the nucleus minimal. The certificate here independently proves optimality and the equality classification over all labeled subcollections of this inventory. Pavičić and Megill already list three smallest 69–50 criticals for their 169-ray, 120-context master, which is a different inventory. Static Boolean uncolorability is the only physical predicate tested. [Navara–Svozil v3, §§II–III](https://arxiv.org/html/2509.08636v3) · [Their v1 abstract](https://arxiv.org/html/2509.08636v1) · [Pavičić–Megill v4, Table I](https://arxiv.org/html/2202.08197v4)

## Proof

1. **Inventory.** The previous exact Eisenstein checker reconstructs 22 core contexts and 108 private completion contexts. The core comprises one coordinate basis, nine coordinate-plane bases and twelve disjoint full-support bases. Every private context links one two-coordinate ray and one three-coordinate ray through a third ray used nowhere else. Each full-support ray is incident to three private contexts.
2. **Coordinate basis.** Omitting the coordinate basis admits a valuation. Set all three coordinate axes true and all two-coordinate rays false. Pick one ray in each retained full-support basis, and set unused full-support rays false. Each private completion then has a unique value satisfying its own triple.
3. **Core lower bound.** Restore all 108 private contexts temporarily. Fix the true coordinate axis. A retained coordinate-plane basis at either other axis chooses one of two rays. At the true axis its plane rays are false. Both rays of each omitted plane basis can also be set false. An omitted full-support basis can set all three of its rays false. These zero assignments preserve the ability to satisfy private contexts because each private triple is equivalent to at-most-one on its core pair. A full-support ray is blocked if an incident private context has a true two-coordinate endpoint. A branch has no extension exactly when some retained full-support basis has all three rays blocked. The checker enumerates all $2^9$ plane selections and covers all 64 nominal choices per axis. An omitted plane makes its corresponding nominal choice redundant. For each plane selection, the checker tests all support subsets up to and including the first successful cardinality, or certifies that even all support bases fail to cover. It returns the frontier below. At minimum core cost only all nine planes and three particular support quadruples qualify.

| Retained plane contexts | Plane selections allowing a contradiction with all private contexts | Least number of full-support contexts |
| ---: | ---: | ---: |
| 0–6 | 0 | — |
| 7 | 9 | 12 |
| 8 | 9 | 8 |
| 9 | 1 | 4 |

4. **Private lower bound.** Conversely restore all missing core contexts and keep only the originally selected private contexts. Adding constraints preserves any contradiction. The earlier boundary-mask search gives at least 24 live private contexts for each chosen coordinate axis. The set is invariant under cycling the coordinates and every private context is live under exactly two axis choices. Thus there must be at least $3(24)/2=36$ private contexts.
5. **Equality.** The bounds give $14+36=50$. With exactly 14 core contexts, the four chosen full-support bases contain twelve rays from one phase class. Private contexts attached to unretained full-support bases can all be deleted together without creating a valuation. Any valuation after removing them can set those full-support rays to false, keeping every retained constraint and allowing all deleted private triples to be completed. Hence a 50-context minimizer must allocate its 36 private contexts to its twelve retained full-support rays. There are exactly 36 such contexts, and the checker confirms all three resulting subcollections are uncolorable.

**Ray count.** Each selected private context contributes its own ray. Three axes, two rays from each retained plane context, and three rays from each retained full-support context contribute distinct core rays. For seven, eight, or nine plane contexts the frontier therefore gives at least 89, 79, or 69 used rays, respectively. Equality at 69 forces all nine plane contexts, four full-support contexts and exactly 36 private contexts. It gives the same 50-context classification.

The finite search proves the lower bounds for this menu. An independent exactly-one solver verifies all three contradictions and all 150 single deletions. Lean checks private-pair elimination, the three-axis double count, and the context and ray budget implications. The geometric inventory and finite mask search are checked in Python. [Lean source](ContextBudget.lean) · [Exact checker](check.py)

## Replay

From the repository root, use Python 3.10 or later and the pinned Lean environment. The checker reuses the earlier qutrit verifier, so keep both directories in the checkout.

~~~sh
topic=research/six-track-followups-2026-12-03/qutrit
python3 -B "$topic/check.py" --check "$topic/certificate.json"
lake env lean -DwarningAsError=true "$topic/ContextBudget.lean"
~~~

Use `--write` with a fresh path to regenerate the receipt. The existing receipt includes the triples of all three labeled minimizers and the optional-core profiles.

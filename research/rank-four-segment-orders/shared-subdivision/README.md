# Shared subdivisions of cycle-square segment orders

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf)

Theorem 2 classifies replacing two vertex-disjoint contacts of the same kind in the near/far cycle square by a single new support with two blocks. All even cases are realizable. At odd length the five-cycle cases fail, as do two far contacts with consecutive centers at every odd length. Every other case has a rational drawing. The proof uses a sign that changes at each surviving far contact and is forced to agree at the new support.

Theorem 3 gives a polynomial-time test for carriers with just one support whose two blocks lie in the same block component, provided both blocks have size two and neither block's pair of neighbors is already marked. Lemma 1 extends any generic drawing of the smoothed carrier while fixing its other lines and original contacts. The underlying segment model allows overlaps and crossings.

The written paper proves conversion from segment drawings, smoothing, the positive constructions and the recognition reduction. Lean verifies the six seven-support base orders and proves the odd obstruction from its affine hypotheses, including the determinant and parity steps. The Python replay checks 24 rational positive layouts and six negative classifications in its cycle-square cases, along with a separate fixed-layout smoothing and decision-domain controls. It checks 48,096 literal point–segment pairs. The C++ replay provides an independent finite check of four negative cases and one positive control by enumerating allowable crossing orders.

Proposition 5 gives the same carrier with two rational retained layouts, one extendable and one impossible to extend. The obstruction follows from the signs of the two axis intercepts and the required third-quadrant contact. Theorem 6 gives a constant-size boundary signature for a fixed layout. The complete and boundary-only exact sweeps agree on all four controls in `blocked-results.json`.

Theorem 8 classifies the entire two-red-path and one-blue-cycle family with both neighbor pairs already marked. The known five-support obstruction is the only negative case. The color-switch proof uses the protected shortening for two spanning paths. Its replay constructs 721 affirmative small profiles, four terminal certificates on twelve retained supports, and long controls with coincident quotient edges. Lean checks the four terminal order pairs. Theorem 7 gives an independent proof for simple edge-disjoint quotients using a 224-entry table verified in Lean.

Proposition 9 gives an obstruction at every even cycle length with just one already marked pair. Lean verifies the receiving determinant signs and even parity from their stated hypotheses. Proposition 10 gives a realizable eight-support carrier whose only protected shortening leads to such an obstruction.

Theorem 12 classifies the case with exactly one already marked pair in the same two-path and one-cycle family. The even rewirings are the only obstructions. The replay checks all 3,456 small cases, the 64 remaining terminal cases, and 9,825 inverse expansions. Corollary 13 combines the tests for all pairings and all numbers of already marked pairs.

Theorem 14 classifies the blue-path case when the blue ends are nonadjacent in red. The single exception has five supports. Proposition 16 gives a protected shortening to 138 old supports when the blue ends are red-adjacent and a crossed pair is already marked. The replay verifies 9,506 affirmative small profiles in this remaining class.

A separate replay checks the protected shortening and reconstructed orders on 96 seeded inputs on 17, 25 and 60 retained supports. All terminal samples have at most twelve supports.

Theorem 17 treats free supports under partial separation of prescribed blocks. The only obstructions in that class are wholly prescribed isolated odd squares. Proposition 18 gives a rational example where every completion has a repeated prescribed support.

Theorem 19 proves that up to three matching contacts at distinct receiving supports can join any two fixed generic drawings with open receiving windows, moving one by an affine map. Sixteen rational controls check this for the two allowed states of the free five-support configuration.

Theorem 20 lifts a fixed drawing after simultaneously smoothing several block paths. First-order displacements separate coincident limiting supports, while refinement digits handle multiple deleted supports with the same pair of anchors. The exact three-connected nine-support control restores three repeated supports and fixes six real contacts. The replay also includes pinned anchors and a two-path bundle where the arbitrarily small localization test fails but the prior four-port return succeeds. This is a positive lifting rule.

Theorem 21 drops the refinement requirement when the two original paths of each deleted support have disjoint sets of retained endpoints. Doubly connected groups can be removed and returned without shortcuts. In the exact marked-shortcut control, the original shortcut is already an edge; the return still fixes that contact and passes 540 point–segment checks. Lean checks selected interpolation and displacement steps of Theorem 20. The lifting arguments for Theorems 20 and 21 are written proofs.

Theorem 22 decides whether every returning contact can approach its assigned virtual mark with the retained lines fixed. Corollary 23 gives the two purely combinatorial obstructions. The exact replay checks row-span certificates, two rational lifts needing two perturbation orders, and a seven-support drawing with sharp projected radius 1/3. The same retained geometry admits that ordinary lift. Lean checks the row-span displacement bound and the triangle's cancellation of slope factors.

Theorem 25 gives a boundary-slot lift when at most two paths meet each retained support, even if arbitrarily local lifting fails. The shared-receiver control keeps an already marked shortcut and has a maximum boundary shift of 1/8192 per coordinate. Theorem 26 covers unbounded three-path returns with cyclic first-pair types. Corollary 27 covers every three-path core on exactly three deleted supports. Ten rational controls check the latter two results, including cyclic return of a doubly connected group. Lean checks the interval gaps and two inequalities of the three-slope table.

Theorem 28 treats four paths sharing a retained support when the first types are all different. The four-cycle and triangle-with-leaf constructions cover every virtual slot order. The replay builds 48 literal rational drawings and separately checks 2,160 auxiliary-point cases. Proposition 29 proves that if a first pair repeats, the template with one auxiliary point per path forces every height to zero. Lean verifies the closing cycle factor and its strict placement in the gap.

Theorem 30 also applies to repeated first types when reversibly removing the doubly connected groups removes all two-cycles of surviving first edges. The exact repeated-first control restores both marks on the common receiver in one block and keeps five earlier real contacts fixed.

Theorem 31 covers all three-path returns with four deleted supports, including the 16 profiles with repeated first type. The certificates cover every virtual spacing through affine inequalities on the two outer intervals and a half-line projective transformation inside the middle interval. Lean checks all 64 certificates and profile coverage in the kernel, and verifies both analytic inequalities. The Python replay checks 64 literal layouts and 16,128 point–segment pairs.

Theorem 32 shortens globally separated instances with two disjoint red paths and one spanning blue path to at most 126 selected supports. Any separated drawing of the shortened part extends with all six boundary marks fixed. The exact replay lifts 4 supports to 40 and checks 13,860 point–segment pairs. Proposition 33 gives arbitrarily long fixed-layout controls where every legal one-support shortcut crosses the wrong side in red.

Theorem 34 closes the previously bounded case where the blue path ends are red-adjacent and at least one prescribed pair is already blue. Four order-preserving removals reduce the instance, or the short red path has a direct construction. The full blue-path class has the single five-support obstruction of Theorem 14. Lean checks the 26 base profiles and four shifted-pair insertions. Six large controls verify 19,418 literal point–segment pairs. The replay uses bounded order search at its terminal test fixtures. The polynomial-time proof uses the existing nonadjacent-end shortening there.

## Reproduce

Run from the repository root. The Python replay uses only the standard library. Run the Lean command in the existing Lake environment.

```bash
dir=research/rank-four-segment-orders/shared-subdivision
python3 -B "$dir/replay.py" > /tmp/rank-four-shared-subdivision.json
cmp "$dir/results.json" /tmp/rank-four-shared-subdivision.json
python3 -B "$dir/blocked-replay.py" > /tmp/rank-four-blocked-reinsertion.json
cmp "$dir/blocked-results.json" /tmp/rank-four-blocked-reinsertion.json
python3 -B "$dir/double-blocked-replay.py" > /tmp/rank-four-double-blocked.json
cmp "$dir/double-blocked-results.json" /tmp/rank-four-double-blocked.json
python3 -B "$dir/one-blocked-replay.py" > /tmp/rank-four-one-blocked.json
cmp "$dir/one-blocked-results.json" /tmp/rank-four-one-blocked.json
python3 -B "$dir/one-blocked-expansions.py" > /tmp/rank-four-inverse-expansions.json
cmp "$dir/one-blocked-expansion-results.json" /tmp/rank-four-inverse-expansions.json
python3 -B "$dir/blue-path-replay.py" > /tmp/rank-four-blue-path.json
cmp "$dir/blue-path-results.json" /tmp/rank-four-blue-path.json
python3 -B "$dir/adjacent-blue-ends.py" > /tmp/rank-four-adjacent-blue-ends.json
cmp "$dir/adjacent-blue-ends-results.json" /tmp/rank-four-adjacent-blue-ends.json
lake env lean -DwarningAsError=true "$dir/AdjacentBlueEnds.lean"
python3 -B "$dir/nonclosable-reduction-replay.py" > /tmp/rank-four-nonclosable-reduction.json
cmp "$dir/nonclosable-reduction-results.json" /tmp/rank-four-nonclosable-reduction.json
python3 -B "$dir/free-block-replay.py" > /tmp/rank-four-free-blocks.json
cmp "$dir/free-block-results.json" /tmp/rank-four-free-blocks.json
python3 -B "$dir/free-port-gluing-replay.py" > /tmp/rank-four-free-port-gluing.json
cmp "$dir/free-port-gluing-results.json" /tmp/rank-four-free-port-gluing.json
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$dir/wiring_controls.cpp" -o /tmp/rank-four-wiring
/tmp/rank-four-wiring > /tmp/rank-four-wiring-results.txt
cmp "$dir/wiring-results.txt" /tmp/rank-four-wiring-results.txt
python3 -B "$dir/multi-smoothing-replay.py" > /tmp/rank-four-multi-smoothing.json
cmp "$dir/multi-smoothing-results.json" /tmp/rank-four-multi-smoothing.json
python3 -B "$dir/anchored-smoothing-replay.py" > /tmp/rank-four-anchored-smoothing.json
cmp "$dir/anchored-smoothing-results.json" /tmp/rank-four-anchored-smoothing.json
python3 -B "$dir/four-support-templates.py" > /tmp/rank-four-four-supports.json
cmp "$dir/four-support-results.json" /tmp/rank-four-four-supports.json
python3 -B "$dir/four-support-templates.py" --lean > /tmp/RankFourSupportReplay.lean
lake env lean -DwarningAsError=true /tmp/RankFourSupportReplay.lean
python3 -B "$dir/separated-shortening-replay.py" > /tmp/rank-four-separated-shortening.json
cmp "$dir/separated-shortening-results.json" /tmp/rank-four-separated-shortening.json
lake env lean -DwarningAsError=true "$dir/MultiSmoothing.lean"
lake env lean -DwarningAsError=true "$dir/SharedSubdivision.lean"
lake env lean -DwarningAsError=true "$dir/DoubleBlocked.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

Theorems 3, 8, 12, 14, 17 and Corollary 13 give decisions for specified subfamilies. Arbitrary rank-four, point-degree-two recognition remains open. [Local research checkpoint](frontier.zh-TW.md)

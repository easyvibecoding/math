# Four interface states for rank-four segment representation

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex)

[Cyclic pairs of supports in alternating directions](strip-rings/README.md) gives unbounded even constructions and an exact limitation of the parallel-pair model.

Two pieces sharing exactly two supporting lines can be joined if and only if their sets of feasible states intersect. The four states record which side of an oriented separator the lines' common crossing lies on, independently on the two lines. The chosen crossing and two separators form an affine frame. This is why the criterion needs no lengths, angles, or distances between marks.

The dynamic program in Theorem 2 splits at one- and two-vertex cuts. The exact running time is \(2^{O(k\log(k+2))}\operatorname{poly}(|H|)\) with \(k\) the largest terminal bag size, floored at three. The 20-line control has 36 marks in the contact graph and block cycle rank 17, but needs only bags of size at most four. This works for nonplanar as well as planar inputs and does not add contacts when making a structural separation edge.

At a three-line separator, the joint triple of all pair states is not enough. In the five-line counterexample both \(K_4\) pieces are feasible, with identical states at their shared triangle, but their union is not. In Proposition 3 a fourth line fits a fixed triangle exactly when the product of two ratios exceeds a third. Proposition 4 makes one-line insertion with fixed boundary geometry an exact union of strict linear programs. Neither result gives the unrestricted complexity classification asked in [Dobler et al., §7](https://arxiv.org/html/2411.13985v4#S7).

Theorem 5 classifies the near–far prescription on the square of a cycle. Put the distance-one contacts in one block and the distance-two contacts in the other. Even cycles have explicit rational layouts. Odd cycles are impossible by a product-of-signs argument, but deleting any one contact or dropping any one split makes the whole instance realizable. The carriers are four-connected, so these give arbitrarily large minimal obstructions that smaller contact restrictions cannot detect. The same construction gives the original four-uniform, two-regular hypergraphs with \(4n\) vertices and \(2n\) hyperedges. Removing any one vertex admits a rational segment representation. Neither a split-planar result nor a complexity lower bound is claimed.

## Cyclic layers and triangle-free quartic carriers

Theorem 7 removes two unjoined supports with the same four neighbours when their splits differ and the four replacement contacts are available. Every generic reduced layout lifts with all retained supporting lines fixed. Copying a nearby support with the same split has a different local test. If the four receivers place the two contacts in opposite blocks, a required sequence of displacement signs can change at most once along the old line.

Theorem 8 considers a cycle of two-line layers with all four contacts between successive layers. Every prescription at four, five, or six layers has a rational layout. At arbitrary length, the theorem covers up to three layers carrying a nonmixed split. Such a split puts the two preceding contacts in one block and the two following contacts in the other. Corollary 9 covers every prescription on a triangle-free simple 4-regular carrier with at most ten supports.

## A simultaneous common-point lift

Theorem 10 deletes an entire group when each deleted support has one block of internal contacts and one block of contacts to retained lines. A pair going to the same receivers can share a virtual old contact if the two receiving slots agree. Every generic reduced layout lifts without moving retained lines or old marked crossings. The overlap pins may be chosen afresh.

Theorem 11 realizes the result of subdividing every marked contact, even with an arbitrary degree-two graph on the subdividers using their other blocks. The original unsplit prescription can be impossible. Corollary 12 gives arbitrarily large triangle-free quartic examples of this at girth six. With repeated receiver pairs and incompatible splits the common-point construction can fail even when the original carrier is drawable.

## Which partial subdivisions preserve an obstruction

Proposition 13 gives a polynomial recognition test for a common separator when the two color graphs each have maximum degree two. It recursively orders the connected parts of either color. The only obstructions are entire odd cycle squares with their near and far contacts as the two colors.

Corollary 15 applies this to arbitrary partial subdivisions in consistently colored carriers. One split-preserving subdivision anywhere in each odd cycle-square component suffices, even if the added supports have their own contacts linking different old components. If an odd cycle square is left intact, it is still impossible in any drawing. Theorem 14 proves the geometric step with the old lines fixed. It places all new lines near one far point on the separator, including when different new lines use different sides. The broader form of the test accepts a supplied set of supports and derives the consistent coloring of its collapsed graph. An uncolorable collapsed graph lies outside this test.

## Replay and scope

From the repository root:

~~~sh
set -o pipefail
topic=research/rank-four-segment-orders/two-separator
python3 -B "$topic/replay.py" | diff -u "$topic/results.json" -
lake env lean -DwarningAsError=true "$topic/TwoSeparator.lean"
python3 -B "$topic/mixed-two-line-rings.py" | diff -u "$topic/mixed-two-line-results.json" -
lake env lean -DwarningAsError=true "$topic/PairedSupports.lean"
python3 -B "$topic/pencil-replay.py" | diff -u "$topic/pencil-results.json" -
python3 -B "$topic/partial-subdivision-replay.py" | diff -u "$topic/partial-subdivision-results.json" -
lake env lean -DwarningAsError=true "$topic/PencilSmoothing.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$topic/paper.tex"
~~~

- The code uses only the Python standard library and the existing [rational line catalogue](../five_lines.py). It implements the bag recurrence up to five lines per bag, checks coverage and running intersection and rejects invalid decompositions. It is not a full implementation of general real quantifier elimination.
- The [results](results.json) include the exact 20-line control, five tree-vs-direct decisions, three rejected decompositions, the edge-only incompatibility, 196 arithmetic cross-checks of the triangle threshold, five even cycle-square layouts, and fifteen odd-cycle deletion controls checked again at the literal hypergraph segment incidences. Both balanced side shapes tested (144 and 432 prescriptions) have all four states in every tested case. These tests do not rule out a state conflict at a proper two-cut in a larger undecorated carrier.
- [Lean 4.19.0](TwoSeparator.lean) checks the affine alignment, positivity of the direction rescaling, the scalar equivalences for the triangle probe, and the odd cyclic determinant contradiction. The generic perturbation, graph recurrence, complexity, cycle constructions and deletion induction are written proofs. The tests are exact external computations.
- Replayed on macOS arm64 with Python 3.12.8. No timing or new publication claim. The [previous finite classification and literature notes](../split-planar/README.md) remain separate.

The new [rational replay](mixed-two-line-rings.py) checks 6,561 four-layer, 59,049 five-layer, 531,441 six-layer and 59,049 crown-graph prescriptions via exact witnesses for 23, 306, 1,108 and 324 representatives, respectively. The 15 explicit ring controls exercise both geometric lifts, including each parity with three nonmixed layers. The original witness search used Python seeds 8482629, 503359, 605264 and 105550610, respectively. The replay uses only stored rational data. [PairedSupports.lean](PairedSupports.lean) checks the matching and affine-sign lemmas. The geometric lifts, cataloguing action and unbounded reduction are proved in the text.

The [common-point replay](pencil-replay.py) checks five exact layouts and 16,472 literal pairs, keeping all old lines fixed in the eleven-support lift. It was run with Python 3.15.2 on macOS arm64. [Lean](PencilSmoothing.lean) checks the scalar inequality and ray-order obstruction. The geometric reduction and graph arguments are in the paper.

The [partial-subdivision replay](partial-subdivision-replay.py) checks 18,254 literal pairs in eight positive layouts and one intact-odd-square rejection. A drawable input with an inconsistent coloring verifies the boundary of the test. Lean also checks the scalar far-point formula.

The current frontier is the three-connected carrier with unbounded size. The metric probe suggests a route through strict inequalities, but naively sharing one line between two fully marked probes needs six contacts, not four. Strict signs also cannot pin a continuously movable anchor to an exact copied ratio.

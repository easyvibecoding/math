# Extending fixed free supports in rank-four segment arrangements

[繁體中文](README.zh-TW.md) · [PDF](paper.pdf) · [TeX](paper.tex)

Theorem 1 extends any generic drawing of the free supporting lines when the nontrivially split supports induce a matching and isolated vertices. The proof reserves a joint mark in two open half-planes and moves the new lines in the pencil through that mark. It preserves the free lines and their mutual contacts.

Theorem 2 tests the transverse clustering construction in polynomial time. Remove the free supports from the block graph and give each remaining component a center lying on its zero, one or two free receivers. Distinct centers and transverse marked meetings suffice for a rational extension. Two equal limiting lines in the five-support paired control fail this test and extend by Theorem 1.

Proposition 3 gives an unbounded family of realizable three-connected bipartite carriers. Every face of every generic realization omits at least one support from each seven-support module, even if the line at infinity is included. Each module uses all three pairings of four free receivers. This prevents a general algorithm from requiring a face incident to all but one support. [Goodman, Pollack, Wenger and Zamfirescu](https://doi.org/10.1007/BF01212978)

The exact replay checks 26,096 point–segment incidences and nonincidences. Lean checks the scalar ray test and the alternating partition cases. The general recognition complexity remains open. [Dobler et al., §7](https://arxiv.org/html/2411.13985v4#S7)

Theorem 4 uses a polynomial-time sign test on the fixed receivers. It allows branching private constraints and repeated pinned corners. No constrained support can link a group to itself, and two supports meeting at a marked contact must have distinct other groups. Each receiver has at most four arcs. Coupled receivers form paths and cycles. The replay verifies 4,095 point–segment pairs in seven drawings, including a drawable boundary case where the sign test rejects two opposite assignments.

Theorem 5 gives polynomial-time recognition when no constrained support has both occurrences in the same block group after discarding the free supports. It allows free supports of degree four and arbitrary branching and parallel bundles. The only obstructions in the class are isolated odd cycle squares with their two cycle colors prescribed. An affirmative instance extends every generic fixed drawing of the free supports. Lean verifies 545 local height certificates and the scalar crossing formula. The replays include three- and four-port returns to one unrestricted line on 28 and 32 private supports.

Theorem 6 extends the same complete classification to carriers with any number of folded supports, as long as each folded support has three contacts. Two folds on the same block path may be interleaved. The extension also resolves comparisons at both ends of a shared bundle. Eleven rational controls check 10,158 point–segment pairs, including an exact return to a folded receiver after deleting a two-color part. Lean checks the scalar crossing formulas.

Theorem 7 gives an exact localization test with prescribed receiver orders. It uses the linear cone of compatible perturbations at each scale. For a four-contact folded receiver, one explicit affine placement gives a lower bound of 2/11 on the required projected displacement, while the same marked hypergraph has an ordinary rational drawing. Lean checks the terminal row certificate.

Theorems 8 and 9 give the exact obstruction to placing four ordered ports along one limiting guide, and a reduction for a single four-contact fold in a private cycle after excluding ordinary double-color bundle cores. In the obstructed case the part is attached by at most two true contacts. It consists of two disjoint near paths, one far spanning path or cycle, and the folded line. The comparisons cover 4,765 far graphs, and the full geometries check 2,462 literal incidences and nonincidences.

Corollary 10 completes recognition for the single four-contact cycle-fold case of Theorem 9 by reusing the full far-cycle and far-path classifications. The later blue-end shortening supplies the previously bounded far-path case. [Shared Subdivisions](../shared-subdivision/paper.pdf)

Theorem 11 resolves a single four-contact fold on a private path, including coincident outer limits. Corollary 12 gives polynomial-time recognition for every carrier with at most one folded support. The algorithm uses the maximal double-color deletion, then distinguishes an unfolded, cubic, cyclic or path remainder. Five rational controls check 1,991 point–segment pairs.

Theorem 13 treats two four-contact folds whose occurrences alternate on one private cycle. Different far directions give a common placement around the intersection of the folded lines. With a common far direction, two separated cuts give an exact localization test by connectivity of opposite gaps. Proposition 14 rules out connected singleton cases with incompatible intercept signs in every original drawing. A rational bridge example satisfies the original incidences even though both local choices fail. The replay checks nine drawings, 3,249 point–segment pairs and 320 scalar order cases. [DoubleFoldSigns.lean](DoubleFoldSigns.lean) verifies affine extrapolation and propagation of intercept signs along far edges.

## Reproduce

Run from the repository root.

~~~sh
dir=research/rank-four-segment-orders/fixed-free-layouts
python3 -B "$dir/replay.py" > /tmp/rank-four-fixed-free.json
cmp "$dir/results.json" /tmp/rank-four-fixed-free.json
python3 -B "$dir/receiver-directions.py" > /tmp/rank-four-receiver-directions.json
cmp "$dir/receiver-directions-results.json" /tmp/rank-four-receiver-directions.json
python3 -B "$dir/corner-certificates.py"
python3 -B "$dir/corner-certificates.py" --lean-data > /tmp/rank-four-corner-data.lean
sed -n '/^private def packedCertificates /p' "$dir/CornerCertificates.lean" | cmp /tmp/rank-four-corner-data.lean -
python3 -B "$dir/unfolded-fixed-free.py" > /tmp/rank-four-unfolded.json
cmp "$dir/unfolded-fixed-free-results.json" /tmp/rank-four-unfolded.json
python3 -B "$dir/collinear-ports-replay.py" > /tmp/rank-four-collinear-ports.json
cmp "$dir/collinear-ports-results.json" /tmp/rank-four-collinear-ports.json
python3 -B "$dir/cubic-folds-replay.py" > /tmp/rank-four-cubic-folds.json
cmp "$dir/cubic-folds-results.json" /tmp/rank-four-cubic-folds.json
python3 -B "$dir/one-fold-replay.py" > /tmp/rank-four-one-fold.json
cmp "$dir/one-fold-results.json" /tmp/rank-four-one-fold.json
python3 -B "$dir/signed-localization.py" > /tmp/rank-four-signed-localization.json
cmp "$dir/signed-localization-results.json" /tmp/rank-four-signed-localization.json
python3 -B "$dir/common-guide-core.py" > /tmp/rank-four-common-guide-core.json
cmp "$dir/common-guide-core-results.json" /tmp/rank-four-common-guide-core.json
python3 -B "$dir/quartic-cycle-fold-replay.py" > /tmp/rank-four-quartic-cycle-fold.json
cmp "$dir/quartic-cycle-fold-results.json" /tmp/rank-four-quartic-cycle-fold.json
python3 -B "$dir/quartic-path-fold-replay.py" > /tmp/rank-four-quartic-path-fold.json
cmp "$dir/quartic-path-fold-results.json" /tmp/rank-four-quartic-path-fold.json
python3 -B "$dir/alternating-folds-replay.py" > /tmp/rank-four-alternating-folds.json
cmp "$dir/alternating-folds-results.json" /tmp/rank-four-alternating-folds.json
lake env lean -DwarningAsError=true "$dir/DoubleFoldSigns.lean"
lake env lean -DwarningAsError=true "$dir/SignedLocalization.lean"
lake env lean -DwarningAsError=true "$dir/CornerCertificates.lean"
lake env lean -DwarningAsError=true "$dir/FixedFreeLayouts.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

The exact routines are `insert_matching(profile, background)` and `insert_transverse(profile, free)` in the replay. A profile maps each support to its neighbor blocks. A fixed line is an affine coefficient triple \((a,b,c)\) for \(ax+by+c=0\).

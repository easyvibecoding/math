# Common affine charts for split segment orders

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf)

Theorem 1 tests all affine charts of a fixed rational projective carrier in polynomial time. A forbidden within-block arc gives an equal-sign condition after orienting its endpoint lifts. Proposition 2 gives an equivalent Boolean test whose clauses involve at most four arc components.

Proposition 3 gives a fixed projective arrangement whose forbidden arcs form disjoint paths. Three coherently oriented marks sum to zero, ruling out every chart. A different drawing of the same abstract carrier gives 31 points and 18 segments, with all 558 literal incidences and nonincidences checked.

Theorems 4 and 5 work with the abstract carrier, with its marked neighbors and their prescribed blocks. A parity contradiction rules out every drawing. Adding the three-term determinant sign conditions gives an exact test through eight supports. For the six-support octahedral carrier, the replay checks 595 prescriptions with rational realizations, 116 parity contradictions, and 18 additional three-term contradictions across its 729 split prescriptions. The rational set is reconstructed from 31 witnesses and checked against all 292,864 sweep sequences.

Theorem 6 covers every compatible profile of the unique nonstretchable simple nine-pseudoline type, for all nine infinity choices. The replay uses 366 known-stretchable sign repairs and 111 exact rational layouts with 55,200 point–segment checks. A second coverage encoding has nine archived LRAT proofs checked by Lean. Proposition 7 gives a realizable profile for which two nonstretchable sign tables form a closed component under compatible single-triple flips.

Lean verifies the scalar arc criterion, zero-sum contradiction, determinant comparison identity and three-term polynomial identity. Python replays the certificates and finite enumeration. The geometric reductions and the stretchability argument through eight supports are written proofs. General rank-four recognition remains open.

Pass `--carrier path.json` to `parity-replay.py` for a single carrier. Use a JSON array indexed by support. Each entry lists zero, one, or two blocks of neighboring support indices. Marked contacts must be reciprocal, the total marked degree is at most four, and each of two nonempty blocks has size at most two. The result is `nonrealizable` with a certificate, `realizable` through eight supports, or `sign_compatible` for a larger carrier that passes the test.



## Rotating projections

Theorem 8 requires an exact sequence of flips, one for each support, while the projection rotates through a half-turn. At its flip all marks on the support tie, and every other split still gives strict comparisons. The resulting graph test matches the known verdicts for all 243 complete five-support and 729 octahedral prescriptions. It rejects all 18 octahedral cases that pass determinant parity but fail the three-term test. A single static order always exists, even for an unrealizable carrier.

The six-support worked example passes the rotating projection test for one starting phase and flip order. An unmarked crossing closes a strict comparison cycle for those choices. The same profile has a rational realization in another order. Proposition 9 gives the exact pseudoline completion test behind the stronger comparison, with an adjacent-swap search for a specified starting order. A pseudoline completion still needs a straight-line realization.

The [new replay](projection-flip-replay.py) accepts `--profile path.json` and optionally `--slope-order 0 2 1 3 4 5` for the pseudoline test. [Lean](ProjectionFlips.lean) checks the scalar equalities and inequalities. The proofs of the necessary projection condition and the pseudoline completion are in the paper.

## Two parallel slices

Theorem 10 compresses the two height orders and the slope order to the labels observed in all three, after taking reachability in the comparison graphs. Corollary 11 proves that at least six shared labels are needed for a two-slice nonstretchability witness. The smallest complete pair-of-orders cases use exact strict linear elimination. The six-label example has a unit matching contradiction. A separate bounded search shows why grouping those comparisons on up to five two-block probes fails in the stated matching family. These results concern prescribed parallel slices and do not force the corresponding coordinates from hypergraph incidences.

## Direction inequalities on a prism

Theorem 12 gives a necessary and sufficient product inequality for the triangular prism at a prescribed slope order and phase. Proposition 13 reduces extension at its three fixed shared supports to a strict comparison of two adjacent slope gaps. Glue two prisms along those supports as in the paper. The forbidden chamber has a complete pseudoline wiring, but would demand both opposite inequalities between the same two slope gaps.

The actual nine-support carrier has a rational layout in a different chamber. Every one of the six direct matchings of its remaining singleton slots also has a rational layout, and none preserves the proposed forbidden wiring. The [prism replay](prism-direction-replay.py) verifies these controls and a nonconstant response as one slope passes the exact threshold. [Lean](ProjectionFlips.lean) checks the necessary product and gap inequalities from the elimination identities.

Proposition 14 covers the crossed replacements of two disjoint contacts in the frozen Ringel profile. The same 88 of 144 replacements preserve the old pseudoline orders in each of the two frozen tables. The archived rational eight-line layout allows 87 replacements, including 53 of those 88. With all lines free, every replacement has an exact rational layout. The [replay](ringel-crossed-replay.py) checks the 93,312 literal pairs and distinguishes fixed-layout failures from unrestricted feasibility.

## Reproduce

Run from the repository root.

```bash
dir=research/rank-four-segment-orders/projective-chart
python3 -B "$dir/replay.py" > /tmp/rank-four-projective-chart.json
cmp "$dir/results.json" /tmp/rank-four-projective-chart.json
python3 -B "$dir/parity-replay.py" > /tmp/rank-four-parity.json
cmp "$dir/parity-results.json" /tmp/rank-four-parity.json
python3 -B "$dir/projection-flip-replay.py" > /tmp/rank-four-projection-flips.json
cmp "$dir/projection-flip-results.json" /tmp/rank-four-projection-flips.json
python3 -B "$dir/two-slices-replay.py" > /tmp/rank-four-two-slices.json
cmp "$dir/two-slices-results.json" /tmp/rank-four-two-slices.json
python3 -B "$dir/prism-direction-replay.py" > /tmp/rank-four-prism-directions.json
cmp "$dir/prism-direction-results.json" /tmp/rank-four-prism-directions.json
python3 -B "$dir/ringel-crossed-replay.py" > /tmp/rank-four-ringel-crossed.json
cmp "$dir/ringel-crossed-results.json" /tmp/rank-four-ringel-crossed.json
run_dir=$(mktemp -d)
python3 -B "$dir/ringel-eight-replay.py" --dimacs-dir "$run_dir" > "$run_dir/eight.json"
cmp "$dir/ringel-eight-results.json" "$run_dir/eight.json"
for i in 0 1 2 3 4 5 6 7 8; do
  gzip -dc "$dir/ringel-proof/chart-$i.lrat.gz" > "$run_dir/chart-$i.lrat"
  lake env lean --run research/real-ks-ten-bases/evidence/CheckLRAT.lean     "$run_dir/chart-$i.cnf" "$run_dir/chart-$i.lrat"
done
lake env lean -DwarningAsError=true "$dir/ChartSigns.lean"
lake env lean -DwarningAsError=true "$dir/ParitySigns.lean"
lake env lean -DwarningAsError=true "$dir/ProjectionFlips.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

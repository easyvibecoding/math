# Independent PDF review

Final PDF SHA-256 `cd53e199a09eec2bdc5f8f37220db1325d37e1a698fd8afe8d420b301c56e130`.

The PDF-only review passed all five areas. It checked the quantified main theorem, grouping and compatible orders, weighted and reversible shortening, short four-parallel geometry, the three row relations and nearquartic corollary, and the low-cut counterexample. The reviewer found a missing justification that the two exterior neighbors in the locked triangle lie outside the shared set. Pages 7–8 of the final PDF use the invariant of three blue runs to exclude the alternative. The final low-cut proof cites the generic carrier reduction at the point of use.

The reviewer independently rebuilt 150 exact short-terminal controls, a lock sequence preserving three runs, a twelve-support example with matrix rank 21 and maximum deletion rank 19, and the ten-support low-cut obstruction. The 150 controls include 24 nongeneric initial line arrays, illustrating the need for the perturbation in the paper. No main construction or prior companion theorem is certified by these finite checks alone.

From the repository root run

~~~sh
dir=research/rank-four-segment-orders/laman-directions/two-closed-separation
out=$(mktemp)
python3 -B "$dir/pdf-review-controls.py" > "$out"
cmp "$dir/pdf-review-results.json" "$out"
~~~

## Two-private revision

Final PDF SHA-256 `be8963ba47a867f718aabe290a4e736f51b56c0180e3a3f8070a17c7e95c127e`.

The second PDF-only review passed Theorem 8. It verified that removing a locked run preserves an adjacent private repetition, proved the empty-cell versus full-table dichotomy, checked the two reference lines and deletion rank bounds, and audited the local perturbation in the full table. The final PDF clarifies the two places identified by the reviewer.

The independent scripts check 41,503 active 4-by-4 tables, an exact twelve-support empty-cell example with full rank 21 and deletion rank at most 19, and a seven-support determinant-sign refutation. The seven-support check independently reconstructs the three forced Grassmann–Plücker steps and the final contradiction from the stated blocks. The prior section records the earlier three-cycle revision.

~~~sh
dir=research/rank-four-segment-orders/laman-directions/two-closed-separation
out=$(mktemp -d)
python3 -B "$dir/pdf-review-two-private.py" > "$out/tables.txt"
cmp "$dir/pdf-review-two-private-results.txt" "$out/tables.txt"
python3 -B "$dir/pdf-review-seven-lines.py" > "$out/seven.txt"
cmp "$dir/pdf-review-seven-lines-results.txt" "$out/seven.txt"
~~~

## Nearquartic cut-bound correction

Final PDF SHA-256 `b5d6808f9a4fd62850feca96efb58f60e1ab2d6c4955b6060f034805cb6ff8ce`.

The PDF-only recheck passed Corollary 7 and its extension to Theorem 8. It verified that the cubic supports cannot be adjacent under the five-cut hypothesis, and that every five-cut separates them by degree parity. The independent test starts with K₅ and removes contact 01 from the occurrence cycles `012`, `034`, `1324`. It checks ten essential cuts, six of size five. The slope and intercept pairs at supports 0 through 4 are (6,16), (−4,−6), (0,8), (−11,2) and (−7,12). All 190 point–segment pairs pass after the removal.

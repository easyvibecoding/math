# Independent PDF review

Final PDF SHA-256 `62c1c0f09e6336cd335bf25721c9e876df5523d95c8d01aeb22fa241534cb106`.

The PDF-only review passed Theorem 1. It checked the generic-carrier scope, the reversible shortening, the terminal path decomposition and the comparisons for joining the finite frames. It independently enumerated the 120 terminal cases and checked the three determinant-sign refutations at four shared supports. It also verified the affirmative octahedral base, all four choices of frame orientation for the 22 five-support bases and the four relative endpoint matchings of the tight six-support case. Two additional rational controls test eight and ten shared supports with different endpoint assignments.

The final readback checked the convention on cyclic relabeling and the statement that shortening is used with reinsertion. The independent scripts below reproduce the sign decisions, terminal enumeration and literal incidence controls. The independent review and the author replay check finite evidence. The unbounded decomposition and reinsertion are written proofs.

~~~sh
d=research/rank-four-segment-orders/laman-directions/single-private-pair/pdf-review
out=$(mktemp)
for name in signs terminal control; do python3 -B "$d/$name.py"; done > "$out"
cmp "$d/results.txt" "$out"
~~~

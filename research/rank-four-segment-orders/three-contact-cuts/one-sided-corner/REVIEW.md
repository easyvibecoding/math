# Independent PDF review

Final PDF SHA-256 `401a8cbc665fac7943d53bcc9276f147c9ae2a611b8d3a75509fa9c4da45cdc4`.

The PDF-only reviewer passed the chart, anchor and perturbation arguments. The revision clarifies that Corollary 2 uses two actual cut-port blocks at endpoints of different paths. It also places isolated source supports without marks or ports after the projectivity.

Two independent exact drawings pass 1,024 point–segment checks. They cover zero and nonzero anchor movement, a coincident support across the cut and an existing marked corner. A separate algebraic control sends an unmarked isolated source line to infinity, demonstrating why the revision handles it separately.

The independent script uses only the Python standard library. From the repository root run

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/one-sided-corner
out=$(mktemp)
python3 -B "$dir/pdf-review-controls.py" > "$out"
cmp "$dir/pdf-review-results.txt" "$out"
~~~

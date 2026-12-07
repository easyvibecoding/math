# Independent PDF review

Final PDF SHA-256 `75813aeab09aa5455e4ea3c1e2ee37ac4468ae353ae2a84979e784c6af252a02`.

The PDF-only audit passed Theorems 1–2 and Corollary 3. It checked the generic carrier reduction, all cited hypotheses, the graph decision procedure, the shift count and tie geometry, every shortening shortcut and the residual matchings. It checked that the free-support switch changes two occurrence cycles to one or three and that the nearquartic corollary only restricts a positive completion.

The independent script verifies 2,576 literal point–segment pairs on five rational layouts, including two reconstructions separate from the author replay. It enumerates the residual pole matchings and independently forces three determinant sign relations from 28 comparisons in the seven-support obstruction. The resulting contradiction has common label 6 and other labels 0, 1, 2 and 5.

The final readback verified the precise Theorem 2 scope, the one-tap-per-link condition and the component-size subset-sum test. The decision theorem is a written proof.

~~~sh
d=research/rank-four-segment-orders/laman-directions/low-private-trail
out=$(mktemp)
python3 -B "$d/pdf-review-controls.py" > "$out"
cmp "$d/pdf-review-results.txt" "$out"
~~~

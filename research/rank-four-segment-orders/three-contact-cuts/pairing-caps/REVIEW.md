# Independent verification

## Version 2 bibliography review

An independent PDF-only review passed the 11-page revision. PDF SHA-256 `13fd36c157474b775494b414374e64506b1a1c95c447710f02d1f74f0fa16d36`. The body, citation numbers, and AI statement match v1. Each of the 13 references has an absolute HTTPS link annotation. Reference 10 separates the journal DOI from the Queen Mary author manuscript. Page 11 fits within the original page layout. [Reviewed PDF on Zenodo](https://doi.org/10.5281/zenodo.24961301)

## Version 1 proof and implementation review

Version 1 PDF SHA-256 `84fefa2b1b8ee0d4ed6ba42e6265e2242db6a81cdfe95ea50895ca506bb07cce`.

The fresh GPT-6.2 Astra review passed the general recognition theorem in the PDF-only audit. It checked the original incidence model, the passage to generic supporting lines, the repeated-receiver gluing and its positive projective denominators, the claw triangle and its switch, and the sparse-shore recursion. The final readback verified the enlarged cycle-square proof for the two repeated-support cases and the resulting triangle-switch coverage. This review used the PDF and the cited results.

A separate independent exact checker passed all 81 four-support profiles and 243 wheel profiles, including the 528 and 1,698 rational port placements and their sufficient type coverage. It reconstructs the type by a convex hull calculation, checks strict local block separations, and rejects missing profiles, missing witnesses, altered types and parallel supports. A second independent checker verifies the distant type coverage, including 804 repeated-receiver cases, 11,520 opposite frames for nonmutual four-support profiles, and the eight wheel automorphisms used to extend the witnessed spectra.

~~~sh
d=research/rank-four-segment-orders/three-contact-cuts/pairing-caps
out=$(mktemp)
python3 -B "$d/pdf-review/check_ports.py" "$d/port-certificates.json" --negative-controls > "$out"
cmp "$d/pdf-review/port-results.json" "$out"
python3 -B "$d/pdf-review/check_ray_coverage.py" "$d/port-certificates.json" > "$out"
cmp "$d/pdf-review/ray-results.json" "$out"
~~~

The decision replay checks all 1,944 fixed small profiles both before and after relabeling. Its 19 CLI cases exercise the hypergraph input, a path of 1,100 segments, local rejections, cut reduction, and high-cut decisions. Lean 4 checks elementary parity and denominator statements. The written proof and exact finite tables establish the unrestricted recognition theorem.

The separate GPT-6.2 Astra implementation audit found a call-stack failure on a valid 1,100-segment path. The explicit worklist and degree-two batch peel resolved it. The follow-up audit rechecked the path, 458 exact integer drawing inputs, 150 local contradictions, 1,944 small profiles against the determinant sign oracle, 5,040 relabelings of the seven-support obstruction, and 124 small-cut controls. The PDF-only and runtime reviews are independent checks of different parts of the result.

~~~sh
d=research/rank-four-segment-orders/three-contact-cuts/pairing-caps/implementation-review
out=$(mktemp -d)
for check in integer_inputs small_decisions cut_decisions; do
  python3 -B "$d/check_$check.py" > "$out/$check.txt"
  cmp "$d/$check.txt" "$out/$check.txt" || exit 1
done
~~~

## GPT-6.2 Astra xHigh re-review

A fresh `gpt-6.2-astra` reviewer at `xhigh` read all 11 pages of the PDF
identified above and checked the cited companion proofs. The main recognition
theorem and its decision-time bound passed the review. The review also
confirmed rational representability of affirmative inputs. The bit length of
the coordinates is outside the theorem's bound.

The review identified two corrections in the cited manuscripts.

- In Theorem 33, smoothing an `X` preserves the presence of an `S`. The count
  of `N` has invariant parity in a word with no `S`. For example,
  `XSNNNNNN` becomes `SNNNNNX` and the count drops from six to five. Thus the
  disjunction in Theorem 33 and the no-`S` case used by Corollary 34 both hold.
  [Revised cycle-square proof](../../single-block-cycle/paper.pdf#page=33)
- In Theorem 2, an even near/far square has two far cycles. The even
  case now cites the explicit rational layout in Theorem 5 of the
  two-separator manuscript. The appeal to Theorem 2 in Corollary 13
  concerns an odd smoothed square.
  [Revised subdivision proof](../../shared-subdivision/paper.pdf#page=3)
  [Rational layout](../../two-separator/paper.pdf#page=6)

The reviewer independently regenerated rational layouts and sign
refutations for the four- and five-support port tables, the small quartic
and nearquartic profiles, the six-support switch and corner tables, and
the seven-support exception and deletion cases. The repository's separate
point-incidence, ray, command-line and Lean checks also passed.
The follow-up replay regenerated the larger port-kernel results and all
9,825 shared-subdivision inverse-expansion checks. Lean accepted all
32 archived terminal LRAT proofs against the regenerated formulas.
Both corrected companion PDFs were rebuilt from their registered sources
and checked against the installed PDFs.

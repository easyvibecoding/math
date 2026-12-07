# Rank-four integration and acceptance

English · [繁體中文](README.zh-TW.md) · [Workflow](../../integration-workflow/README.md) · [Measured replay](REPLAY.md)

This example locks the published proof snapshot `9d76e0d`. Its reviewed paper PDF, recognizer and port certificates are byte-for-byte those of the final local review at `917ce9c`. It changes neither the theorem nor the decision program. The claim is [Theorem 1 of the final PDF](../three-contact-cuts/pairing-caps/paper.pdf): deterministic polynomial-time recognition of exact non-strict segment incidence for hypergraphs of rank at most four and point degree at most two. Points and closed segments are individually distinct; crossings and overlaps are allowed. Affirmative inputs have rational layouts. The polynomial bound is for recognition, not the bit length of output coordinates. The CLI returns a decision.

[Candidate manifest](manifest.json) records ten dependencies and five handoffs. The [reviewed lock](claim-lock.json) pins the statement, direct graph, baseline artifacts and expected replays.

| Handoff | What the next stage can use |
| --- | --- |
| Model | [Line-order reduction](../paper.tex), Theorem `thm:reduction`, is an equivalence including the generic perturbation and lift. The exact original incidence problem is not replaced by split planarity or fixed lines. |
| Sparse / dense | [Rigidity clusters](../laman-directions/rigidity-clusters/paper.tex) glue induced profiles. [Subquartic circuits and sparsity](../laman-directions/circuit-construction/paper.tex) settle sparse shores. The remaining dense carriers are quartic or have two cubic supports. |
| High cuts | [Essential-six classification](../laman-directions/low-private-trail/paper.tex), one-contact deletion and its nearquartic corollary use the essential-cut assumptions. Do not infer general feasibility from a particular successful completion. |
| Low cuts | [Cut factorization](../three-contact-cuts/paper.tex) and the [final paper](../three-contact-cuts/pairing-caps/paper.tex) supply peeling, small cuts and four-contact gluing. Rational port placements cover four- and five-support cases; they are not the unbounded gluing proof. |
| Assembly | The final paper combines all branches. Recursion is on disjoint shores or a smaller carrier, and each cut search and terminal decision is polynomial. `PairingCaps.lean` checks local cut parity and denominator positivity, not the full classification or runtime theorem. |

## Run from the repository root

~~~sh
case_dir=research/rank-four-segment-orders/integration
caps=research/rank-four-segment-orders/three-contact-cuts/pairing-caps
python3 -B scripts/check-research-integration.py "$case_dir/manifest.json"
python3 -B scripts/check-research-integration.py "$case_dir/manifest.json" --full
python3 -B scripts/test-research-integration.py

python3 -B "$caps/recognize.py" "$case_dir/fixtures/four-cut-positive.json"
python3 -B "$caps/recognize.py" "$case_dir/fixtures/seven-lines-negative.json"
~~~

Both fixtures use the original `vertex_count`/`edges` input, not `--carrier`. The positive fixture is the repeated-receiver `cut_four_repeated` control encoded by the existing `recognition_replay.py`. The negative fixture uses the same encoder on the archived [seven-support profile](../laman-directions/low-private-trail/results.json), yielding 28 points and 14 rank-four segments. The 28 comparison equations over GF(2) are consistent. The [independent sign replay](../laman-directions/two-closed-separation/pdf-review-seven-lines.py) verifies three forced Grassmann–Plücker steps and a contradiction for a generic layout. By the model equivalence this also refutes free redraw in the original model. It is not an unspecified failed search or a fixed-coordinate obstruction.

The full gate reuses the existing Python acceptance suite, including the exact decisions, port certificates, independent ray checks and independent program reviews. The [original reproduction guide](../three-contact-cuts/pairing-caps/README.md) remains the entry for Lean and PDF rebuilds. See [REPLAY.md](REPLAY.md) for the measured machine, timings and the commands used for those checks and the companion certificates.

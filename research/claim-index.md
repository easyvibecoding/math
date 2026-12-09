# Claim index

[Width-Two ReLU v2](width-two-relu/README.md), [the combined narrow ReLU paper](narrow-relu-verification/README.md), and [representation quantization](representation-quantization/README.md) use stable IDs in their English README files. The [index](claim-index.json) gives the statement, source, evidence, direct dependencies between indexed claims, and replay commands.

- `lean` links to [explicit Lean signatures](ClaimContracts.lean) and the exported theorems that satisfy them.
- `lean-and-exact` adds exact finite replays for the indexed formal claims.
- `paper` links to a numbered manuscript theorem and finite exact replays. The complexity proofs and associated bit bounds are in the manuscript.
- `empirical` links to named values in the saved results and a numerical audit. Re-encoding Tiny BERT is a separate [experiment replay](representation-quantization/README.md#reproduce).

## Run the checks

From the repository root, use the pinned Lean toolchain and Python 3.10 or later.

```sh
lake build WidthTwoReLU CollisionFloor SyntheticAxis
python3 -B scripts/check-claim-index.py
python3 -B scripts/test-claim-index.py
```

The repository Lean job builds the registered libraries and audits their axiom dependencies through [ProofAudit](ProofAudit.lean) before running the two Python commands. The index checker verifies that every pilot README marker has a matching entry and scope, dependencies refer to indexed claims and have no cycles, Lean exports the expected claim ID and theorem pairs, and recorded observations agree with their JSON paths. Lean also checks the selected cross-module proof reference from the synthetic threshold to the first-exit lemma, following local proof helpers. The Python checker matches these references to the indexed edge and runs the six required evidence checks from the repository root. It checks that the cited TeX labels exist. Changes to the written statements, the choice of manuscript labels, and the manuscript and empirical dependencies still need source review.

To regenerate and independently check the rational examples without touching the saved certificate, run the following commands.

```sh
generated=$(mktemp)
python3 -B research/representation-quantization/synthetic_axis.py generate "$generated"
cmp "$generated" research/representation-quantization/synthetic-certificates.json
python3 -B research/representation-quantization/synthetic_axis.py check "$generated"
```

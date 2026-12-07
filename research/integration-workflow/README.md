# Multi-stage research integration

English · [繁體中文](README.zh-TW.md) · [Rank-four case](../rank-four-segment-orders/integration/README.md)

Use this workflow when written lemmas, finite cases and a decision program are developed in separate stages. The gate records which reviewed version was assembled and reruns that version's evidence. It complements the [claim index](../claim-index.md); it does not change the index's pilot or replace proof review.

From the repository root, run:

~~~sh
case_dir=research/rank-four-segment-orders/integration
python3 -B scripts/check-research-integration.py "$case_dir/manifest.json"
python3 -B scripts/check-research-integration.py "$case_dir/manifest.json" --full
python3 -B scripts/test-research-integration.py
~~~

| Step | What to hand off | What the gate checks |
| --- | --- | --- |
| Lock the question | Reviewed `claim-lock.json` with a full Git commit ID, theorem source and label, and explicit limits | The candidate repeats the pinned theorem and limits. The checker reads the theorem environment after the label, normalizing whitespace only. |
| Inventory dependencies | Direct lemma prerequisites, handoff statement, and labeled evidence with a coverage note | Every required lemma and edge is present; sources exist at the baseline and the proof graph is acyclic. |
| Hand off a stage | A revision and the exact sets it takes and gives | Cross-stage inputs match the graph and have already been delivered. Each lemma is delivered once. |
| Assemble | The locked claim ID and the direct inputs used in the final assembly | The inputs match the lock, and every delivered lemma is reachable from the assembly. |
| Accept the same version | The PDF and review, decision program, exact evidence and the required replay commands | Pinned bytes match the baseline before and after replay. The review names the PDF's SHA-256. All selected commands succeed and match their expected output. |

## Reuse

Copy the [example manifest](../rank-four-segment-orders/integration/manifest.json) and [its lock](../rank-four-segment-orders/integration/claim-lock.json), then:

1. Choose the reviewed commit and pin the files or directories that supply the proof and evidence. The commit must be available locally; the command never fetches it. New test inputs not yet in the baseline can be pinned by SHA-256 under `fixtures`.
2. Put the final statement in a labeled TeX theorem, lemma, proposition or corollary. For this interface the label must immediately follow the opening environment, with an optional title before it. Use the review convention `Final PDF SHA-256` followed by a backtick-delimited digest. Treat the lock as the reviewed control, not as an automatically updated copy of the candidate. A changed claim, graph, or artifact revision needs a newly reviewed lock.
3. Describe each direct prerequisite and what the next stage may assume. The evidence kinds are `paper`, `lean-local`, `exact`, `implementation` and `review`. A finite check or local Lean lemma is not a substitute for the written source of a general lemma.
4. List the pinned Python entry points in the lock. Arguments are literal flags or pinned input files. The checker uses argv, not a shell, and compares stdout to either an exact reference file or a JSON value. Use `core` for entry-point controls and `full` for heavier optional replays. An explicit `--lock PATH` overrides the sibling lock when comparing candidate manifests.

An accepted run prints a JSON receipt containing the baseline, manifest and lock hashes, PDF and program hashes, and replay timings. Validation failures return nonzero. The receipt is a provenance and replay check, not a mathematical proof checker or a sandbox for untrusted programs. New compilation or theorem-prover commands remain at the topic's existing verification entry points.

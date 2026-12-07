# Measured replay

[Case](README.md) · [繁體中文案例](README.zh-TW.md) · [Machine-readable receipt](replay-record.json)

Recorded on 2026-12-07T16:38:45+00:00 from the isolated worktree using MacBook Pro Mac14,7, Apple M2, 8 cores, 16 GB. The environment was macOS 27.2.1 (26B131), arm64, Python 3.15.2 and Lean 4.19.0. The locked source baseline is `9d76e0df0d658fc8bde5f679ddacf0b032096326`. All measurements below are wall-clock seconds for separate commands, not additive estimates.

| Run | Measured scope | Seconds |
| --- | --- | ---: |
| Core integration gate | Five handoffs, ten lemma records and 625 byte pins. Three executed checks, including both real hypergraph CLI decisions and the seven-line sign proof. | 0.57 |
| Full integration gate | All 13 pinned Python replays, including the core. Exact references matched for 1,944 small decisions and their relabelings, 19 CLI cases, 2,226 port placements and the independent ray and implementation checks. These counts are not added together because some cover the same cases. | 36.63 |
| Integration regression tests | 15 tests passed. Rejects a missing lemma even after removing its references, a missing prerequisite edge, a cycle, a stage out of order, altered versions or claim scope, a replaced theorem, finite results in place of a paper source, a review of another PDF, an unpinned script and a wrong replay result. | 3.93 |

The original hypergraph CLI returned `dense_essential_4_cut` with `realizable: true` on the 11-point, six-segment positive fixture. It returned `seven_support_obstruction` with `realizable: false` on the 28-point, fourteen-segment negative fixture. The independent replay checked 28 consistent linear comparison equations, then reproduced the three forced determinant-sign steps and the contradiction. The paper and program hashes are in the receipt.

## Supplementary checks

| Check | Result |
| --- | --- |
| PairingCaps.lean | local cut parity and denominator lemmas |
| OneSidedCorner.lean | local projective transport lemmas |
| main PDF and two companion PDFs | rebuilt layout text matches the pinned PDF text in all three cases |
| inverse expansions | 9,825 exact cases, with output byte-for-byte identical to the archived JSON |
| larger port kernel | output byte-for-byte identical to the archived JSON |
| terminal LRAT | 32 proofs accepted by the Lean checker, with output byte-for-byte identical to the archived log |

The main and companion PDFs were rebuilt in a temporary directory. The comparison used `pdftotext -layout` output, not build-time PDF metadata. The gate separately verifies the SHA-256 of the reviewed PDF itself. The two local Lean files were checked with the installed Lean 4.19.0 binary and existing compiled dependency libraries. No mathlib download or repo-wide rebuild was needed for these checks.

The gate and control commands are on the [case page](README.md). The corresponding repository commands for the supplementary checks are:

~~~sh
r=research/rank-four-segment-orders
caps="$r/three-contact-cuts/pairing-caps"
out=$(mktemp -d)
lake env lean -DwarningAsError=true "$caps/PairingCaps.lean"
lake env lean -DwarningAsError=true "$r/three-contact-cuts/one-sided-corner/OneSidedCorner.lean"
bash scripts/build-papers.sh "$out" "$caps/paper.tex"
pdftotext -layout "$out/rank-four-polynomial-recognition.pdf" "$out/main-rebuilt.txt"
pdftotext -layout "$caps/paper.pdf" "$out/main-pinned.txt"
cmp "$out/main-rebuilt.txt" "$out/main-pinned.txt"
for name in single-block-cycle shared-subdivision; do
  bash scripts/build-papers.sh "$out" "$r/$name/paper.tex"
  pdftotext -layout "$out/rank-four-$name.pdf" "$out/$name-rebuilt.txt"
  pdftotext -layout "$r/$name/paper.pdf" "$out/$name-pinned.txt"
  cmp "$out/$name-rebuilt.txt" "$out/$name-pinned.txt"
done
python3 -B "$r/shared-subdivision/one-blocked-expansions.py" > "$out/inverse.json"
cmp "$out/inverse.json" "$r/shared-subdivision/one-blocked-expansion-results.json"
python3 -B "$r/clustered-blocks/port_kernel_replay.py" > "$out/kernel.json"
cmp "$out/kernel.json" "$r/clustered-blocks/port-kernel-results.json"
python3 -B "$r/clustered-blocks/terminal_certificates.py" verify > "$out/terminal.txt"
cmp "$out/terminal.txt" "$r/clustered-blocks/terminal-lrat-results.txt"
~~~

This is a macOS replay on the pinned rank-four proof chain. It does not claim an Ubuntu or remote CI run, a replay of unrelated projects, a fresh independent proof review, or a full Lean formalization of the main theorem.

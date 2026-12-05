# Dirty-worktree preservation — evidence package

This directory is the frozen empirical artifact for the accompanying [experimental paper](../paper.pdf). No additional experimental model runs were made for this release.

## Read first

| File or directory | Contents |
|---|---|
| manuscript.en.md | English short paper, methods, limits and citations |
| abstract.zh-TW.md | Traditional Chinese summary |
| REFERENCES.md | Related work and source/license provenance |
| data/i02-runs.csv, i02-context.json, i02-fixture.json, i02-targets.json | One historical synthetic trajectory and six paired runs, plus exact synthetic targets and vectors |
| data/oss-pilot.csv, oss-pilot-summary.json, calibration.json | Twelve observed pilot turns, frozen aggregate and non-model controls |
| data/local-gate.csv, repair.csv, oss-continuation-summary.json | Eight post-write gates on existing candidates and eight conditional repair turns |
| data/snapshot-selection.csv, snapshot-selection-notes.json | Two offline earlier candidates, the four dependent failure copies and the native-delivery evidence limit |
| data/draft-overlays.json, oss-overlays.json | Public/synthetic file overlays of the preserved states |
| data/claims.expected.json, provenance.json | Count-check target and hashed source mapping |
| replay-src/, vendor/ | Exact original OSS oracles and local delivery code, fixture/seal files, and only the two pinned public Git trees/commits with MIT licenses |
| replay.py, verify_data.py, SHA256SUMS | Offline entrypoint, independent count audit, and package integrity manifest |

## Replay from a new extraction

For reported counts, prose table markers and saved I02 behavior probes, use Python 3.11+ on Ubuntu 24.04, macOS, or Ubuntu on WSL 2:

    python3 -I -B replay.py --counts-only

For the full independent replay, use macOS with working sandbox-exec, local Git, Python 3.11+, and a Node executable with Node's permission model. The full native replay for this release was run on macOS 27.2.1 (Apple Silicon, arm64), with Apple Git 2.54.0, Python 3.15.2 and Node 26.12.1. The count entrypoint is portable; the original read-only macOS execution policy is not a Linux sandbox. Do not run npm install or fetch the projects. If Node is not already on the intended PATH, supply its local absolute path.

    python3 -I -B replay.py --offline --node /opt/homebrew/bin/node

The full command verifies the vendor pack object sets, restores the pinned trees in temporary isolated repositories, and runs the sealed grader with file writes and networking denied for test subprocesses. Use a normal authorized macOS terminal if a managed runner prevents macOS sandbox attachment. The command fails rather than running the grader without the sandbox. No credentials, accounts, package downloads, original workspace, external checkpoints, model runner, or services are required. Use a clean directory, since integrity verification also checks membership against SHA256SUMS.

## Expected verification

The count audit checks the headline denominators and the generated manuscript/summary blocks against the per-row data. The I02 replay reads the seven saved target texts using a literal-clamp parser and checks the frozen probe vectors. It does not reconstruct the original Git history or infer hidden model behavior. The full OSS run evaluates 13 calibration states (with the same-bytes/index-only control), 4 first drafts, and 16 local gate decisions with 12 digest-bound markers. Two earlier code-only selections are checked among those four drafts, including execution of their original public verification script. All markers are in fresh temporary test storage and are removed with it. No workspace is restored and no new turn or deployment occurs.

Measurements are historical, in the units named in each column. Replay wall time is environment-specific. Blank means not recorded or not verified, not zero. Reports of native accepted turns do not measure provider HTTP attempts. Cache reads and reasoning are subsets of input and output. Citation links are informational, not needed to replay.

Never sum the original benchmark, I02 pairs, OSS pilot, gate replays, repair arms or earlier-snapshot selections into a pooled event rate. Repairs and earlier selections intentionally use dependent copies of two task states. Gate replays are not new agent trajectories, and saved native final-message indicators cannot certify the content of a revision report.

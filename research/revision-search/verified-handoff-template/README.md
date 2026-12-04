# Verifiable Handoffs After an Interruption

English · [繁體中文](README.zh-TW.md)

A saved test result is useful only if it still describes the work being resumed. This runnable sample binds a test receipt to a task, decision version, selected Git snapshot, dependencies, and test environment. It also shows how an older operation can be confirmed through its original receipt after a newer operation has completed.

The experiment replays one public Flask maintenance task with two handoff formats. Across 12 restarts, both formats made the same decisions. Eight restarts reran the upstream test. In four of those, replacing one dependency with its parent-version contents invalidated the saved PASS and caused the actual test to fail. The 24 cross-version mock trials confirmed four historical receipts and left 20 unknown, with no new effects. Four additional mock controls covered a lost receipt and an unobservable receiver. [Experiment and raw results](REPORT.zh-TW.md)

## Reproduce

Use Git and CPython 3.12.8 with the exact Python dependency versions in the lock. Run these commands from this directory. They use a temporary Flask object store and output directory. [Version lock](workflow.lock.json)

```sh
work="$(mktemp -d)"
git init --bare "$work/flask.git"
git --git-dir="$work/flask.git" fetch --depth=2 https://github.com/pallets/flask.git 2c3160304278d323da8485057770926d1b582579
python3.12 -B demo29.py --git-dir "$work/flask.git" --out "$work/results"
python3.12 -B audit29.py --out "$work/results" --negative-controls
python3.12 -B -m unittest -v test_handoff29
```

If the two locked Flask commits are already available locally, run just the last three commands with that Git directory and a new results directory. The pinned Flask test is retrieved from Git. The saved pytest traces quote the upstream test under the accompanying Pallets BSD 3-Clause notice. [Flask fix](https://github.com/pallets/flask/commit/2c3160304278d323da8485057770926d1b582579) · [Flask license notice](FLASK-LICENSE.txt)

## What the checks cover

- **Real execution.** Git supplies the fixed snapshot. The upstream test runs in a temporary copy with writes removed from the snapshot. The diagnostic also checks where Python imported Flask.
- **Simulated receiver.** SQLite represents a local single-writer workflow with controlled receiver behavior. The sample's recovery rules assume persistent receipts and atomic binding of the operation ID to its effect for the permitted retry window. Integrations must obtain these guarantees from their receiver and a trustworthy version and dependency source.
- **Lean and review.** The Lean 4 files check abstract evidence erasure and lost-receipt results. The Python and SQLite behavior is checked by replay and audit. GPT-6.2 Astra independently rechecked the corrected historical-receipt path and cross-format audit. The review notes document the checks and the packaging changes. [Lean evidence model](proofs/HandoffBoundary.lean) · [Lean receipt model](proofs/Indistinguishable.lean) · [Review and file digests](REVIEW-FIX.zh-TW.md)

#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "Usage: bash scripts/reproduce.sh OUTPUT_DIRECTORY" >&2
  exit 2
fi

repo=$(cd "$(dirname "$0")/.." && pwd)
(
  cd "$repo"
  if ! lake exe cache get; then
    lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
  fi
  lake build
  lake env lean -DwarningAsError=true research/ProofAudit.lean
)
bash "$repo/scripts/check-native.sh"
python3 -B "$repo/research/neural-circuits/verify_neural_interventions.py" | diff -u "$repo/research/neural-circuits/verification.json" -
python3 -B "$repo/research/neural-circuits/verify_shared_interventions.py" | diff -u "$repo/research/neural-circuits/shared-verification.json" -
python3 -B "$repo/research/neural-circuits/verify_silent_queries.py" | diff -u "$repo/research/neural-circuits/silent-query-verification.json" -
bash "$repo/scripts/check-sudoku.sh"
bash "$repo/scripts/build-papers.sh" "$1"

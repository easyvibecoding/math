#!/usr/bin/env bash
set -euo pipefail

repo=$(cd "$(dirname "$0")/.." && pwd)
cd "$repo/research/sudoku-girth"
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT

check_report() {
  local module=$1 expected=$2
  echo "Reproducing $expected"
  python3 -B -m "research.$module" > "$work/report.json"
  diff -u "research/$expected" "$work/report.json"
}

check_report verify_three_candidates three_candidate_verification.json
check_report verify_local_consistency local_consistency_verification.json
check_report verify_candidate_excess candidate-excess-verification.json
check_report verify_sharp_girth sharp-girth-verification.json

#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 || "$1" != /* ]]; then
  printf '%s\n' 'Run from the math repository root with the absolute path of the artifact directory.' >&2
  exit 2
fi
artifact_dir="$1"
lake env lean -DwarningAsError=true "$artifact_dir/PerlesOrthogonality.lean"
python3 -B "$artifact_dir/verify.py" | diff -u "$artifact_dir/verification.json" -

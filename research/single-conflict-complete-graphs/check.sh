#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
check_dir=$(mktemp -d)
trap 'rm -rf "$check_dir"' EXIT
checker_path=../real-ks-ten-bases/evidence/CheckLRAT.lean
python3 -B - "$checker_path" <<'PYTHON'
import hashlib
from pathlib import Path
import sys
assert hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest() == "67e2da82c31ea81c33a0abb6dc3978fc4cb621910a7dcb9903d5eb7b6400d617"
PYTHON
cp "$checker_path" "$check_dir/CheckLRAT.lean"

python3 -B check_control.py
python3 -B k8/replay.py | diff -u k8/results.json -
printf '%s\n' 'K8 witness and adaptable lists verified.'
for case_name in two-binary binary-ternary; do
    python3 -B build_cnf.py "$case_name" > "$check_dir/input.cnf"
    gzip -dc "certificates/$case_name.lrat.gz" > "$check_dir/proof.lrat"
    printf '%s\n' "$case_name"
    "${LEAN:-lean}" -j 1 --run "$check_dir/CheckLRAT.lean" \
        "$check_dir/input.cnf" "$check_dir/proof.lrat"
done

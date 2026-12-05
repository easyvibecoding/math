#!/usr/bin/env bash
set -euo pipefail

repo=$(cd "$(dirname "$0")/.." && pwd)
cd "$repo"
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
cxx=${CXX:-c++}
cc=${CC:-cc}

python3 -B research/width-two-relu/check.py
python3 -B research/width-two-relu/check_discrete.py
python3 -B research/width-two-relu/check_polytope.py
python3 -B research/four-problem-screening-2026-12-02/max7_samples.py
collision=research/representation-collisions
python3 -B "$collision/certify.py" check "$collision/certificates.json"
python3 -B "$collision/certify.py" generate "$build/representation-collisions.json"
cmp "$collision/certificates.json" "$build/representation-collisions.json"
python3 -B "$collision/metrics.py" | diff -u "$collision/metrics.json" -
extensions=research/value-ranked-extensions-2026-12-03
python3 -B "$extensions/gram/verify.py" --check "$extensions/gram/verification.json"
python3 -B "$extensions/layernorm/check.py" --verify "$extensions/layernorm/certificate.json"
python3 -B "$extensions/compression/replay.py" | diff -u "$extensions/compression/results.json" -
python3 -B "$extensions/craig/check_reflection.py" | diff -u "$extensions/craig/reflection-results.json" -
python3 -B "$extensions/segments/check.py" research/rank-four-segment-orders/five_lines.py \
  --witnesses "$build/segment-orders-witnesses.json" | diff -u "$extensions/segments/results.json" -
cmp "$extensions/segments/six-line-witnesses.json" "$build/segment-orders-witnesses.json"
python3 -B research/qutrit-satisfiability/check.py > "$build/qutrit.json"
diff -u research/qutrit-satisfiability/results.json "$build/qutrit.json"
python3 -B research/degree-four-psd/check.py > "$build/degree-four-psd.json"
diff -u research/degree-four-psd/results.json "$build/degree-four-psd.json"
python3 -B research/real-ks-basis-bound/verify.py > "$build/real-ks.json"
diff -u research/real-ks-basis-bound/verification.json "$build/real-ks.json"
python3 -B research/real-ks-basis-bound/ten_bases.py > "$build/real-ks-ten-bases.json"
diff -u research/real-ks-basis-bound/ten-bases-counts.json "$build/real-ks-ten-bases.json"
python3 -B research/orthogonal-cycle-obstructions/verify.py > "$build/orthogonal-cycle-obstructions.json"
diff -u research/orthogonal-cycle-obstructions/verification.json "$build/orthogonal-cycle-obstructions.json"
python3 -B research/orthogonal-cycle-stability/verify.py > "$build/orthogonal-cycle-stability.json"
diff -u research/orthogonal-cycle-stability/verification.json "$build/orthogonal-cycle-stability.json"
python3 -B research/strict-segment-degree-eight/strict_segment_degree.py | diff -u research/strict-segment-degree-eight/expected.json -
python3 -B research/rank-four-segment-orders/five_lines.py | diff -u research/rank-four-segment-orders/five-lines.json -
python3 -B research/rank-four-segment-orders/verify_subcubic.py | diff -u research/rank-four-segment-orders/subcubic.json -
python3 -B research/width-three-relu-counting/fixed_alphabet.py | diff -u research/width-three-relu-counting/verification.json -
python3 -B research/rank-two-gram-approximation/gram_sp.py --self-test | diff -u research/rank-two-gram-approximation/verification.json -
python3 -B research/rank-two-gram-approximation/gap_replay.py | diff -u research/rank-two-gram-approximation/gap-verification.json -
python3 -B research/perles-orthogonality/verify.py | diff -u research/perles-orthogonality/verification.json -
python3 -B research/real-ks-ten-bases/verify.py | diff -u research/real-ks-ten-bases/verification.json -
python3 -B research/planar-orthogonal-elimination/verify.py --self-test

"$cc" -std=c17 -Wall -Wextra -Werror -fsyntax-only research/path-solve/patch_decisions.c

"$cxx" -std=c++20 -O3 -fPIC -shared research/revision-search/matcher.cpp -o "$build/literal.so"
python3 -B research/revision-search/benchmark.py --library "$build/literal.so"

"$cxx" -std=c++20 -O3 research/road-routing/route.cpp -o "$build/route"
"$build/route"

"$cxx" -std=c++20 -O3 research/window-joins/join.cpp -o "$build/join"
"$build/join"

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
python3 -B research/qutrit-satisfiability/check.py > "$build/qutrit.json"
diff -u research/qutrit-satisfiability/results.json "$build/qutrit.json"
python3 -B research/degree-four-psd/check.py > "$build/degree-four-psd.json"
diff -u research/degree-four-psd/results.json "$build/degree-four-psd.json"

"$cc" -std=c17 -Wall -Wextra -Werror -fsyntax-only research/path-solve/patch_decisions.c

"$cxx" -std=c++20 -O3 -fPIC -shared research/revision-search/matcher.cpp -o "$build/literal.so"
python3 -B research/revision-search/benchmark.py --library "$build/literal.so"

"$cxx" -std=c++20 -O3 research/road-routing/route.cpp -o "$build/route"
"$build/route"

"$cxx" -std=c++20 -O3 research/window-joins/join.cpp -o "$build/join"
"$build/join"

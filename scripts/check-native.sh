#!/usr/bin/env bash
set -euo pipefail

repo=$(cd "$(dirname "$0")/.." && pwd)
cd "$repo"
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
cxx=${CXX:-c++}

"$cxx" -std=c++20 -O3 -fPIC -shared research/revision-search/matcher.cpp -o "$build/literal.so"
python3 -B research/revision-search/benchmark.py --library "$build/literal.so"

"$cxx" -std=c++20 -O3 research/road-routing/route.cpp -o "$build/route"
"$build/route"

"$cxx" -std=c++20 -O3 research/window-joins/join.cpp -o "$build/join"
"$build/join"

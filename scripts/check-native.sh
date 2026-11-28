#!/usr/bin/env bash
set -euo pipefail

repo=$(cd "$(dirname "$0")/.." && pwd)
cd "$repo"
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
cxx=${CXX:-c++}

if [[ $(uname -s) == Darwin ]]; then
  "$cxx" -std=c++20 -O3 -dynamiclib research/revision-search/matcher.cpp -o "$build/literal.dylib"
  library="$build/literal.dylib"
else
  "$cxx" -std=c++20 -O3 -fPIC -shared research/revision-search/matcher.cpp -o "$build/literal.so"
  library="$build/literal.so"
fi
python3 -B research/revision-search/benchmark.py --library "$library"

"$cxx" -std=c++20 -O3 research/road-routing/route.cpp -o "$build/route"
"$build/route"

"$cxx" -std=c++20 -O3 research/window-joins/join.cpp -o "$build/join"
"$build/join"

#!/usr/bin/env bash
set -euo pipefail

usage() {
  echo "Usage: bash build-native.sh {scenario|review} LIBRARY_PREFIX OUTPUT_DIRECTORY" >&2
  echo "       bash build-native.sh lamg LIBRARY_PREFIX OUTPUT_DIRECTORY TLX_SOURCE_DIRECTORY" >&2
  exit 2
}

[[ $# -ge 3 ]] || usage
target=$1
prefix=$(cd "$2" && pwd)
output=$3
source_dir=$(cd "$(dirname "$0")" && pwd)
include=(-I"$prefix/include" -I"$prefix/include/suitesparse")
link=(-L"$prefix/lib" "-Wl,-rpath,$prefix/lib")

case "$target" in
  scenario|review)
    [[ $# -eq 3 ]] || usage
    compiler=${CC:-cc}
    flags=(-std=c17)
    if [[ $target == scenario ]]; then
      source=scenario_cholmod.c
      filename=scenario_cholmod.so
      libraries=(-lcholmod -lm)
    else
      source=native_factors.c
      filename=libpathbench.so
      libraries=(-lcholmod -ldmumps_seq)
    fi
    ;;
  lamg)
    [[ $# -eq 4 && -d $4/tlx ]] || usage
    compiler=${CXX:-c++}
    source=lamg_bridge.cpp
    filename=libpathlamg.so
    include+=(-I"$4")
    flags=(-std=c++20 -DNDEBUG)
    libraries=(-lnetworkit)
    if [[ $(uname -s) == Darwin ]]; then
      flags+=(-Xpreprocessor -fopenmp)
      libraries+=(-lomp)
    else
      flags+=(-fopenmp)
    fi
    ;;
  *)
    usage
    ;;
esac

mkdir -p "$output"
output=$(cd "$output" && pwd)
sources=("$source_dir/$source")
if [[ $target == scenario ]]; then
  sources+=("$source_dir/patch_decisions.c")
fi
"$compiler" "${flags[@]}" -O3 -fPIC -shared "${include[@]}" \
  "${sources[@]}" "${link[@]}" "${libraries[@]}" -o "$output/$filename"
printf '%s\n' "$output/$filename"

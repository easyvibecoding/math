#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "Usage: bash scripts/build-papers.sh OUTPUT_DIRECTORY" >&2
  exit 2
fi

repo=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$1"
output=$(cd "$1" && pwd)
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT

for topic in revision-search road-routing window-joins; do
  echo "Compiling $topic"
  for pass in 1 2; do
    if ! (
      cd "$repo/research/$topic"
      xelatex -no-shell-escape -halt-on-error -file-line-error \
        -interaction=nonstopmode -output-directory="$work" -jobname="$topic" paper.tex
    ) > "$work/$topic-console.log" 2>&1; then
      tail -n 50 "$work/$topic-console.log" >&2
      exit 1
    fi
  done
  if grep -E 'Missing character:|undefined references|Overfull \\hbox' "$work/$topic.log"; then
    exit 1
  fi
  cp "$work/$topic.pdf" "$output/$topic.pdf"
done

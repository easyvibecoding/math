#!/usr/bin/env bash
set -euo pipefail

repo=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
builder="$repo/scripts/build-papers.sh"
template="$repo/templates/research-paper.tex"
output="$work/preview output"

bash "$builder" "$output" "$template"
test -s "$output/research-paper.pdf"

bash "$builder" "$output" "$repo/research/sudoku-girth/paper/sharp-girth.tex"
test -s "$output/sharp-girth.pdf"

printf '# Main result\n\nOne Markdown paragraph.\n' > "$work/example.md"
bash "$builder" "$output" "$work/example.md"
test -s "$output/example.pdf"

sed 's/\\label{thm:main}//' "$template" > "$work/missing-label.tex"
if bash "$builder" "$output" "$work/missing-label.tex" > "$work/missing.log" 2>&1; then
  echo "Accepted a missing main-theorem label." >&2
  exit 1
fi
grep -q 'undefined references' "$work/missing.log"
test ! -e "$output/missing-label.pdf"

sed 's/\\label{thm:main}/\\label{thm:main}\\label{thm:main}/' "$template" > "$work/duplicate-label.tex"
if bash "$builder" "$output" "$work/duplicate-label.tex" > "$work/duplicate.log" 2>&1; then
  echo "Accepted a duplicate main-theorem label." >&2
  exit 1
fi
grep -q 'multiply-defined labels' "$work/duplicate.log"
test ! -e "$output/duplicate-label.pdf"

echo "Single-paper build checks passed for the template, a registered LaTeX paper, Markdown, and both label failures."

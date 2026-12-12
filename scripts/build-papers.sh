#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 1 || $# -gt 2 ]]; then
  echo "Usage: bash scripts/build-papers.sh OUTPUT_DIRECTORY [MANUSCRIPT.tex|MANUSCRIPT.md]" >&2
  exit 2
fi

repo=$(cd "$(dirname "$0")/.." && pwd -P)
selected_source=
if [[ $# -eq 2 ]]; then
  if [[ ! -f "$2" ]]; then
    echo "Manuscript file not found: $2" >&2
    exit 2
  fi
  selected_directory=$(cd "$(dirname "$2")" && pwd -P)
  selected_filename=$(basename "$2")
  selected_source="$selected_directory/$selected_filename"
fi

mkdir -p "$1"
output=$(cd "$1" && pwd)
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT

compile_tex() {
  local directory=$1 source=$2 topic=$3
  for _ in 1 2; do
    if ! (
      cd "$directory"
      xelatex -no-shell-escape -halt-on-error -file-line-error \
        -interaction=nonstopmode -output-directory="$work" -jobname="$topic" "./$source"
    ) > "$work/$topic-console.log" 2>&1; then
      tail -n 50 "$work/$topic-console.log" >&2
      exit 1
    fi
  done
  if grep -E 'Missing character:|undefined (references|citations)|multiply-defined labels|Overfull \\hbox' "$work/$topic.log"; then
    exit 1
  fi
}

compile_markdown() {
  local directory=$1 source=$2 topic=$3
  (
    cd "$directory"
    pandoc -f markdown+tex_math_single_backslash -V geometry:margin=1in \
      "./$source" -o "$work/$topic.pdf"
  )
}

compiled_topic=
compile_paper() {
  local directory=$1 source=$2 topic=$3
  if [[ -n "$selected_source" && "$selected_source" != "$directory/$source" ]]; then
    return
  fi
  echo "Compiling $topic"
  case "$source" in
    *.tex) compile_tex "$directory" "$source" "$topic" ;;
    *.md) compile_markdown "$directory" "$source" "$topic" ;;
    *) echo "Expected a .tex or .md manuscript: $directory/$source" >&2; exit 2 ;;
  esac
  cp "$work/$topic.pdf" "$output/$topic.pdf"
  compiled_topic=$topic
}

for topic in revision-search road-routing window-joins; do
  compile_paper "$repo/research/$topic" paper.tex "$topic"
done

for topic in sudoku-girth candidate-excess sharp-girth; do
  compile_paper "$repo/research/sudoku-girth" "paper/$topic.tex" "$topic"
done

compile_paper "$repo/research/simultaneous-colouring-gaps" paper.tex simultaneous-colouring-gaps
compile_paper "$repo/research/planar-conflict-gap" paper.tex planar-conflict-gap
compile_paper "$repo/research/separated-list-thresholds" paper.tex separated-list-thresholds
compile_paper "$repo/research/bipartite-row-covers" paper.tex bipartite-row-covers
compile_paper "$repo/research/uniform-hypergraph-gap" paper.tex uniform-hypergraph-gap
compile_paper "$repo/research/k4n-single-conflict" paper.tex k4n-single-conflict
compile_paper "$repo/research/single-conflict-complete-graphs" paper.tex single-conflict-complete-graphs
compile_paper "$repo/research/graph-counting" one-query.tex one-query
compile_paper "$repo/research/path-solve" corridor-scenarios.tex corridor-scenarios
compile_paper "$repo/research/graph-counting" biconnected-counting.tex biconnected-counting
compile_paper "$repo/research/path-solve" branching-patches.tex branching-patches
compile_paper "$repo/research/graph-counting" planar-counting.tex planar-counting
compile_paper "$repo/research/path-solve" note.tex path-solve
compile_paper "$repo/research/path-solve" hybrid-patches.tex hybrid-patches
compile_paper "$repo/research/path-solve" shared-scale-patches.tex shared-scale-patches
compile_paper "$repo/research/path-solve" sparse-edits.tex sparse-edits
for topic in exact-sparse-interventions approximate-sparse-edits sparse-realization-complexity; do
  compile_paper "$repo/research/path-solve" "$topic.tex" "$topic"
done
compile_paper "$repo/research/rank-two-psd-completion" paper.tex rank-two-psd-completion
compile_paper "$repo/research/width-two-relu" paper.tex width-two-relu
compile_paper "$repo/research/representation-quantization" note.tex representation-quantization
compile_paper "$repo/research/representation-collisions" note.tex representation-collisions
compile_paper "$repo/research/four-problem-screening-2026-12-02" finite-interpolation.tex integer-relu-interpolation
extensions="$repo/research/value-ranked-extensions-2026-12-03"
compile_paper "$extensions/gram" paper.tex gram-local-phase-relations
compile_paper "$extensions/layernorm" note.tex layernorm-token-order
compile_paper "$extensions/compression" report.tex multi-failure-response-codes
compile_paper "$extensions/craig" note.tex periodic-gauge-completion
compile_paper "$extensions/segments" paper.tex block-separated-segment-obstruction
compile_paper "$repo/research/neural-circuits" paper.tex neural-interventions
compile_paper "$repo/research/neural-circuits" shared-edits.tex shared-interventions
compile_paper "$repo/research/neural-circuits" silent-queries.tex silent-interventions
compile_paper "$repo/research/orthogonal-embeddability" paper.tex orthogonal-embeddability
compile_paper "$repo/research/orthogonal-realization-spaces" paper.tex orthogonal-realization-spaces
compile_paper "$repo/research/countable-orthogonality" paper.tex countable-orthogonality
compile_paper "$repo/research/locally-finite-orthogonality" paper.tex locally-finite-orthogonality
compile_paper "$repo/research/bounded-degree-orthogonality" paper.tex bounded-degree-orthogonality
compile_paper "$repo/research/orthogonal-incidence-compilation" paper.tex orthogonal-incidence-compilation
compile_paper "$repo/research/orthogonal-gluing" paper.tex orthogonal-gluing
compile_paper "$repo/research/square-free-canonicity" paper.tex square-free-canonicity
compile_paper "$repo/research/hermitian-orthogonality" paper.tex hermitian-orthogonality
compile_paper "$repo/research/qutrit-satisfiability" paper.tex qutrit-satisfiability
compile_paper "$repo/research/real-ks-basis-bound" paper.tex real-ks-basis-bound
compile_paper "$repo/research/orthogonal-cycle-obstructions" paper.tex orthogonal-cycle-obstructions
compile_paper "$repo/research/strict-segment-degree-eight" paper.tex strict-segment-degree-eight
compile_paper "$repo/research/rank-four-segment-orders" paper.tex rank-four-segment-orders
compile_paper "$repo/research/rank-four-segment-orders/two-separator" paper.tex rank-four-two-separator
compile_paper "$repo/research/rank-four-segment-orders/two-separator/strip-rings" paper.tex rank-four-strip-rings
compile_paper "$repo/research/rank-four-segment-orders/three-contact-cuts" paper.tex rank-four-three-contact-cuts
compile_paper "$repo/research/rank-four-segment-orders/three-contact-cuts/repeated-rays" paper.tex rank-four-repeated-rays
compile_paper "$repo/research/rank-four-segment-orders/three-contact-cuts/large-ray-interfaces" paper.tex rank-four-large-ray-interfaces
compile_paper "$repo/research/rank-four-segment-orders/eight-line-cuts" paper.tex rank-four-eight-line-cuts
compile_paper "$repo/research/rank-four-segment-orders/nine-line-cuts" paper.tex rank-four-nine-line-cuts
compile_paper "$repo/research/rank-four-segment-orders/one-sided-insertion" paper.tex rank-four-one-sided-insertion
compile_paper "$repo/research/rank-four-segment-orders/remote-chords" paper.tex rank-four-remote-chords
compile_paper "$repo/research/rank-four-segment-orders/cubic-triangles" paper.tex rank-four-cubic-triangles
compile_paper "$repo/research/rank-four-segment-orders/adjacent-cubic-pairs" paper.tex rank-four-adjacent-cubic-pairs
compile_paper "$repo/research/rank-four-segment-orders/clustered-blocks" paper.tex rank-four-clustered-blocks
compile_paper "$repo/research/rank-four-segment-orders/shared-subdivision" paper.tex rank-four-shared-subdivision
compile_paper "$repo/research/rank-four-segment-orders/transversal-orders" paper.tex rank-four-transversal-orders
compile_paper "$repo/research/rank-four-segment-orders/projective-chart" paper.tex rank-four-projective-chart
compile_paper "$repo/research/rank-four-segment-orders/laman-directions" paper.tex rank-four-laman-directions
compile_paper "$repo/research/rank-four-segment-orders/laman-directions/parametric-slices" paper.tex rank-four-parametric-slices
compile_paper "$repo/research/rank-four-segment-orders/laman-directions/rigidity-clusters" paper.tex rank-four-rigidity-clusters
compile_paper "$repo/research/rank-four-segment-orders/laman-directions/circuit-construction" paper.tex rank-four-circuit-construction
compile_paper "$repo/research/rank-four-segment-orders/laman-directions/high-connectivity-stress" paper.tex rank-four-high-connectivity-stress
compile_paper "$repo/research/rank-four-segment-orders/laman-directions/interlacement-stress" paper.tex rank-four-interlacement-stress
compile_paper "$repo/research/rank-four-segment-orders/laman-directions/spanning-trail" paper.tex rank-four-spanning-trail
compile_paper "$repo/research/rank-four-segment-orders/laman-directions/two-closed-separation" paper.tex rank-four-block-trail-separation
compile_paper "$repo/research/rank-four-segment-orders/laman-directions/single-private-pair" paper.tex rank-four-two-repeated-supports
compile_paper "$repo/research/rank-four-segment-orders/laman-directions/low-private-trail" paper.tex rank-four-essential-six
compile_paper "$repo/research/rank-four-segment-orders/three-contact-cuts/one-sided-corner" paper.tex rank-four-one-sided-corner
compile_paper "$repo/research/rank-four-segment-orders/three-contact-cuts/pairing-caps" paper.tex rank-four-polynomial-recognition
compile_paper "$repo/research/rank-four-segment-orders/fixed-free-layouts" paper.tex rank-four-fixed-free-layouts
compile_paper "$repo/research/rank-four-segment-orders/single-block-cycle" paper.tex rank-four-single-block-cycle
compile_paper "$repo/research/rank-four-segment-orders/nine-line-cuts/joint-ports" paper.tex rank-four-joint-ports
compile_paper "$repo/research/rank-four-segment-orders/in-block-orders" paper.tex rank-four-in-block-orders
compile_paper "$repo/research/rank-four-segment-orders/seam-reuse" paper.tex rank-four-seam-reuse
compile_paper "$repo/research/rank-four-segment-orders/seam-reuse/joint-bridges" paper.tex rank-four-joint-bridges
compile_paper "$repo/research/rank-four-segment-orders/seam-reuse/joint-bridges/marker-blockers" paper.tex rank-four-marker-blockers
compile_paper "$repo/research/rank-four-segment-orders/seam-reuse/joint-bridges/triangle-core" paper.tex rank-four-triangle-core
compile_paper "$repo/research/rank-four-segment-orders/seam-reuse/joint-bridges/four-cycle" paper.tex rank-four-four-cycle
compile_paper "$repo/research/rank-four-segment-orders/seam-reuse/joint-bridges/center-motion" paper.tex rank-four-center-motion
compile_paper "$repo/research/rank-four-segment-orders/seam-reuse/joint-bridges/side-transmission" paper.tex rank-four-side-transmission
compile_paper "$repo/research/rank-four-segment-orders/seam-reuse/joint-bridges/reference-transfer" paper.tex rank-four-reference-transfer
compile_paper "$repo/research/rank-four-segment-orders/seam-reuse/joint-bridges/side-comparison" paper.tex rank-four-side-comparison
compile_paper "$repo/research/orthogonal-cycle-stability" paper.tex orthogonal-cycle-stability
compile_paper "$repo/research/width-three-relu-counting" paper.tex width-three-relu-counting
compile_paper "$repo/research/narrow-relu-verification" paper.tex narrow-relu-verification
compile_paper "$repo/research/rank-two-gram-approximation" paper.tex rank-two-gram-approximation
compile_paper "$repo/research/perles-orthogonality" paper.tex perles-orthogonality
compile_paper "$repo/research/perles-orthogonality/minimum" paper.tex orthogonality-minimum
compile_paper "$repo/research/real-ks-ten-bases" paper.tex real-ks-ten-bases
compile_paper "$repo/research/planar-orthogonal-elimination" paper.tex planar-orthogonal-elimination
compile_paper "$repo/research/degree-four-psd" paper.tex degree-four-psd
compile_paper "$repo/research/degree-four-orthogonal-singularities" paper.tex degree-four-orthogonal-singularities
compile_paper "$repo/research/six-track-followups-2026-12-03/craig" note.tex craig-coupling-tube
compile_paper "$repo/research/ks-and-segment-continuation-2026-12-03/ks30" eleven-bases.tex eleven-bases
compile_paper "$repo/research/six-track-followups-2026-12-03/gram" note.tex cycle-gram-approximation
compile_paper "$repo/research/six-track-followups-2026-12-03/qutrit" note.tex qutrit-context-minimum

compile_paper "$repo/research/verification-representations" report.tex verification-representations
compile_paper "$repo/research/verification-representations/neural/coupled-attention" paper.tex coupled-attention
compile_paper "$repo/research/verification-representations/neural/coupled-attention/minimum" paper.tex attention-minimum
compile_paper "$repo/research/certified-edit-distance" paper.tex certified-edit-distance
compile_paper "$repo/research/coding-agent-worktree-preservation" paper.tex coding-agent-worktree-preservation
compile_paper "$repo/research/dependency-cycles" paper.tex dependency-cycles
compile_paper "$repo/research/range-spanning-forest" paper.tex range-spanning-forest
compile_paper "$repo/research/verification-representations/dobrushin" paper.tex craig-dobrushin
compile_paper "$repo/research/verification-representations/dobrushin/onsite" paper.tex craig-onsite-quartic
compile_paper "$repo/research/verification-representations/dobrushin/geometry" paper.tex craig-geometry

compile_paper "$repo/research/six-track-screening-2026-12-03/gram-arithmetic" note.tex gram-cycle-arithmetic

compile_paper "$repo/research/six-track-screening-2026-12-03/orthogonal-degree" note.tex orthogonality-stress-propagation

for source in CYCLE-FLEX CYCLE-SIGN QUADRILATERAL-PORTS; do
  name=$(printf '%s' "$source" | tr '[:upper:]' '[:lower:]')
  compile_paper "$repo/research/cg-open15" "$source.md" "cg-open15-$name"
done

if [[ -n "$selected_source" ]]; then
  if [[ -z "$compiled_topic" ]]; then
    compile_paper "$selected_directory" "$selected_filename" "${selected_filename%.*}"
  fi
  echo "PDF written to $output/$compiled_topic.pdf"
else
  echo "PDFs written to $output"
fi

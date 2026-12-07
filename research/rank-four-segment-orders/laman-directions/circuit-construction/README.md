# Segment realizations of subquartic rigidity circuits

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Exact results](results.json) · [Independent review](REVIEW.md)

Every split profile on a Laman circuit of maximum degree four has a rational line layout. An inverse Henneberg II move introduces a temporary marked intersection. Pivoting the returned line on either side of that intersection realizes any of its three singleton choices. At a two-vertex cut, augmenting both sides by the same temporary contact lets their two separators align.

The [rigidity-cluster reduction](../rigidity-clusters/README.md) then makes every valid profile on a `(2,2)`-sparse carrier feasible. A root-augmented four-unit cut test recognizes that sparsity class in polynomial time. For unrestricted carriers the remaining decisions have only quartic supports or quartic supports with two cubic exceptions. The dense recognition problem is open. The construction proves rational existence without a general bit bound.

## Reproduction

From the repository root, using Python 3 and Lean 4.19.0, run the commands below. The recorded run used Python 3.15.2 on macOS arm64. It checked 124 rational layouts through 30 supports, 68,872 literal incidence pairs, and 240 comparisons with exhaustive subset counts. Lean checks the pivot and separator inequalities and the arithmetic of the cut bounds. The induction and the cited geometric reductions are written proofs.

~~~sh
dir=research/rank-four-segment-orders/laman-directions/circuit-construction
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/CircuitConstruction.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

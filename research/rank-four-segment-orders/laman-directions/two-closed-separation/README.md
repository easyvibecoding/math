# Separating closed block trails in rank-four segment orders

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Independent review](REVIEW.md) · [Two-trail controls](results.json) · [Multi-trail controls](many-cycles-results.json) · [Two-private controls](two-private-results.json)

A simple four-regular carrier with prescribed two-pair blocks has a faithful rational layout when its block occurrence graph has at least three cycles and every cut with at least two supports on each side has at least six contacts. The cycles may revisit individual supporting lines. For a carrier with exactly two cubic supports, the corresponding sufficient condition is an essential cut bound of five and at least two closed occurrence cycles.

The construction groups interacting cycles or uses three independent direction-row relations. The star case uses a weighted subpath test, reversible smoothing and a rational four-parallel terminal. Under the six-cut bound, two cycles also suffice when each has at least two private supports, or one has at least two private supports and passes the private transition test. Two exceptional transition words use a pair of reference lines or a full table of compatible bands. Exact obstructions include a three-cycle profile across a two-contact cut and a high-cut profile with one private support in one cycle.

Three replays verify 63,284 literal point–segment relations across 24 rational layouts and examine both negative controls. Lean checks the distance identity, nested interval and weighted straddle inequalities, the terminal order deduction, reference-line interpolation and five-cut parity. The unbounded graph arguments, the rank lift and the geometric perturbations are proved in the paper. General recognition remains open.

## Reproduction

The archived runs used Python 3.15.2 and Lean 4.19.0 on macOS arm64. From the repository root run

~~~sh
dir=research/rank-four-segment-orders/laman-directions/two-closed-separation
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/two-closed.json"
cmp "$dir/results.json" "$out/two-closed.json"
python3 -B "$dir/many_cycles_replay.py" > "$out/many-closed.json"
cmp "$dir/many-cycles-results.json" "$out/many-closed.json"
python3 -B "$dir/two_private_replay.py" > "$out/two-private.json"
cmp "$dir/two-private-results.json" "$out/two-private.json"
lake env lean -DwarningAsError=true "$dir/TwoClosed.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

Related source [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7).

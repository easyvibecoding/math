# Finite levels and parameter slices for rank-four contact orders

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Exact results](results.json) · [Independent review](REVIEW.md)

Every static profile admits an assignment from nine fixed scalar values. Some realizable profiles require more scalar levels to satisfy the geometry. The complete five-vertex graph and octahedral graph each have a rational drawing whose profile has no geometric closure point with four or fewer distinct abscissas. On a supplied rational affine family of fixed dimension, the rank-obstruction algorithm decides whether any candidate meets the geometry and the strict block separations.

The exact replay covers 1,020 static profiles and all 900 compatible four-level assignments for the two negative controls. It also checks a family whose unique feasible parameter is irrational and a total order where 256 two-ended hierarchical assignments miss one determinant sign. Lean verifies the projective normalization, row change and scalar quadratic. The general parametric decision algorithm is a written proof.

## Reproduction

The archived run used Python 3.15.2 and Lean 4.19.0 on macOS arm64. From the repository root run:

~~~sh
base=research/rank-four-segment-orders/laman-directions
dir=$base/parametric-slices
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/ParametricSlices.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

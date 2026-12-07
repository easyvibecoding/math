# Triangle deletion at rank four

English · [繁體中文](README.zh-TW.md) · [Local PDF](paper.pdf) · [TeX](paper.tex) · [Earlier remote-chord work](../remote-chords/README.md)

In a marked carrier of maximum degree four, delete all three vertices of a triangle containing at least two vertices of degree at most three. Every generic layout of the restriction extends while keeping all surviving support lines and marked contacts fixed. This works for every legal block prescription. It allows a common remote support, two separate remote supports, and a third triangle support of degree four. For rational retained layouts the construction and the literal segment lift use rational coordinates. The lift may choose fresh private overlap points.

The signed chord test compares the two retained marks on the third triangle support against the line joining the two remote marks. When the remote marks are on the same strict side, a specified block order is possible exactly when at least one of the two signed chord orientations has the required sign. This lets the construction bypass the earlier three-ray transversal test. In the one-shared-neighbour example that transversal is impossible, but there are exact 45-point, 24-segment realizations for both prescribed orders.

The replay checks six literal lifts and their restrictions, covering both orders when zero, one, or two retained neighbours are shared. The full incidence tables and segment endpoints are stored in the results. A dot-product read-back checks 9,378 required and forbidden point-segment pairs, including the restricted drawings. Lean 4 checks the scalar chord criterion for unequal heights, the coordinate identities, and the named rational sign calculation. The geometric case split and the reduction to the literal model are proved in the paper.

The reduction eliminates degree-at-most-two vertices and triangles of the stated form. Recognition on general carriers with an irreducible core remains open. [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)

## Reproduce

Run from the Math Repo root with Python 3.12 or later and the repository's Lean and TeX toolchains.

~~~sh
dir=research/rank-four-segment-orders/cubic-triangles
python3 -B "$dir/replay.py" > /tmp/rank-four-cubic-triangles.json
cmp "$dir/results.json" /tmp/rank-four-cubic-triangles.json
lake env lean -DwarningAsError=true "$dir/CubicTriangles.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

[Exact results](results.json) · [Lean 4 file](CubicTriangles.lean)

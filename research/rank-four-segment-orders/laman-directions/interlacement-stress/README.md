# Direction dependencies from interlaced block cycles

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Exact results](results.json) · [Independent review](REVIEW.md)

A block cycle can revisit a supporting line. Its unit circulation is a valid direction-row dependency with strict block separation exactly when no connected component of the repeated-support interlacement graph is complete. The construction grows a rational witness from an induced three-vertex path in each component.

The dependencies can be combined across cycles in dense carriers. A loopless complement gives a one-cycle criterion with two cubic supports. On a subquartic Laman circuit, a cycle passing the test also yields at least four available types of far contact frames, allowing two such circuits to be joined by a four-contact matching.

The replay covers 11,464 chord diagrams, 15,210 literal point–segment checks, and a realizable example where no unit circulation can fit the blocks. Lean checks the scalar identities, the prefix obstruction and the rank budget. The geometric reductions and general criterion are written proofs.

## Reproduction

From the repository root, using Python 3 and Lean 4.19.0. The recorded run used Python 3.15.2 on macOS arm64.

~~~sh
dir=research/rank-four-segment-orders/laman-directions/interlacement-stress
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/InterlacementStress.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

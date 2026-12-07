# Short block cycles in quartic segment orders

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Exact results](results.json) · [Independent review](REVIEW.md)

When every edge cut with at least two supports on each side has size at least six, a sufficiently short block cycle gives an exact rational rank-four layout. The positive theorem applies when suppression creates no loops. An induced block cycle shorter than half the carrier suffices. In a triangle-free carrier the bound is two thirds, and chords forming a matching are allowed.

For a connected loopless suppressed complement with a retained support, Theorem 4 gives an exact criterion for tying all cycle contacts to one abscissa. It excludes the inconsistent doubled cycle and the four-parallel bundle with different unordered splits. The smallest four-parallel example on five supports is unrealizable even with untied abscissas. An infinite family at the triangle-free threshold admits untied realizations through paired insertion preserving the old supports.

The replay tests 63,096 literal point–segment pairs in its positive layouts, including the mixed direct and indirect controls. Lean checks the coordinate identities, order transport through a direct contact, and numerical rank and cut implications.

## Reproduction

The archived run used Python 3.15.2 and Lean 4.19.0 on macOS arm64. From the repository root run:

~~~sh
base=research/rank-four-segment-orders/laman-directions
dir=$base/high-connectivity-stress
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/HighConnectivityStress.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

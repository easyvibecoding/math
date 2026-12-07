# Two repeated supports in rank-four segment orders

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Exact controls](results.json) · [Independent review](REVIEW.md)

A simple quartic carrier with two block cycles has a private support in a cycle if that support occurs there twice. When the cycles each have exactly one private support, all profiles with at least five shared supports have rational realizations. With four shared supports, the four canonical labeled profiles have one affirmative case and three exact Grassmann–Plücker sign refutations.

The proof first shortens a shared support when both shortcuts are available. At a terminal profile the two orders partition the shared vertices into four-support parts, two-vertex paths and their triangle middles. It fits the two reference coordinates and uses open gaps between the additional vertices to place the four-support parts. The construction works without a bound on edge cuts.

The replay checks 120 terminal profiles through nine shared supports, 22 positive five-shared-support bases and four relative endpoint matchings for the tight six-support seed. The positive controls verify 47,944 literal point–segment relations. Lean checks the six internal comparisons in a four-support part and the two alternatives for a blue endpoint. The terminal decomposition and generic realization are written proofs.

From the repository root run

~~~sh
dir=research/rank-four-segment-orders/laman-directions/single-private-pair
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/SinglePrivatePair.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

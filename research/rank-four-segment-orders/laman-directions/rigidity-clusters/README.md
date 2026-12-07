# Decomposing rank-four segment orders into rigidity clusters

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Exact results](results.json) · [Independent review](REVIEW.md)

Join two Laman circuits when they share a support. Each union of the resulting connected families is a cluster. The full carrier is realizable exactly when every cluster's induced profile is realizable. Extraction and assembly given local drawings use polynomial time and bit complexity. In a \((2,2)\)-sparse carrier the clusters are single vertex-disjoint circuits.

The replay checks separate tight circuits, an overlapping dense cluster, and a four-regular contracted graph whose initial port signs cannot be assembled into distinct centers. A rational shear at one cluster changes one port sign and the full drawing follows. Five exact controls through 36 supports check 15,756 literal point–segment pairs. Lean checks the contact budgets, weight inequalities and the shear identities. The general decomposition is proved in the paper.

The [circuit construction](../circuit-construction/README.md) settles all single-circuit clusters for every legal profile.

## Reproduction

The archived run used Python 3.15.2 and Lean 4.19.0 on macOS arm64. From the repository root run:

~~~sh
base=research/rank-four-segment-orders/laman-directions
dir=$base/rigidity-clusters
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/RigidityClusters.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

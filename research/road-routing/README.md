# Exact Shortest Paths Under Temporary Road Closures

English · [繁體中文](README.zh-TW.md)

The second study in this round answers repeated route queries on a fixed road network. Each query can close a few roads or increase their costs. Unbranched paths are compressed in advance, so the query only processes the locations of changes and endpoints. The algorithm returns exact distances and identifies unreachable destinations.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4 proof](RoadRouting.lean)

Lean proves the segment costs after deletions and increases, shortest-distance and reachability preservation in the compressed graph, ALT reweighting, and the relaxation and termination conditions for bidirectional search. Native tests separately check C++ graph input, event ordering, and priority queues.

## Path equivalence and search correctness

Keep every vertex whose degree differs from two, plus one vertex from each component consisting of a simple cycle. The other vertices form paths along the segments. Preprocessing records the position of each original edge on its segment. During a query, insert any internal source or destination into its segment and sort the affected edges and endpoints by position. Each surviving segment piece costs its original length plus the temporary increases. Omit any piece cut by a closure.

A route follows each intermediate segment to the next retained vertex or to a query endpoint. A route in the original graph projects to a walk in the compressed graph with no greater cost. Every compressed edge expands to a traversable original path of the same cost. The shortest distances and unreachable pairs therefore agree. Each query restores the preceding query's modifications and updates only the edges and segments touched by the current query.

Finding the segments takes $O(n+m)$ preprocessing time. For $k$ road changes, the additional work to construct the query graph from a clean state is $O((k+2)\log(k+2))$, independent of the lengths of the affected segments. Clearing a preceding query adds a cost linear in its number of changes. The solver then runs bidirectional ALT on the compressed graph. Landmark distances come from the unchanged original graph. Cost increases and closures preserve those lower bounds. Edgewise triangle inequalities also give a feasible potential on the compressed edges.

Let $h(v,t)$ be the maximum landmark distance difference. Every traversable compressed edge satisfies $|h(u,t)-h(v,t)|\le w(u,v)$, and the corresponding inequality holds for the source. With $P(v)=h(v,t)-h(v,s)$, the directed reweighted costs $2w(u,v)+P(v)-P(u)$ are nonnegative. Along a complete route the potential differences telescope to $P(t)-P(s)$. Bidirectional Dijkstra can therefore run on those weights and convert the result back to the original distance.

## Benchmark design

Bidirectional Dijkstra and bidirectional ALT on the original graph use the same C++ search core. ALT on the compressed graph reuses the four landmarks, the potential function, the heap, and the termination rule. Reusable landmark setup and additional segment preprocessing are recorded separately. The verifier compares 1,680 queries on small graphs with Bellman–Ford-style repeated relaxation, then checks each distance on the three original road networks.

The experiments use the Luxembourg, Belgium, and Netherlands road topologies with unit cost on every original edge. Each graph has 96 source–destination pairs. Each method runs three passes, and the benchmark reports the median and 90th percentile query times. The workloads are a fixed graph and 32 local changes per query. The changes include a closure near the source and additional sampled closures and cost increases. [DIMACS10 road graphs](https://sites.cc.gatech.edu/dimacs10/archive/streets.shtml)

## Results

The latency columns report median query times from the first seed. The speedup range covers both seeds. With 32 changes per query, bidirectional ALT is the fastest baseline on each original graph.

| Original network | Original vertices | Retained vertices | Original ALT → compressed ALT | Speedup across both runs |
|---|---:|---:|---:|---:|
| Luxembourg | 114,599 | 16,905 | 0.250 → 0.071 ms | 3.50–3.62× |
| Belgium | 1,441,295 | 292,366 | 3.917 → 1.104 ms | 3.55–3.62× |
| Netherlands | 2,216,688 | 641,810 | 2.081 → 0.714 ms | 2.92–3.11× |

The extra preprocessing pays for itself after an estimated 11–43 queries, based on its cost and the difference in median query time. The two runs verify 1,152 queries across the fixed-graph and sparse-change workloads.

- [Luxembourg](luxembourg_osm-results.json) · [Second seed](luxembourg_osm-repeat.json)
- [Belgium](belgium_osm-results.json) · [Second seed](belgium_osm-repeat.json)
- [Netherlands](netherlands_osm-results.json) · [Second seed](netherlands_osm-repeat.json)

Bidirectional ALT uses the landmark potentials of Goldberg and Harrelson. Path compression and more general shortcut preprocessing for roads have prior work. This study focuses on changing endpoints, independent batches of sparse road edits, and the update cost within already compressed segments. [ALT](https://www.microsoft.com/en-us/research/publication/computing-the-shortest-path-a-search-meets-graph-theory/) · [Customizable Contraction Hierarchies](https://arxiv.org/abs/1402.0402)

## Reproduction

Run from this directory. Cache the three public graphs together. Use a C++20 compiler and activate the Python 3.12 [benchmark environment](../../README.md) for data conversion.

```sh
route_build="$(mktemp -d)"
mkdir -p "$route_build/data"
for dataset in luxembourg_osm belgium_osm netherlands_osm; do
  curl -fL "https://nrvis.com/download/data/misc/$dataset.zip" \
    -o "$route_build/data/$dataset.zip"
done
"${CXX:-c++}" -std=c++20 -O3 route.cpp -o "$route_build/route"
"$route_build/route"
python3.12 -B prepare.py "$route_build/data" "$route_build/roads"
for dataset in luxembourg_osm belgium_osm netherlands_osm; do
  "$route_build/route" "$route_build/roads/$dataset.bin" 96 5719
done
```

Replace seed `5719` with `8713` to reproduce the second set of endpoints and road changes.

## Zenodo DOI

- Exact Road Routing Under Sparse Closures and Tolls · [10.5281/zenodo.24682646](https://doi.org/10.5281/zenodo.24682646)

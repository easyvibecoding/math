# Minimum spanning forests under repeated price changes

English · [繁體中文](README.zh-TW.md) · [Paper PDF](paper.pdf) · [Lean 4](RangeSpanningForest.lean) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24736144)

When a fixed graph is evaluated under many price scenarios, preprocessing can identify the edges that always enter the minimum spanning forest and those that never enter. Each query runs Kruskal only on the remaining edges. The classification covers edges whose own prices vary, and a fixed edge ID breaks ties in weight.

## Exact classification

Each edge of the fixed graph has a closed weight interval, and some edges may be absent. The sort key of an edge is its weight followed by its original ID. Allowed intervals and absence choices can be combined independently. The classification remains safe for workloads that use only some of those combinations.

**Proposition.** Two extreme scenarios determine whether an edge \(e=uv\) is always selected, sometimes selected, or never selected over the allowed range.

- Set \(e\) to its lowest weight, set the other edges to their highest weights, and remove the other edges that may be absent. If \(e\) is rejected here, it is rejected in every allowed scenario.
- If \(e\) must be present, set it to its highest weight and keep every other edge present at its lowest weight. If \(e\) is selected here, it is selected in every allowed scenario. An edge \(e\) that may be absent has a scenario in which it is unselected.

When Kruskal processes \(e\), the preceding forest has the same components as the graph of all edges with keys earlier than \(e\). Moving other edges later only shrinks that graph. Moving \(e\) later only grows it. Consequently, if the endpoints stay connected in the best scenario, \(e\) is always rejected. If they stay disconnected in the worst scenario, \(e\) is always accepted. Both extremes are allowed scenarios, so the criteria are also necessary.

## Process all extreme scenarios in one preprocessing pass

To identify edges that are never selected, sweep the graph of upper-bound weights in sorted order. For each edge being tested, query connectivity between its endpoints just before its lower-bound key. The strict comparison excludes the edge itself.

To identify edges that are always selected, start with the minimum forest \(F_-\) at lower-bound weights. A varying edge \(e\) selected in its worst scenario is also selected in \(F_-\). Removing \(e\) splits its tree across a cut. Let \(r_e\) be the smallest key of another edge crossing that cut. Every path avoiding \(e\) has to cross the cut. Using the edge that attains \(r_e\) and following the paths in \(F_-\) on each side gives a path avoiding \(e\) whose largest key is \(r_e\), by Kruskal's cycle property. The edge \(e\) is mandatory if its upper-bound key is earlier than \(r_e\). Set \(r_e=+\infty\) if there is no replacement.

Process nontree edges in order of their lower-bound keys. Each gives a replacement candidate to every tree edge on its forest path, and the first candidate is the smallest. Lowest common ancestors and a disjoint-set structure that skips already assigned tree edges give preprocessing time \(O((|V|+|E|)\log(|V|+|E|))\).

Delete the never-selected edges and contract the mandatory forest. For each query, add the current weight of the mandatory edges and run Kruskal on the remaining graph. The same edge IDs are selected under the fixed tie-breaking rule. To bound the number of undecided edges, compare a fixed-only scan with a scan putting all \(K\) variable edges first. The latter forest has at least the rank of the fixed-only graph and at most \(K\) variable tree edges. Its selected fixed edges form a subset of the fixed-only forest. The difference has at most \(K\) fixed edges. Including the varying edges, at most \(2K\) edges remain undecided. Finite weight intervals can reduce this number further.

The implementation returns total weight and component count. Listing the complete forest on each query also requires outputting the fixed edges. The program checks the full selected edge sequence on small graphs and some real-data scenarios. Offline MST methods already preserve stable forest edges and contract mandatory edges. This experiment measures the additional savings from **classifying the varying edges themselves** when their intervals are known. [Eppstein's offline MST](https://ics.uci.edu/~eppstein/pubs/Epp-TR-92-04.pdf) · [MST with uncertain weights](https://arxiv.org/abs/0802.2855)

## Measurements

The datasets are Chicago Regional, Philadelphia, and Sydney from Transportation Networks for Research. Weights are the public free-flow travel times rounded to one thousandth of the original unit. Opposite-direction or parallel links are merged into one undirected edge with the minimum weight. For each setting, draw 128 price scenarios on the same list of \(2{,}048\) edges, of which about 2% may be absent. The variation is at least one integer weight increment, and lower bounds are clipped at zero. Prices and absences are reproducible test scenarios. [Transportation network data](https://github.com/bstabler/TransportationNetworks)

The three baselines reuse the fixed-edge minimum forest and sorting, apply contractions without finite intervals, or use the weight bounds to classify fixed edges only. The table compares with the fastest **median per-query time** of the three baselines and includes two seeds.

| Dataset | Vertices | Undirected edges | Varying edges retained at ±5% | Speedup at ±5% | Speedup at ±50% |
|---|---:|---:|---:|---:|---:|
| Chicago Regional | 12,982 | 20,627 | 300–303 | 6.18–6.19× | 1.50–1.55× |
| Philadelphia | 13,389 | 21,246 | 155–181 | 10.86–13.19× | 1.83–1.93× |
| Sydney | 33,113 | 38,962 | 100–113 | 21.13–23.66× | 3.26–3.33× |

At ±5%, the added preprocessing to classify varying edges pays for itself after about 31–58 queries. This divides the added preprocessing time by the difference between the two fastest median per-query times. Total weight and component count agreed in every scenario. In each real-data workload, three configurations were also checked edge by edge against full Kruskal. Another 2,880 small scenarios received edge-by-edge checks, and full Kruskal verified the extreme cases for each varying edge. [Raw measurements and settings](results.json)

## Reproduce

Lean checks both extremal characterizations using Kruskal's predecessor-connectivity rule. The replacement scan and native implementation are covered by the written proof and the reference checks. Run `lake build RangeSpanningForest` from the repository root. [Formal proof](RangeSpanningForest.lean) · [LaTeX](paper.tex)

The program reads a weighted DIMACS edge list. The conversion script reads TNTP files from the listed datasets. Run the following from this directory.

```sh
build="$(mktemp -d)"
base="https://raw.githubusercontent.com/bstabler/TransportationNetworks/d1639b4ef218c17928ba573e806ddf8ba5e7ae6d"

curl -fsSL "$base/chicago-regional/ChicagoRegional_net.tntp" -o "$build/chicago.tntp"
python3 prepare_tntp.py "$build/chicago.tntp" "$build/chicago.gr"
"${CXX:-c++}" -std=c++20 -O3 forest.cpp -o "$build/forest"
"$build/forest"
"$build/forest" "$build/chicago.gr" 2048 5 2 128 8467
```

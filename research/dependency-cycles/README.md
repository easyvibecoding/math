# Repeated cycle checks on large dependency graphs

English · [繁體中文](README.zh-TW.md) · [Paper PDF](paper.pdf) · [Lean 4](OptionalCycles.lean) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24736142)

When many configurations of the same dependency graph toggle a known set of optional dependencies, rerunning a topological sort or a strongly connected component computation revisits the entire graph. Preprocessing can record the connections between optional edges. Each query then identifies the enabled dependencies that lie on cycles.

## Reduce the graph to its optional edges

The fixed edges form a DAG. Each optional edge \(e_i=(u_i,v_i)\) is a vertex of an auxiliary graph. Add an arc \(i\to j\) when \(u_j\) is reachable from \(v_i\) in the fixed DAG. Reachability includes the path of length zero, so two optional edges with a shared endpoint can directly follow each other. For each configuration, take the auxiliary subgraph induced by the enabled optional edges.

**Proposition.** An enabled optional edge lies on a directed cycle in the original graph exactly when its vertex lies on a directed cycle in the induced auxiliary subgraph. Computing strongly connected components in that subgraph identifies every optional edge involved in a cycle.

Every original cycle uses at least one optional edge because the fixed graph is a DAG. The optional edges in cyclic order are connected by paths of fixed edges, giving an auxiliary cycle. Conversely, replace each arc of an auxiliary cycle with a fixed path in the original graph. This gives a closed walk containing the optional edge in question. The portion of the walk from that edge's endpoint back to its start can be shortened by removing repeated cycles, giving a directed cycle containing the edge.

## Preprocessing and queries

First, enable all optional edges. Edges between distinct strongly connected components of this graph cannot lie on a cycle in any configuration. Build an index separately for each remaining strongly connected component. Any fixed path whose endpoints are in the same component of the graph with all edges enabled stays inside that component.

For each batch of 64 optional-edge start vertices, propagate bit masks in reverse topological order in the fixed DAG to find which optional edges can follow each one. For a group with \(K_i\) optional edges and \(n_i,m_i\) vertices and edges, this takes \(O(\lceil K_i/64\rceil(n_i+m_i+K_i))\) time. Each query reads only matrix entries for enabled edges. The implementation costs \(O(K+\sum_i a_i^2)\) per query, where \(a_i\) is the number of enabled edges in each group and \(K\) accounts for returning a mask for all optional edges. Returning a complete topological order per query still requires output for every vertex.

Sensitivity reachability research handles broader patterns of batch insertions and deletions. This experiment uses a fixed list of optional edges, reports cycle membership for each one, and compares baselines that reuse strongly connected component preprocessing. [Batch sensitivity reachability](https://arxiv.org/abs/1907.07982) · [Experimental study of dynamic reachability](https://arxiv.org/abs/1905.01216)

## Measurements

The datasets are Stanford SNAP's HEP-TH, HEP-PH, and US patent citation graphs. Contract their original strongly connected components to obtain DAGs that preserve reachability between components. Configuration changes use existing arcs and reproducible synthetic optional edges.

The `mixed` scenario samples 48 edges from the list each time. The `screened` scenario excludes edges that create a cycle on their own and includes a known cycle-forming pair in about half of the queries. Of the 96 such configurations, 59 contained cycles on HEP-TH and 51 on HEP-PH. Each optional edge on a cycle must be enabled together with at least one other optional edge. [HEP-TH](https://snap.stanford.edu/data/cit-HepTh.html) · [HEP-PH](https://snap.stanford.edu/data/cit-HepPh.html) · [US patents](https://snap.stanford.edu/data/cit-Patents.html)

The strongest baseline reuses components of the graph with all optional edges enabled. It takes the faster of rerunning SCC on the retained parts and searching for a return path for each edge. Full-graph SCC is a third baseline. Query times are per-configuration medians. The initial conversion of the citation graphs to DAGs is recorded as shared preparation, separate from the query times.

| DAG | Component vertices | Scenario | Fastest baseline | Indexed query | Speedup |
|---|---:|---|---:|---:|---:|
| HEP-TH | 20,086 | Mixed | 0.39825 ms | 0.00904 ms | 44.04× |
| HEP-TH | 20,086 | Screened | 0.35617 ms | 0.00413 ms | 86.34× |
| HEP-PH | 21,608 | Mixed | 0.30942 ms | 0.00863 ms | 35.87× |
| HEP-PH | 21,608 | Screened | 0.27813 ms | 0.00358 ms | 77.62× |
| US patents | 3,774,768 | Screened | 0.00300 ms | 0.00379 ms | 0.79× |

The bit tables for the two arXiv graphs took about 58 KiB and 0.77–1.09 ms to build, in addition to the shared component preprocessing. On the patent graph, the component filter already restricted return-path searches to small components, so the per-edge search was fastest. The resulting component structure determines whether the index is worthwhile. Every query was checked edge by edge against full-graph SCC. An independent DFS also checked 3,200 small-graph cases. [Timing, index construction, and controls](results.json)

## Reproduce

Lean proves both return-path implications in the cycle-membership theorem. The native checks exercise SCC, DFS, and the bit-mask index independently. Run `lake build OptionalCycles` from the repository root. [Formal proof](OptionalCycles.lean) · [LaTeX](paper.tex)

Run the commands from this directory. For the larger patent graph, download the data from its SNAP page and use the parameters in the results.

```sh
build="$(mktemp -d)"
curl -fsSL https://snap.stanford.edu/data/cit-HepTh.txt.gz -o "$build/hepth.gz"
gzip -dc "$build/hepth.gz" > "$build/hepth.txt"
"${CXX:-c++}" -std=c++20 -O3 cycles.cpp -o "$build/cycles"
"$build/cycles"
"$build/cycles" "$build/hepth.txt" 1024 48 96 6389 screened
```

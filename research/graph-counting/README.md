# Exact Counting on High-Girth Planar Graphs

English · [繁體中文](README.zh-TW.md)

This study applies two ideas from the Sudoku work to planar graphs. It compresses long paths to bound how many interacting choices remain, then stretches edges to construct graphs whose girth grows while exact counting stays hard. [Paper (PDF)](planar-counting.pdf) · [XeLaTeX source](planar-counting.tex)

## Three counting problems

- An **independent set** is a set of vertices with no edge between any two of them.
- A **matching** is a set of edges with no shared endpoints.
- A **maximum matching** is a matching with the largest possible number of edges. The counting problem asks how many matchings attain that size.

On a planar graph with $n$ vertices and girth $g$, all three exact counts can be computed in $2^{O(\sqrt{n/g})}\operatorname{poly}(n)$ time. This is polynomial when $g$ is at least on the order of $n/(\log n)^2$. Stretched grid graphs attain the corresponding treewidth bound. Optimal counting times remain open. [Planar separator theorem](https://doi.org/10.1137/0136016)

For each fixed $0<\alpha<1$, exact counting remains #P-complete on planar bipartite graphs with vertex degrees 2 or 3 and $g>n^\alpha$. The hardness results of Vadhan and of Xia, Zhang, and Zhao provide starting instances. The reductions stretch edges to make girth grow with graph size and recover the source answers from residues. [Vadhan](https://doi.org/10.1137/S0097539797321602) · [Xia, Zhang, and Zhao](https://doi.org/10.1016/j.tcs.2007.05.023)

## New result on biconnected query graphs

The query graph can also be **biconnected**, while remaining planar and bipartite, having vertex degrees 2 or 3, and satisfying $g>N^\alpha$. For connected source graphs, a single query suffices to recover the exact number of maximum matchings. A second reduction uses several primes and keeps $N/g$ for each query graph within nine times the source size. A simple 3-connected planar bipartite graph has girth at most 4. [Follow-up paper (PDF)](biconnected-counting.pdf) · [Source](biconnected-counting.tex)

The verifier checks nine two-terminal gadget configurations, complete recovery for eight source graphs, and 20 connected planar bipartite subcubic graphs on at most six vertices. The high-girth star example produces a query graph with 30,946 vertices and girth 254, from which it recovers the three maximum matchings. Lean 4 verifies the single-query residue recovery, the lower bound on the prime factors, the fact that each prime excludes at most one candidate, and the assembly of local bypasses into connectivity after a vertex is deleted. The paper constructs the planar embedding and proves the matching correspondences. [Construction](biconnected_reduction.py) · [Verifier](verify_biconnected_reduction.py) · [Results](biconnected-verification.json) · [Lean](BiconnectedRecovery.lean)

The Python verifier uses NetworkX 3.5. Run from the Math repository root.

```sh
python3 -B research/graph-counting/verify_biconnected_reduction.py | diff -u research/graph-counting/biconnected-verification.json -
lake build BiconnectedRecovery
```

## Follow-up on counting maximum matchings with one query

A one-port gadget removes every degree-one vertex and preserves recovery modulo the same number. For each fixed $0<\alpha<1$, the query graph is planar and bipartite, every vertex has degree 2 or 3, and $g>N^\alpha$. The original construction required $\ell+1$ queries for $\ell$ leaves. The new construction uses one. For a three-vertex path, the reduction goes from seven queries to one. Its query graph has 7,471 vertices and girth 50, and the remainder recovers two maximum matchings.

A second construction uses several small primes and a more compact query graph for each prime. The ratio $N/g$ of each query graph is at most $3/2$ times the sum of the source vertex and edge counts. This yields a running-time transfer theorem, so lower bounds on the source graphs can be studied independently. [Follow-up paper (PDF)](one-query.pdf) · [XeLaTeX source](one-query.tex) · [Results JSON](one-query-verification.json)

The verifier checks 15 gadget parameter settings with both boundary states, 55 source graphs, and 167 compact residue queries. Lean 4 proves exact recovery from the gadget count and reconstruction from the prime residues. The PDF proves the graph construction, counting bijections, girth, and time bounds. [Construction](leaf_caps.py) · [Verifier](verify_leaf_caps.py) · [Lean source](LeafCapResidues.lean)

The arXiv preprint by Miklós and Krész was withdrawn. Proposition 18 in the 2026 paper by Langlois-Rémillard and Müßig reproves the hardness of counting maximum matchings in general planar bipartite graphs. This follow-up uses the published result of Xia, Zhang, and Zhao as its starting point and extends it to large girth, no leaves, and a single query. [2026 paper](https://arxiv.org/html/2607.24668v1) · [Withdrawal record](https://arxiv.org/abs/2001.01493) · [Xia, Zhang, and Zhao](https://doi.org/10.1016/j.tcs.2007.05.023)

Reproduce the checks from this directory.

```sh
python3 -B verify_leaf_caps.py | diff -u one-query-verification.json -
xelatex -halt-on-error one-query.tex
xelatex -halt-on-error one-query.tex
```

Run `lake build LeafCapResidues` from the Math repository root to check the Lean proof for this paper.

## Worked examples and checks

A three-vertex path has two maximum matchings. After replacement with long gadgets, the graph has 1,063 vertices, girth 78, and 604 maximum matchings. The remainder of 604 modulo 301 is 2. A separate experiment pads every leaf to give all vertices degree 2 or 3 and recovers the same answer using counts from multiple high-girth query graphs.

The verifier checks the ordinary and maximum-matching residue formulas on all 76 labeled simple graphs on zero to four vertices. It also checks 48 gadget boundary states. Lean 4 verifies residue identities for two path constructions, coprimality, and the final modular recovery for maximum matchings. The paper gives the complete graph constructions and complexity proofs. [Verification report](verification.json) · [Python verifier](verify.py) · [Lean source](Residues.lean)

## Reproduction

Run the Python and PDF commands from this directory. The Python verifier uses only the standard library.

```sh
python3 -B verify.py | diff -u verification.json -
xelatex -halt-on-error planar-counting.tex
xelatex -halt-on-error planar-counting.tex
```

From the repository root, run `lake build Residues` after the [shared setup](../../README.md).

## Zenodo DOI

- One-Query Maximum-Matching Counting in Biconnected High-Girth Graphs · [10.5281/zenodo.24682389](https://doi.org/10.5281/zenodo.24682389)
- Counting Maximum Matchings in High-Girth Planar Graphs with One Query · [10.5281/zenodo.24682406](https://doi.org/10.5281/zenodo.24682406)
- Exact Counting in Planar Graphs of Growing Girth · [10.5281/zenodo.24682419](https://doi.org/10.5281/zenodo.24682419)

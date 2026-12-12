# Sharp Thresholds for Separated Lists on Complete Bipartite Graphs with Four Left Vertices

English · [繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](ListThresholds.lean) · [Review](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119660)

Chia Chuan Hsu · 12 December 2026

**Four six-colour lists on one side can always accommodate seventeen two-colour lists on the other.** Each pair across an edge must have at most one colour in common. At eighteen right vertices there is a counterexample. Take four disjoint sets of three colours around a cycle. Each left list is the union of the sets on two incident edges. Each pair of opposite edges gives nine right lists by taking one colour from each edge. Any choice covering all four positions uses two opposite edges, so one right list loses both colours.

## Exact results

For integers $Q\ge j\ge1$, each list has size between $j$ and $Q$. Adjacent lists intersect in at most one colour. If they intersect, their sizes must sum to at least $Q+j$. Write $T_{m,j}(Q)$ for the least right size $n$ allowing an uncolourable assignment on $K_{m,n}$. Every assignment is colourable below the threshold.

| Minimum list size | $T_{4,j}(Q)$ from Theorem 1 |
|---|---|
| $j=1$ | $1$ for $Q\le4$, otherwise $Q$ |
| $j=2$ | $\lceil Q^2/2\rceil$ |
| $j=3$ | $Q\lceil3Q^2/4\rceil$ |
| $j=4$ | $Q^4$ |
| $j\ge5$ | $\infty$ |

Theorem 2 gives $T_{m,m-1}(Q)=Q^{m-3}\lceil3Q^2/4\rceil$ and $T_{m,m}(Q)=Q^m$ for $m\ge3$ and admissible $Q$. For $j>m$ the threshold is infinite. The uniform-list separation transitions at 21 and 256 for four left vertices were recorded by [Casselgren and Eriksson, Corollary 3.3](https://arxiv.org/pdf/2509.13913v1#page=8). The proofs here are independent of that result.

Theorem 4 concerns the join of any graph on $t\ge0$ vertices with $M\ge1$ disjoint copies of $K_{m,n}$, where $n\ge1$. Set $Q=t+j$. In the ranges above, $n<T_{m,j}(Q)$ guarantees separation choosability at most $Q$ for any number of copies. The converse holds for $M\ge Q^t$. For $m=4$ and $M\ge(t+4)^t$, Corollary 5 gives the exact value

$$
t+\min\{j\in\{1,2,3,4,5\}: n<T_{4,j}(t+j)\}.
$$

The paper leaves open the minimum number of copies and does not classify $j<m-1$ for $m\ge5$.

## Verification

The paper proves the results without computation. The [Lean file](ListThresholds.lean) uses namespace `ListThresholds` with the repository's Lean 4.19.0 toolchain.

- `above_left_size` proves colourability for $j>m$. For $j=m>0$, `full_lower` proves that an obstruction requires $n\ge Q^m$, and `full_witness` constructs one for every such $n$ when $Q\ge m$.
- `short_lower` additionally proves the graph-level lower bound $n\ge Q^{m-3}\lceil3Q^2/4\rceil$ for an uncolourable assignment with $m\ge3$, $j=m-1$ and at least one left list shorter than $Q$.
- `cycle_weights` and `triangle_weights` establish nonnegative weights respecting the pair capacities and total at least $Q^2/2$ for rational class sizes in the normal forms of §§3.4–3.5.
- `cycle_sharp`, `single_edge_min` and `single_edge_sharp` verify the counts and integer optimization in §§3.1 and 4. The arithmetic estimates for shorter lists are `nonuniform_three`, `nonuniform_four` and `nonuniform_high`.

The graph classification, the probability distribution in Lemma 3 and the join proof are written arguments. The bounded checks below use exact integers and no random seed.

- [thresholds.py](thresholds.py) checks weights on 28,024 cycle tuples and 16,298 triangle tuples for $2\le Q\le20$, inferring pair constraints from support masks. It checks every left choice in the finite four-position obstructions for $Q\le10$. For root lists it checks every vector for $0\le t\le2$, $1\le j\le4$ and the 1,296 vectors at $(t,j)=(4,2)$.
- [general.py](general.py) checks every left choice for the two finite constructions of Theorem 2 with $3\le m\le6$ and $m-1\le Q\le6$, whenever $j\le Q$. [output.txt](output.txt) records both programs' output. Empty brackets in the first table mark sizes where only weights were tested.

## Reproduce

From the repository root on Ubuntu 24.04 or macOS, use the pinned Lake toolchain, Python 3.10+ with assertions enabled, and XeLaTeX. Use Ubuntu under WSL 2 on Windows.

```sh
lake build ListThresholds
bash scripts/build-papers.sh /tmp/list-papers research/separated-list-thresholds/paper.tex
cd research/separated-list-thresholds
(python3 -B thresholds.py && python3 -B general.py) | diff -u output.txt -
```

Local checks ran on Apple M2 with macOS 27.2.1 and Python 3.15.2. The original investigation was recorded as `conflict-gap-lift`, claims C012, C013 and C016. All verification inputs are included here. The paper discloses assistance from OpenAI Codex (GPT-6) in derivation, literature searches, formalization, testing, drafting and review.

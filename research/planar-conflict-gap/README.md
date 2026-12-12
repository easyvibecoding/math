# An Edge-Critical Planar Separation of Adaptable and Single-Conflict Colouring

English · [繁體中文](README.zh-TW.md) · [Preprint](paper.pdf) · [LaTeX manuscript](paper.tex) · [Review](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25119650)

**A simple planar graph on 18 vertices and 38 edges answers [Problem 4.4 of Casselgren and Eriksson](https://arxiv.org/pdf/2509.13913v1#page=10).** Its separation choosability, adaptable choosability and single-conflict chromatic number are **(3, 3, 4)**. Deleting any one edge gives **(3, 3, 3)**. Every proper subgraph admits a solution for any three-entry conflict assignment. The construction gives no lower bound on the order of other planar examples.

Figure 1 shows two rooted graphs. Take two copies of the first and one of the second and identify their roots. Each copy can rule out one of the three root choices. In the adaptable setting the larger copy must accept every root colour. A two-edge path can exclude only a pair of distinct colours, yet the other edges would force those colours to agree.

## What is checked

The [paper](paper.pdf) proves Theorem 1 by hand, including the embedding, the classification in Lemma 3 and the universal assertion after edge deletion. [Lean 4.19.0](PlanarGap.lean) checks the following statements on the intact graph under the namespace `PlanarGap`.

| Declaration | Scope |
| --- | --- |
| `compact` | The specified 38 forbidden pairs rule out every three-entry assignment. |
| `conflict_upper` | Any four-entry instance extends any prescribed root choice. |
| `separation_lower` | All 18 lists of the two-colour obstruction have distinct entries, adjacent lists intersect in at most one colour and there is no proper choice. |
| `separation_upper` | Any separated lists with at least three colours admit a proper choice. A default colour supplies an edge label when the lists are disjoint. |
| `adaptable_lower` | Explicit labels on the same two-entry lists prevent any adapted colouring. |
| `adaptable_upper` | For any colour type, lists of at least three colours and arbitrary edge labels, an adapted colouring exists. |
| `reduced_extension`, `seven_extension` | The reduced adaptable constraints can be met, and every root colour extends in the larger copy. |

The predicate `Three` lets a vertex avoid any two specified colours. The lemma `three_of_distinct` derives it from three distinct listed colours. Lean reports no axioms for the two list lower bounds, only `propext` for the single-conflict bounds, and `propext`, `Classical.choice`, `Quot.sound` for the list upper bounds.

Each row `u v a b` of [edges.txt](edges.txt) forbids the choice of local entry a at u together with b at v. The root is 0. The two copies of F use vertices 1–5 and 6–10 in the order w, a, b, c, d. The copy of H uses 11–17 in the order x, p, b, c, z, u, v.

The [checker](check.py) compares these rows with the internal tables in the paper and the Lean encoding, verifies the deletion order, and counts all extensions per copy and root choice. Each edge can be violated alone under the displayed assignment. The stronger result for arbitrary conflict pairs after deletion follows from Lemmas 2 and 4. The checker also enumerates the 300,125 reduced prescriptions, including missing restrictions. Exactly 48 fail, precisely the relabellings in equation (1). The [output](output.txt) records the counts.

## Reproduce

Use the pinned Lake toolchain, Python 3.10 or later with assertions enabled, and XeLaTeX on Ubuntu 24.04 or macOS. On Windows use Ubuntu under WSL 2. Run from the repository root.

```sh
lake build PlanarGap
bash scripts/build-papers.sh /tmp/planar-gap-papers research/planar-conflict-gap/paper.tex
cd research/planar-conflict-gap
python3 -B check.py | diff -u output.txt -
```

Release checks ran on Apple M2, macOS 27.2.1 and Python 3.15.2. All enumerations are deterministic and use the standard library. The original investigation was recorded as vibe-research topic `conflict-gap-lift`. Claims C010 and C015 give the larger rooted graph and its deletion argument. C019 gives the 18-vertex construction. All inputs needed to check the paper are included here.

# Five-line obstructions to rank-four segment representation

English · [繁體中文](README.zh-TW.md) · [Working paper](paper.pdf) · [TeX](paper.tex) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854212)

In the marked-line formulation, a vertex of the simple contact graph is a supporting line and has degree at most four. Each edge requires a marked intersection. On a constrained line the marks are partitioned into two blocks of size at most two, and either whole block may precede the other. Dobler et al. leave the corresponding non-strict rank-four, maximum-degree-two hypergraph problem open. The preceding paper in this repository reduces it to this marked-line problem and proves that all subcubic carriers are feasible. [Dobler et al., §7](https://arxiv.org/html/2411.13985v4#S7) · [Earlier line-order reduction](https://doi.org/10.5281/zenodo.24766918)

## A sharp five-line, nine-contact obstruction

Use vertices 1–5 and every edge except 12. The order blocks are:

| Supporting line | One block | Other block |
| --- | --- | --- |
| 1 | 3 | 4, 5 |
| 2 | 3 | 4, 5 |
| 3 | 1, 2 | 4, 5 |
| 4 | 1, 2 | 3, 5 |
| 5 | 1, 3 | 2, 4 |

The carrier is the planar triangular bipyramid. Normalize its triangle to lines 3: \(x+y=1\), 4: \(x=0\), and 5: \(y=0\). Let \(a_i\) and \(b_i\) be the intercepts of line \(i\in\{1,2\}\) on lines 5 and 4. The first two splits give \((a_i-1)(b_i-1)>0\), since the two intercepts are on the same side of the crossing with line 3 along line \(i\). The split on 5 gives \(a_1>0\) and \(a_2<1\). Thus \(b_2<1\). The split on 4 requires both \(b_i<0\) or both \(b_i>1\), so both are negative. It follows that \(0<a_1<1\). The meeting of lines 1 and 3 has first coordinate \(c=a_1(b_1-1)/(b_1-a_1)\) and \(c-1=b_1(a_1-1)/(b_1-a_1)\). These give \(0<c<1\), contradicting the split on 3. This proof is independent of the finite enumeration.

At most four lines give a subcubic carrier. For a carrier with at most eight edges, peel vertices of degree at most two. Every removed line can be reinserted by choosing one mark in the prescribed open interval on each of up to two lines. A remaining min-degree-three core then has at most five vertices. The only possible core with five vertices and eight edges is \(K_5\) minus a matching of size two. All 243 fully split prescriptions of that core have exact rational witnesses in the catalogue. The five-line, nine-contact obstruction is therefore sharp in both counts.

The 18 infeasible prescriptions on the triangular bipyramid are two classes of sizes 12 and 6 after relabelling. The working paper gives a normalized-coordinate proof for each representative.

## Planarity and the exact finite catalogue

Planarity of the contact graph and planarity of the split incidence graph impose different requirements. To make the latter, replace a constrained vertex by two adjacent half-vertices and attach each block to its own half. The canonical hypergraph incidence graph results by subdividing contact edges and drawing two internally disjoint length-two paths in place of each private link. These operations preserve planarity. In a planar carrier rotation, a split is allowed precisely when each block occupies an interval in the cyclic rotation. All realizable and unrealizable counts below refer to labelled, fully constrained prescriptions.

| Carrier | All prescriptions | Rationally realizable | Planar split incidence | Unrealizable with planar split incidence |
| --- | ---: | ---: | ---: | ---: |
| Triangular bipyramid | 243 | 225 | 72 | 0 |
| Octahedron | 729 | 595 | 64 | 0 |
| Octahedron minus an edge | 729 | 727 | 144 | 0 |
| \(K_5\) minus a size-two matching | 243 | 243 | 162 | 0 |

Every marked-line instance on at most six supporting lines whose split incidence graph is planar is realizable. To see exhaustiveness, work componentwise and peel vertices of degree at most two. On five vertices the complement of a min-degree-three core is a matching. On six vertices, the complement has minimum degree one and maximum degree two, so it is a union of paths and cycles, with component sizes 6, 4+2, 3+3 or 2+2+2. The certificate tests all eight six-vertex possibilities. A free vertex may be given a compatible split by using a planar rotation. The realizable layouts require marked incidences and block separation; they may have additional geometric crossings.

The negative certificate is exhaustive: a generic sweep of any actual six-line arrangement is among 292,864 adjacent-swap sequences, with 908 distinct lists of per-line crossings at a fixed initial order. All label permutations are included through the carrier's automorphisms. The positive certificate checks rational line equations for every achievable projection to each carrier. Planarity uses all cyclic rotations and the face permutations, retaining those of Euler characteristic two. [Felsner–Weil sweeps](https://doi.org/10.1016/S0166-218X(00)00232-8)

Chalopin and Gonçalves represent planar graphs by segment intersections, with the order of intersections chosen by their construction. Here the input fixes the two blocks on each supporting line. Gonçalves's earlier planar linear hypergraph counterexample concerns segments meeting only at common marked vertices and uses a marked vertex of degree three. Dobler et al. also study a crossing-free variant. The present finite theorem concerns maximum hypergraph vertex degree two and allows geometric crossings and overlaps as in the rank-four reduction. [Segment intersection representations](https://hal.science/lirmm-00395364) · [Gonçalves's construction](https://www.lirmm.fr/~goncalves/pmwiki/uploads/counter.pdf) · [Dobler et al., §5](https://arxiv.org/html/2411.13985v4#S5)

## Replay

`five_lines.py` is reused directly from the existing line-order project. Its content matches the file at commit `2aae797f844c8e862bb5ace7b43789b89df73e2f`. From this directory, run:

```sh
set -eu
replay=$(mktemp -d)
source=../../rank-four-segment-orders/five_lines.py
python3 -B check.py "$source" --witnesses "$replay/witnesses.json" > "$replay/results.json"
diff -u results.json "$replay/results.json"
cmp six-line-witnesses.json "$replay/witnesses.json"
```

The upper bounds on possible orders use the discrete exhaustive check. From the repository root, run `lake env lean -DwarningAsError=true research/value-ranked-extensions-2026-12-03/segments/FiveLineObstruction.lean` with Lean 4.19 to check the normalized-coordinate contradictions. The finite result leaves incidence-planar carriers with seven or more lines and the general rank-four complexity classification open.

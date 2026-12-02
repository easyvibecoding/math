# Rank-two phases and a three-path obstruction

English · [繁體中文](README.zh-TW.md) · [Lean 4](RankTwoTheta.lean) · [Raw verification](verification.json)

For positive specified diagonal entries $d_i$ and feasible specified edge entries $g_{ij}$, the normalized complex ratio of two planar vectors must be one of
$$
 z_{ij}=\frac{g_{ij}+i\sigma_{ij}\sqrt{d_i d_j-g_{ij}^{2}}}{\sqrt{d_i d_j}},
 \qquad z_{ji}=\overline{z_{ij}} .
$$
One joint sign assignment has to satisfy all fundamental cycles of a spanning forest. Necessity is telescoping. For sufficiency, multiply the directed tree phases from each root, then check the nontree edges via their fundamental cycles. Zero diagonal vertices are necessarily zero vectors and can be discarded after testing their incident entries. This is the oriented-phase form of the cycle-sign condition in [Eisenberg-Nagy, Laurent and Varvitsiotis, Lemma 3.2 and equation (12)](https://optimization-online.org/wp-content/uploads/2012/03/3413.pdf#page=11).

## Two regression cases

- The complete graph on four vertices, with unit diagonals and off-diagonals $-1/2$, passes all seven simple cycles separately. Exhausting the 64 joint sign choices finds none. In fact the all-ones quadratic form is $-2$, so no PSD completion of any rank exists.
- The stronger example has three internally disjoint two-edge paths between two terminal vertices. Every simple cycle separately realizes in dimension two, and the whole graph really does admit a PSD completion, of rank three.

| Path | Two edge correlations | Possible terminal dot products in dimension two |
| --- | --- | --- |
| A | $(4/5,4/5)$ | $\{7/25,1\}$ |
| B | $(0,24/25)$ | $\{-7/25,7/25\}$ |
| C | $(3/5,3/5)$ | $\{-7/25,1\}$ |

For unit vectors, a middle vertex can be fixed to $(1,0)$. The two endpoints then have first coordinates $a,b$ and second coordinates with prescribed magnitudes, giving $ab\pm\sqrt{(1-a^2)(1-b^2)}$. Any two ordered unit-vector pairs with the same dot product are related by an orthogonal map, including the parallel cases. Hence a family of paths is jointly realizable in dimension two exactly when their terminal sets have a common value. The displayed sets intersect pairwise but not all together. A rank-three witness takes terminals $(1,0,0),(7/25,24/25,0)$ and interiors $(4/5,3/5,0),(0,1,0),(3/5,9/20,\sqrt7/4)$. Its Gram matrix is rational.

To find a common value, retain at most two candidates from the first path and test them against subsequent sets. An empty answer has a witness of at most three paths, consisting of the first path and one path excluding each of its two candidates. The example shows that three can be necessary. For rational edge data, a nonsquare expression $c\pm\sqrt r$ determines $c$ by its quadratic trace, and then determines $r$ and the sign. This makes the comparisons exact even for nonrational candidate values. With $m=16,128,1024$ paths, the regression uses 45, 381 and 3,069 candidate comparisons against 120, 8,128 and 523,776 possible simple cycles respectively. This algorithm is for families of two-edge paths, not all graphs.

## What transfers to Craig's phases

Multiplication with orientation transfers. A per-edge real part does not. For a primitive cube root $w$, the triples $(w,w,w)$ and $(\bar w,w,w)$ have the same edgewise real parts but holonomies $1$ and $w$. Even a tiny loop residual need not vanish. The rational phase $(999999+2000i)/1000001$ has squared distance $4/1000001$ from 1. A Craig plaquette admissibility check must not be replaced by a flatness test. See [Craig, equations (11)–(13), (160) and (164)–(166)](https://arxiv.org/html/2610.09093v1#A2).

## Replay

From the repository root:

```sh
python3 -B research/verification-representations/phases/verify_phases.py | diff -u research/verification-representations/phases/verification.json -
lake build RankTwoTheta
```

Lean checks the planar terminal alternatives and the fixed obstruction, not the entire Python search or a general-purpose completion algorithm.

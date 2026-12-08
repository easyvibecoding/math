# Smoothness and stresses of finite orthogonality graphs

English · [繁體中文](README.zh-TW.md)

[Proof note](note.pdf) · [TeX](note.tex) · [Lean 4](StressPropagation.lean) · [Exact examples](evidence.json)

**Finite planar bipartite graphs cannot force an irrational field extension by real distinct-ray realizability.** A realizable graph has no four-cycle, so it has girth at least six in the bipartite case. A planar graph of girth at least six is 2-degenerate by the facial length and Euler bounds. Every nonempty edge-only or faithful projective realization scheme of a 2-degenerate graph is smooth and rational. Sequentially placing the next ray gives a projective bundle for its zero, one, or two earlier neighbors. The remaining restrictions are open. Over the rationals one can clear denominators to get integral homogeneous representatives.

A second bound applies to **all connected subcubic graphs**, including cubic nonplanar graphs. The edge-equation Jacobian has row-corank at most one at every distinct-ray realization. The local scheme is smooth or a hypersurface, excluding singularity types of embedding codimension at least two up to smooth equivalence. At degree four, the row-corank can be arbitrarily large. Joining faithful cubic Pappus copies by bridges gives one independent stress per copy, and a common rotation on one side of a bridge shows every stress vanishes on that bridge. The equations may be redundant, so the examples leave actual degree-four singularity universality unsettled.

## Convention and source audit

| Setting | Established input to this note |
| --- | --- |
| Finite zero-edge PSD, unit diagonal, rank at most three | This is weak edge orthogonality over the reals with repeated rays permitted. At maximum degree three, only a $K_4$ component is an obstruction. The prior 4-regular clique-number-three hardness also holds for exact rank three. The direction-copy gadget identifies terminal rays. [Pinned manuscript and source](https://github.com/easyvibecoding/math/tree/7ea966642d990731ca0bcf60fe374308d228fc4e/research/degree-four-psd) |
| Finite edge-only and faithful projective embedding | The existing projective hardness holds on connected bipartite four-cycle-free graphs. The printed distinct-vector wording, the cited direction-injective interpretation, and faithfulness on nonedges are separate conventions. The finite universality theorem for that class leaves the additional degree restrictions to be checked. [CG-Open16 and CG-Open15](https://arxiv.org/html/2407.18006v1) · [Original cited definition](https://people.mpi-sws.org/~joel/publications/ks11.pdf) · [Orthogonal embeddability](../../orthogonal-embeddability/README.md) · [Realization spaces](https://hexagonmath.org/2612.00181v1) |
| Countable degree thresholds | Compactness and computable-index $\Sigma^1_1$-completeness concern countable inputs. [Existing proof](../../bounded-degree-orthogonality/paper.tex) |
| Local differential method | Berman et al. develop the projective incidence Jacobian and exhibit the Pappus stress. Our calculations transport this example to explicit faithful orthogonality rays. The note derives the subcubic local-ring bound, the planar consequence, and the degree-four bridge family. [Primary projective rigidity study](https://arxiv.org/html/2503.07228v1#S7) |

The four-cycle itself separates conventions. In cyclic order, $e_1,e_2,e_1,e_2+e_3$ have real Gram rank exactly three and give nonzero dot products on both nonedges. The same graph has no three-dimensional direction-injective representation because the two common perpendicular rays must coincide.

The 1-subdivision of any finite simple graph has a faithful rational realization with the explicit vectors $p(t)=(1,t,t^2)$ and $n(a,b)=(ab,-a-b,1)$. Replacing every edge by a positive even-length path preserves this existence result, so uniform even subdivision cannot transfer nonrealizability to large girth. This gives positive planar or high-girth examples. The note leaves recognition in the remaining bounded-degree classes, algebraic forcing on nonplanar degree-four graphs, and degree-four universality outside the planar large-girth exclusion for further verification.

## Exact replay

Run from the repository root with Python 3.10 or later and the pinned Lean 4.19.0 toolchain.

~~~sh
d=research/six-track-screening-2026-12-03/orthogonal-degree
python3 -B "$d/verify.py" | diff -u "$d/evidence.json" -
lake env lean -DwarningAsError=true "$d/StressPropagation.lean"
~~~

| Graph | Edges | Exact Jacobian rank | Row-corank |
| --- | ---: | ---: | ---: |
| Pappus, maximum degree 3 | 27 | 26 | 1 |
| Two Pappus copies joined by one bridge, maximum degree 4 | 55 | 53 | 2 |
| 1-subdivision of $K_4$, maximum degree 3 | 12 | 12 | 0 |

The first two exact cases check faithful distinct rays, connectivity, bipartiteness, no four-cycles, vector equilibrium, and stress dimension. The bridge example also checks that both stress vectors vanish on the bridge. Lean checks the local deduction from independence, propagation on reachable edges, and proportionality. The geometric arguments and local algebra in the note remain handwritten proofs. Replays were checked locally on macOS arm64.

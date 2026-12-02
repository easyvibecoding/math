# How many edge failures reveal a hidden weight?

English · [繁體中文](README.zh-TW.md) · [Zenodo collection DOI](https://doi.org/10.5281/zenodo.24756519)

For every threshold \(k\ge2\), there is a family on one public planar
topology with \(n\) independently chosen hidden weights. Queries are
allowed to delete **any** edges. With fewer than \(k\) deletions, the
whole response table for a fixed-terminal distance and the entire
minimum spanning forest weight stays independent of those weights.
With \(k\) deletions, **each** of the two query types has exactly
\(W^n\) response classes for \(W\) possibilities per weight. In
particular, two deletions can raise the exact storage requirement from
zero to \(n\) bits on a cubic planar family with two possible weights.
[Working note](note.pdf) · [Exact replay ledger](results.json)

## The construction

Take \(n\) disjoint copies of \(K_{2,k}\) with two poles \(u_i,v_i\).
Its \(k\) length-two branches use unit edges. Add the edge \(u_iv_i\)
with hidden length \(w_i\in\{3,\ldots,W+2\}\). Pick two distinct
middle vertices \(a_i,b_i\) as ports and link \(b_i\) to \(a_{i+1}\)
by one unit bridge. Fix terminals \(a_1,b_n\). Separate planar
drawings can be connected by these bridges. The maximum degree is
\(k+1\).

Fewer than \(k\) deletions leave an intact length-two branch at each
cell. A surviving hidden edge then has a shorter replacement walk and
has both endpoints in the same unit-edge component. A shortest path
cannot use it, and Kruskal excludes it. Hence all responses to each
named deletion set are independent of the weights, even if some public
bridges or branches have failed.

For cell \(i\), delete one edge from each of its \(k\) branches,
leaving \(a_i\) attached to \(u_i\) and \(b_i\) attached to \(v_i\).
All other cells and bridges stay intact. Writing \(N=n(k+2)\), the
resulting distance and forest weight are
\[
  3n-1+w_i,\qquad N-2+w_i.
\]
Either reveals \(w_i\). Packing the \(n\) digits gives the matching
upper bound of \(\lceil n\log_2 W\rceil\) bits. Here the code is the only
input-dependent retained state. Each query deletes edges afresh from
the same base graph. The public topology can be used by the fixed
decoder without being counted as private storage.

The graph is subcubic when \(k=2\). To make it cubic, attach a new
unit bridge at each of its two degree-two terminals to the subdividing
vertex of a fresh \(K_4\) with one edge subdivided. The two caps have
only public weights. They preserve the response partition, and all
their edges are also eligible for failure.

## Exact approximate storage

For \(k\le B<2k\) deletions, let \(\varepsilon\ge0\) be a uniform additive
error for finite numerical answers. The decoder may output real estimates.
Unreachability and the number of forest components are reported exactly.
The minimum number of codes is
\[
  \left\lceil\frac{W}{\lfloor2\varepsilon\rfloor+1}\right\rceil^n.
\]
For the lower bound, choose a product packing of weights with step
\(\lfloor2\varepsilon\rfloor+1\) in each coordinate. A query revealing a
coordinate where two packed inputs differ makes their allowed answer
intervals disjoint. For the upper bound, store the bin of each weight in
consecutive blocks of this width. Decode at bin midpoints. By disjointness
of the public branches across cells, any query in this range can expose
at most one weight. A given numerical answer is therefore either
public or a public constant plus that weight. If the numerical output
must be an integer, use width \(2\lfloor\varepsilon\rfloor+1\) instead.

At \(B=2k\), two cells can be exposed together. For \(n=W=2\) and real
error \(1/2\), the inputs \((3,3)\) and \((4,4)\) then differ by \(2\)
in both answers, so one code fails. Two codes suffice by grouping
\((3,3),(3,4),(4,3)\) together and leaving \((4,4)\) alone. In the first
group every finite query has scalar width at most \(1\), and a midpoint
decoder is valid.

There is an exact characterization for every budget \(B\). Let
\(r=\min(n,\lfloor B/k\rfloor)\), and write \(T_r(z)\) for the sum of
the \(r\) largest positive entries of \(z\), padding with zeros.
The maximum scalar discrepancy between weight vectors \(x,y\) is
\(\max(T_r(x-y),T_r(y-x))\) for either interface. A query can sum the
weights over at most \(r\) exposed cells, and the revelation queries
can expose any chosen subset of at most \(r\) cells. Consequently the
optimal number of real-additive codes is the chromatic number of the
finite graph joining vectors whose discrepancy exceeds \(2\varepsilon\).
A color class of permissible diameter admits a midpoint for the scalar
range of every query. The explicit product count above solves the
case \(r=1\).

## Edge identities carry different information

For any deletion set, a surviving hidden edge is either dominated by a
length-two public path or is a bridge. In the latter case every feasible
terminal path either uses that edge or avoids it according to connectivity
alone. All remaining path comparisons reduce to counting public unit edges,
with a fixed tie order on public identifiers. The chosen path edge sequence
therefore needs no hidden-weight bits. For an MSF, all selected unit edges
can be chosen in a public tie order before processing any hidden edges.
Every surviving hidden bridge is then selected and every dominated edge is
excluded. The sorted set of selected IDs also needs zero bits. This is a
statement about output identifiers rather than their weights or the
weight-sorted processing order.

## Relation to prior work

Demetrescu et al. use one-failure distance responses to recover unknown
weights by varying the destination. Duan and Ren study general exact
multi-edge-failure distance oracles. Bilò et al. study a sensitivity
oracle reporting changes in MSF edge membership under a batch of edits.
Our count fixes both terminals, one public planar topology, and named
deletions on all edges. It gives a sharp activation threshold for
private weight information and separates numerical and combinatorial
outputs on the same family.
[Demetrescu et al., §8](https://www.cs.utexas.edu/~vlr/papers/sicomp08.pdf#page=17) ·
[Duan and Ren](https://arxiv.org/abs/2111.03360) ·
[Bilò et al.](https://doi.org/10.4230/LIPIcs.STACS.2016.18) ·
[Earlier sparse-representation note](../../six-track-screening-2026-12-03/sparse-representations/README.md) ·
[Range minimum spanning forest study](../../range-spanning-forest/README.md)

## Replay

Python compares the formulas against independent Dijkstra and Kruskal
enumerations, checks the representative bins and two-cell counterexample,
and tests the optional cubic caps. Lean verifies the surviving-branch
and two-cell budget inequalities, exact coordinate-code and additive
packing lower bounds, and midpoint error. The topology and graph
decomposition arguments are in the working note.

~~~sh
topic=research/six-track-followups-2026-12-03/sparse
python3 -B "$topic/verify.py" --check "$topic/results.json"
lake env lean -DwarningAsError=true "$topic/FailureDepth.lean"
~~~

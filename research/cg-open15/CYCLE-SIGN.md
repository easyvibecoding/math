---
title: Real Recognition by a Sign Change in Cycle Closure
subtitle: A high-connectivity class of geometric 3-configurations
author: Chia Chuan Hsu
date: 5 December 2026 (revised companion)
---

## Abstract

Let \(G\) be a connected simple cubic bipartite graph of girth
\(g\geq8\) and cyclic edge connectivity \(\lambda_c\geq5\).
The existence of a faithful real point-line realization with
independent incidence gradients is in \(\mathrm{RP}\).
The same algorithm decides faithful real realizability without
the gradient condition when \(\lambda_c>g/2\).
Together with the small-cut theorem, this decides all inputs of
girth eight or ten, and all inputs of girth twelve except the
cyclic-connectivity-six class. A graph with a stress-free drawing has one over a real field of
degree at most two. The same field bound applies to the complete
recognition classes described here.

The later cycle-motion argument removes the component-count
restriction for every girth at least eight. The determinant
switch and identity test from this note are its algorithmic
ingredients. [Triangle-free recognition and the girth-twelve case](CYCLE-FLEX.md)

OpenAI Codex assisted with the mathematical derivations, Lean
formalization and exact replays. [Source and companion manuscripts](https://github.com/easyvibecoding/math/tree/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/cg-open15)

Schaefer, Cardinal and Miltzow list the unrestricted cubic
recognition problem as CG-Open15. Boben, Grünbaum, Pisanski and
Žitnik studied exact geometrical realizability of small triangle-free
configurations. Alazemi and Betten enumerate the abstract types
at larger sizes. The incidence Jacobian and its
row dependencies are the projective rigidity matrix and
self-stresses of Berman and collaborators. The result here uses
cyclic cuts to find a real two-root region for a polynomial identity
test and to regularize the remaining identity return maps.
[Compendium](https://arxiv.org/pdf/2407.18006#page=88) ·
[Small triangle-free configurations](https://doi.org/10.1007/s00454-005-1224-9) ·
[Triangle-free enumeration](https://doi.org/10.3390/math13243938) ·
[Projective rigidity](https://arxiv.org/abs/2407.17836)

**Theorem 1 (Sign-switch recognition).** For a connected simple
cubic bipartite graph of girth \(g\ge8\) and minimum cyclic-edge-cut
size \(\lambda_c\ge5\), the existence of a faithful real drawing with
independent incidence gradients is in \(\mathrm{RP}\).
If \(\lambda_c>g/2\), the same algorithm decides whether a faithful
real drawing exists, with no stress-free condition. Every connected
simple four-cycle-free cubic bipartite graph admitting a faithful
stress-free drawing has a faithful stress-free drawing over a real
field of degree at most two over \(\mathbb Q\). Thus the same field
bound applies to yes-instances of the full recognition under the
strict cut inequality.
Here \(\lambda_c=+\infty\) when there is no cut with a cycle on both sides.
Sections 1--3 prove the field claim and the stress-free decision bound.
Sections 4--5 give the additional existence argument.

## 1. Closing a cycle and detecting a stress

A faithful realization uses distinct projective points and
distinct projective lines, with point-line incidence exactly on
graph edges. A finite real projective realization can be placed in
an affine chart. If a drawing has no self-stress, its incidence
Jacobian has independent rows. At a vertex, any two incident
gradient rows are independent in two local projective coordinates.
Indeed two coincident directions there would be the same incident
object. At a cubic vertex the local dependence coefficients \(c_{v,e}\)
are all nonzero and unique up to scale. A global stress propagates
by the ratios \(c_{v,e}/c_{w,e}\) on oriented edges \(v\to w\).
The product is one on all cycles precisely when a global stress
exists. This follows by propagation from one vertex along a
spanning tree. [Local stress calculation](STRESS.md)

For a chordless cycle \(C=(P_0,L_0,P_1,L_1,\ldots)\) write \(A_i\)
for the outside line through \(P_i\) and \(B_i\) for the outside
point on \(L_i\). With the outside drawing fixed, project from
\(A_i\) through \(B_i\) onto \(A_{i+1}\). Each projection is
invertible since a collinearity \(B_i\in A_i\) or
\(B_i\in A_{i+1}\) would give a four-cycle. The return is a
projectivity of \(A_0\), represented by a matrix \(M\).
Its fixed directions satisfy a binary quadratic. The remaining
faithfulness conditions are nonvanishing polynomial guards in the
initial direction. [Cycle closure and guards](NOTES.md)

At a faithful fixed direction, keep the exterior fixed. On every
cycle vertex the tangent of its one outside incidence is
one-dimensional. Let its coordinate be \(z_v\), and let \(a_{v,e}\)
be the derivative of a cycle incidence \(e\) in that coordinate.
Both coefficients at an edge are nonzero. The edge transports
\(z_v\) to \(-a_{v,e}z_v/a_{w,e}\), since the incidence derivative
must vanish. At a vertex the local dependence restricted to this
tangent gives

\[
c_{v,e_{\mathrm{in}}}a_{v,e_{\mathrm{in}}}+
c_{v,e_{\mathrm{out}}}a_{v,e_{\mathrm{out}}}=0.
\]

Multiplying the transport around \(C\) gives the derivative of
the projective return at the fixed direction. It is the inverse
of the stress propagation product on \(C\). In a basis starting
with that direction, the return matrix is upper triangular with
nonzero diagonal \(\alpha,\beta\). The derivative is
\(\beta/\alpha\), and the fixed direction is simple exactly
when this is different from one.

It follows that a faithful drawing is stress-free precisely when
some cycle in a minimum-length cycle basis has a simple fixed
direction. A binary cycle basis detects the signs of the
propagation products. The oriented incidence vectors of such a
basis are independent over the reals, since a minor nonzero
modulo two is also nonzero over the reals. They therefore test
the sums of the logarithms of the absolute values as well.
A minimum-length cycle basis is computable in polynomial time.
Each of its cycles is isometric, meaning that its distance
between any two of its vertices agrees with their graph distance.
Otherwise take a shorter path between two cycle vertices and split
it at its visits to the cycle. At least one segment is shorter than
the cycle distance between its ends, by the triangle inequality
for cycle distance. This segment has interior disjoint from the
cycle and is shorter than both cycle arcs. The two new cycles are
shorter and their binary sum is the old cycle. At least one lies
outside the span of the other basis elements, so replacing the old
cycle contradicts minimum total length.
[Horton's cycle-basis algorithm](https://doi.org/10.1137/0216026)

In any connected simple four-cycle-free cubic bipartite graph, the preceding
stress-free condition already gives a quadratic-degree bound.
Parametrize the exterior of a simple-root cycle by peeling
vertices of degree at most two. Every outside component has
a deficiency, so the peeling is complete. Its joins, meets
and freely chosen pencil parameters attain every faithful exterior
up to scaling. The simple root and its strict guards persist near
the given parameters. Choose nearby rational parameters and take
the corresponding root of the rational quadratic. Thus every
graph admitting a stress-free real drawing admits such a drawing
over a real field of degree at most two.

## 2. Drawing an exterior with one new incidence

We use the following consequence of \(\lambda_c(G)\geq5\).
Let \(S\) be a subset of vertices whose complement contains a
cycle. Let \(H\) be the induced graph on \(S\) together with at
most one extra edge between opposite types. If \(H\) is subcubic
and four-cycle-free, it has a faithful rational drawing.

First \(H\) is two-degenerate. A cubic component in \(H\) would
have boundary zero or two in \(G\). Boundary zero contradicts
connectedness of \(G\). At boundary two the component has a
cycle in \(G\) and its complement contains the given cycle.
This contradicts cyclic edge connectivity. Thus every component
has a deficiency and admits the degree-two peeling order.

In the reverse order draw each vertex while retaining strict
guards on earlier vertices. With at most one earlier neighbour
the free choice can avoid finitely many forbidden objects.
With two earlier neighbours form their join or meet. A
coincidence with an earlier object of the same type would give
a four-cycle, since the earlier drawing was faithful.

Suppose the new object \(u\) also meets an undesired earlier
object \(v\). Temporarily add that incidence as a second extra
edge. If its derivative vanishes on the tangent to the prefix
incidences, it is a linear combination of their rows. This
gives a row dependence with a nonzero coefficient on \(uv\).
Let \(W\) be the component of the prefix minus \(v\) containing
\(u\). All its vertices have degree at most three in the
temporarily augmented drawing. The local three-incidence rule
forces the coefficients to propagate through \(W\) with every
vertex saturated. Each vertex of \(W\) therefore has three
neighbours in \(W\cup\{v\}\) in the augmented graph. Since the
graph is simple and bipartite, each part of \(W\cup\{v\}\)
has at least three vertices. In particular, \(|W|\geq5\).

Let \(s\leq3\) be the number of original edges from \(W\) to \(v\).
These are all the original edges leaving \(W\) inside the
prefix. By saturation, the number of original
edges leaving the prefix at \(W\) is exactly the number of extra
edge endpoints in \(W\). The temporary edge contributes one,
and the original extra edge contributes at most two. Thus
\(|\partial_G W|\leq s+3\leq6\). A forest on at least five vertices in a
cubic graph has at least seven outgoing edges. Hence \(W\)
contains a cycle. If \(s\leq1\), the cut around \(W\) has size
at most four. If \(s\geq2\), include \(v\) in that side of the
cut. The new cut size is at most
\((s+3)+(3-2s)=6-s\leq4\). The other side still contains the
given cycle in both cases. This contradicts \(\lambda_c\geq5\).

Every undesired incidence at this step can therefore be moved
away to first order. The prefix incidence equations have full
row rank at the current drawing by propagation to a deficient
vertex. This argument uses the distinctness of the drawn objects,
including when there are extra incidences. The implicit function
theorem realizes any tangent motion. Choose a motion outside
the finitely many kernels of the undesired incidence derivatives,
then take a small displacement. This completes the induction.
The polynomial peeling parametrization and strict guards allow
a rational choice.

## 3. Two real roots and polynomial identity testing

Take any isometric cycle in \(G\), and let \(H\) be its exterior.
Its ports are the neighbours of the cycle in \(H\). They are all
distinct, since a repeated port would give a length-two shortcut
between same-parity cycle vertices and then a four-cycle. There
are no edges between ports. An edge would give a length-three
outside path between its cycle anchors, so isometry and parity
would give a cycle of length four or six.

Add the incidence \(B_0\in A_0\) to \(H\). The two endpoints have
degree two in \(H\). The added edge cannot give a four-cycle,
since that would give a length-three path in \(H\) between its
endpoints. Together with the length-three path through \(P_0,L_0\)
this would be a six-cycle in \(G\). Section 2 supplies a faithful
exterior with precisely this extra incidence and with no other
extra ones. The augmented incidence equations have full row rank.
Removing the added edge allows a smooth motion on which its
defining evaluation changes sign, while all other strict guards
stay valid.

For the map \(F(u)=A'\times(B\times u)\), the exact area identity is

\[
F(u)\times F(v)=(A'\cdot B)\bigl(B\cdot(u\times v)\bigr)A'.
\]

Starting with \(u\times v\) proportional to \(A_0\) and applying
the identity around the cycle gives

\[
\det M=\prod_i (A_i\cdot B_i)(A_{i+1}\cdot B_i).
\]

The same basis is used for the incoming and returning directions.
The right side has a single vanishing factor at the augmented
exterior, so on one side of the motion \(\det M<0\).
The fixed-direction discriminant is
\((\operatorname{tr}M)^2-4\det M>0\) there. Hence a nonempty
open set of faithful drawings of the original exterior has
two simple real roots. The peeling parameterization attains
every such exterior up to scaling. Its inverse image is open
and nonempty in the space of free exterior parameters,
restricting to the open set of nonzero representatives.
The sign is independent of the chosen plane basis and of
nonzero rescalings of the homogeneous data.

For the algebraic test, express the exterior by polynomial
peeling circuits. Try each of the three entries of \(A_0\)
as a nonzero coordinate pivot to construct a basis on
\(A_0\). For each pivot, try three different directions at
infinity, given by the two basis rays and the ray of their
sum. A nonscalar return has at most two fixed directions.
Choosing an infinity which is not fixed makes the leading
coefficient of the fixed quadratic \(q(t)\) nonzero. For each
vector guard \(g(t)\) from the cycle construction use
\(\sum_j g_j(t)^2\) as a scalar guard. Its zeros on real
directions give exactly the forbidden configurations for
that guard. Form the product of the scalar guards
modulo \(q(t)\).

The remainder has degree at most one in \(t\). At each
step multiply the previous remainder by one next guard and
reduce. Each guard has degree at most two before squaring,
so the intermediate product has degree at most five. Use
\(A t^2\equiv -Bt-C\pmod{q(t)}\) for \(q(t)=At^2+Bt+C\).
Multiplying by a bounded power of \(A\) before each reduction
gives polynomial coefficient circuits and, where \(A\ne0\),
only rescales the true remainder by a nonzero factor. Include
the chart pivots, denominator factors, leading coefficient
and exterior guards as nonzero factors of each tested
polynomial. These are polynomial-size integer arithmetic
circuits.

Fix a chart and a tested polynomial that is nonzero.
Its nonzero set meets the open two-real-root region in
parameter space. At that specialization the same chart is
valid, including its finite quadratic, by the included
factors. The linear remainder cannot vanish at both real
roots. At one root the guard product is nonzero and the
resulting faithful drawing has a simple root.
Conversely any faithful placement with a nonscalar return gives
a nonzero tested numerator for some chart, by evaluating the
remainder at its accepted root. This converse also works for
a repeated root. Polynomial identity testing gives the
one-sided randomized test in polynomial bit time. Once the
denominators are cleared no modular division is required.
A nonzero modular evaluation proves nonidentity over the
integers and the identity test controls the chance of missing
a nonzero circuit.
[Peeling coordinates](NOTES.md#1-two-degeneracy-gives-an-identity-test) ·
[Circuit construction, explicit trial bound and bit cost](CYCLE-FLEX.md#5-the-recognition-algorithm-and-its-bit-complexity)

Testing the polynomially many isometric basis cycles now
decides existence of a stress-free faithful drawing on the full
class \(g\geq8,\lambda_c\geq5\). It also accepts any instance
with some faithful nonscalar return on one of the tested cycles.

## 4. Perturbing an identity return

Fix a faithful drawing with scalar return on an isometric cycle
and keep its exterior. The moving points and lines on the cycle
are projectively parametrized by one initial direction \(t\).
Every direction off a finite forbidden set gives a faithful
extension. Let \(J_0,J_1\) be the blocks of the exterior
Jacobian for the nonport and port coordinates, respectively.
The allowed first-order port motions form a subspace \(U\) of
the unrestricted port tangent space \(V\), with annihilator

\[
U^\perp=J_1^{\mathsf T}\ker J_0^{\mathsf T}.
\]

The exterior is smooth by degree deficiency, so these tangent
motions are attained by real curves. Write \(D:V\to
\mathfrak{pgl}_2(\mathbb R)\) for the derivative of the return in
projective matrix coordinates. If \(D\) is nonzero on \(U\),
choose such a motion and a valid \(t\) where its projective
vector field is nonzero. Move the exterior and follow the cycle
from \(t\) with the last incidence omitted. The first derivative
of that last incidence is nonzero. That row is independent of
the others at the starting full drawing. Since a nonzero
stress has nonzero coefficients on all edges, this choice of
\(t\) gives a stress-free faithful drawing. Section 3 then
detects it by a simple root in the cycle basis.
Here the closing incidence is the evaluation of the last
line on \(P_0\). Its restriction to \(A_0\) is a nonzero
linear form vanishing at the returned point. In a local
chart it is a smooth nonzero multiple of the fixed-direction
determinant, so the two tests have the same first-order
nonvanishing at the closing direction.

Here are graph conditions ensuring \(D|_U\ne0\).
Let the core be the exterior with the ports removed. Each
core component has at most one local stress multiplier in
\(\ker J_0^{\mathsf T}\), by propagation along its vertices.
When the multiplier exists all its coefficients on boundary
edges are nonzero. Its image under \(J_1^{\mathsf T}\) is a
covector \(h_K\) for core component \(K\). These covectors
are independent, because the full exterior Jacobian has
independent rows.

At each port \(r\), \(D\) on its two independent coordinates
has rank two. Its image is the space of projective vector fields
fixing one special direction \(s_r\), expressed in the common
initial parameter. For a center, the special direction is the
intersection of the two carrier lines. In coordinates in
which they have common first axis and the center is
\((a,1,c)\) with \(c\ne0\), the projectivity matrix is
\(\left(\begin{smallmatrix}1&-a\\0&-c\end{smallmatrix}\right)\).
Both independent projective variations fixing the first axis
occur as \(a,c\) vary. At a line port use the dual construction.
The common parameter can be changed to any cycle point or
cycle line by projective conjugation. The derivative of the
change of frame cancels because the base return is scalar.

We also need the second fixed direction of a one-dimensional
port motion. Consider a center moving along one of its named
outside lines \(L\), keeping other ports fixed. The resulting
nonzero infinitesimal return has roots \(s_r\) and the
parameter \(t\) where the cycle line at this port equals \(L\).
The roots are counted with multiplicities. To see the second
factor, use the preceding coordinate matrix. The fixed-direction
form of its relative derivative is proportional to

\[
y\bigl(\dot c\,x+(c\dot a-a\dot c)y\bigr).
\]

If \(L\) has normal \((r,s,d)\), then
\(ra+s+dc=0\) and \(r\dot a+d\dot c=0\).
The second factor is proportional to \(rx+sy\), the
intersection with \(L\) on the source carrier. This proof
also gives the repeated root when \(L\) contains the common
first axis. The dual statement holds when a line port rotates
through one named outside point.

Suppose \(D|_U=0\). If the two exterior neighbours of a port
were in the same core component, the annihilator would have
rank at most one at that port. The rank-two port derivative
rules this out. It also forces each incident core component
to contribute its nonzero covector. Consequently every port
joins two distinct core components and

\[
D(v)=\sum_K h_K(v)\,T_K
\]

for fixed projective vector fields \(T_K\). At a port between
components \(K,J\), the two fields \(T_K,T_J\) are independent
and span the subspace fixing \(s_r\). The two outside incidence
evaluations at the port are independent. Restricting to a
motion preserving the incidence with the neighbour in \(J\)
therefore gives the direction \(T_K\). The root computation
above shows that the root multiset of \(T_K\) consists of
\(s_r\) and the parameter of the neighbour in \(J\).
The analogous rule holds for \(T_J\). The two fields have
exactly one distinct common root \(s_r\). Sharing two distinct
roots would make them proportional. Thus each unordered pair
of components used by a port determines the unordered
two-element set of its neighbour parameters.

Consecutive ports on the cycle must have disjoint neighbour
parameter sets. If two parameters agree, the corresponding
outside point and line are incident, since their cycle
counterparts at that parameter are incident. Exactness then
gives an edge between the outside neighbours. That edge and
the two ports, two cycle vertices and the cycle edge form a
six-cycle. This excludes consecutive ports joining the same
pair of core components.

With at most two core components either some port has both
neighbours in the same component or every port joins the same
two components. Both contradict \(D|_U=0\).

With three core components, consider the unordered pairs
that occur. If all three pairs occur, their three root sets
either have a common root, or each pair shares a different
root. In the first case two port pairs sharing a component
also share the other root of its field as a neighbour parameter.
In the second case the three fields have root pairs
\(\{a,b\},\{b,c\},\{c,a\}\). Any two of the resulting neighbour
parameter sets share a root. Either case prevents consecutive
ports. If only two pairs occur, the port sequence must
alternate between them. Each end component then has exactly
\(|C|/2\) boundary edges. In particular the assumption
\(D|_U=0\) is impossible when there are three components and
each has more than \(|C|/2\) boundary edges.
The alternating path condition is itself a check on the graph.
Each end component would receive its edges through ports of
just one parity, since the alternation follows the original
bipartite cycle. This gives another sufficient condition when
one of the end boundary counts equals \(|C|/2\).

## 5. Counting the components at a shortest cycle

Choose a shortest cycle, so \(|C|=g\) and there are \(2g\)
edges from ports to core components. A cyclic core component
has at least \(\lambda_c\) of those edges, because its
complement contains \(C\). A tree component on \(s\) vertices
has \(s+2\) boundary edges by cubicity.

If \(g\geq10\), every core vertex has at most one neighbouring
port. Two of them would have same-parity cycle anchors and
would give a length-four outside path between the anchors.
Together with a shortest cycle arc this has length at most
\(g/2+4<g\). Thus a core tree, which has a vertex of degree
at most one in the core, is impossible. When
\(\lambda_c>g/2\), the total of \(2g\) boundary edges permits
at most three core components and each has more than \(g/2\)
boundary edges. Section 4 applies.

If \(g=8\), a core tree of one vertex would attach to three
ports with same-parity anchors, two of which are at distance
two, giving a six-cycle. In a tree of two or three vertices
choose a leaf whose neighbour has core degree at most two.
The leaf's two port anchors must be antipodal, since smaller
distance would give a six-cycle. Its neighbour has a port
whose anchor has opposite parity and is adjacent on the
eight-cycle to one of the antipodes. The outside path of
length five between them gives a six-cycle. Thus a core tree
has at least four vertices and at least six boundary edges.
Cyclic components have at least five. The total of sixteen
permits at most three components, each with more than four
boundary edges. Section 4 again applies.

For a faithful drawing, a nonscalar return on the chosen
shortest cycle already gives a nonzero identity test and
hence a stress-free drawing by Section 3. A scalar return
gives a stress-free drawing by Sections 4 and 5. The
cycle-basis algorithm thus decides full real realizability
under the hypotheses in the abstract. The chosen shortest cycle
can be tested in addition to the basis. For \(\lambda_c\leq5\)
use the independent small-cut theorem, which gives rational
drawings. This gives the full girth-eight and girth-ten
claims and the stated girth-twelve range. [Small-cut theorem](FIVE-CUT.md)

## 6. Exact checks and remaining scope

The exact replay evaluates all 16 basis cycles at a rational
Cremona--Richmond drawing and all 28 at an affine projection
of the Gray grid. It compares return determinants with the
port product, compares return derivatives with local incidence
transport, and checks the stress dimension independently.
The Gray grid drawing has a stress and all its tested returns
are scalar. The same graph has a different exterior whose two
quadratic irrational roots give faithful simple completions.
The replay also checks all 9,261 triples of two-root multisets
over six labels, covering repetitions in the triangle case
of the three-component argument.
The examples are edge-transitive by permutations of the six
symbols, or of the coordinate directions and levels, respectively.
Their girth eight therefore also gives cyclic edge connectivity
eight. [Nedela and Škoviera](https://dml.cz/handle/10338.dmlcz/132921)

A rational exterior with one added incidence gives determinant
signs \(+1,-1\) after opposite displacements of size \(1/32\)
in one peeling parameter. A separate Cremona--Richmond exterior
has no real fixed root and gives a nonzero guard remainder
modulo \(1{,}000{,}003\). That remainder certifies the required
polynomial nonidentity. The determinant switch supplies the
positive-discriminant region used in the proof.

Lean 4 checks the projective area identity, the determinant and
discriminant relations, and the normalized fixed-root and
pencil algebra. The implicit-function, component counting and
complexity arguments are written proofs. The replay uses Python
3.12 and 3.15 on macOS arm64. It is an exact checker for the
fixed controls. The complexity proof uses circuits and
polynomial identity testing as described in Section 3.

The root-multiset condition of Section 4 describes the limit
of treating one scalar return by its exterior derivative. The
subsequent cycle-motion argument combines a full basis instead
and proves recognition for every girth at least eight, including
girth twelve at cyclic connectivity six. [Expanded theorem](CYCLE-FLEX.md)

~~~sh
python3 -B research/cg-open15/verify_cycle_sign.py \
  | diff -u research/cg-open15/cycle-sign-results.json -
lake env lean -DwarningAsError=true research/cg-open15/CycleSign.lean
pandoc -f 'markdown+tex_math_single_backslash' -V geometry:margin=1in \
  research/cg-open15/CYCLE-SIGN.md -o research/cg-open15/cycle-sign.pdf
~~~

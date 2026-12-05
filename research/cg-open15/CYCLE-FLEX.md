---
title: Recognizing Triangle-Free Geometric 3-Configurations
subtitle: Composing cycle motions removes the girth-twelve cut exception
author: Chia Chuan Hsu
date: 5 December 2026
---

## Abstract

Faithful real point-line realization of a connected simple cubic
bipartite graph of girth at least eight is in \(\mathrm{RP}\).
Every yes-instance has a drawing over a real number field of
degree at most two. In particular the algorithm covers girth
twelve with minimum cyclic edge cut six. Within the same
girth range, every realizable input of cyclic edge
connectivity at least five admits a faithful realization
with independent incidence gradients.
The new argument uses the cycle space at a stressed drawing.
If the return map is the identity along every basis cycle at
every faithful drawing, composing the cycle motions fills an
open set of the realization space with one incidence omitted.
The omitted incidence would then be a polynomial identity.
A determinant sign change gives an exterior where that identity
fails.

Schaefer, Cardinal and Miltzow list the unrestricted cubic
recognition problem as CG-Open15. The girth-at-least-eight
restriction is the triangle-free case in configuration
terminology. Boben, Grünbaum, Pisanski and Žitnik studied
geometric realizability of the small triangle-free types.
Alazemi and Betten enumerated further abstract types.
The present result is a uniform algorithm for recognizing
faithful real realizability in this restricted class.
The existence of a drawing for every input in the class is a
separate question. [CG-Open15](https://arxiv.org/pdf/2407.18006#page=88) ·
[Small triangle-free configurations](https://doi.org/10.1007/s00454-005-1224-9) ·
[Abstract enumeration](https://doi.org/10.3390/math13243938)

## 1. Setup and existing sign test

The graph has one part for point rays and one for line normals
in the real projective plane. All rays within either part are
distinct. Incidence is precisely the listed edges. Over any
infinite coordinate field, choose a line avoiding all the
named points and send it to infinity by a projectivity over
that field. All the named points and lines then give an
affine realization.

Write \(N\) for the total number of graph vertices and \(m\)
for the number of edges. Let \(\lambda_c\) be the minimum
size of an edge cut whose two induced sides each contain a
cycle, with \(\lambda_c=+\infty\) when there is no such cut.
The earlier four-cut theorem covers \(\lambda_c\leq4\) and
gives rational drawings for yes-instances. Here we use the
cycle sign test at \(\lambda_c\geq5\) and girth at least
eight. [Small-cut theorem](FOUR-CUT.md) · [Sign test, Sections 1–3](CYCLE-SIGN.md)

The sign test uses an isometric cycle basis. A minimum-length
binary cycle basis is computable in polynomial time and is
isometric, since any strict shortcut splits a nonisometric
basis cycle into two shorter cycles whose sum is the old one.
The same oriented cycles form a real circulation basis. A
binary nonzero minor of their cycle incidence matrix remains
nonzero over the reals. [Horton's cycle basis](https://doi.org/10.1137/0216026)

For an isometric cycle, fix its exterior and follow the cycle
by joins and meets from a freely chosen direction on the first
carrier. This gives a return matrix \(M\) on a projective line.
The last incidence is equivalent to the initial direction
being fixed. The equation is binary quadratic, and is identically
zero when \(M\) is scalar. In girth at least eight the exterior
can be drawn with a single additional contact between an
adjacent carrier and center of the cycle. This uses the
rational-exterior lemma for cyclic connectivity at least five.
The added contact is transverse. Its sign flips the product
formula for \(\det M\), so the exterior parameter space contains
a real open region with \(\det M<0\) and therefore two distinct
real fixed directions.

The algebraic test reduces the product of faithfulness guards
modulo the fixed-direction quadratic in a finite collection
of charts. A nonzero coefficient of its linear remainder can
be certified by polynomial identity testing. The nonzero
set meets the open two-root region. The remainder is then
nonzero at at least one of its two real roots. Conversely a
faithful drawing with a nonscalar return, even a repeated
fixed root, gives a nonzero remainder by evaluation at
that root. A simple fixed root yields a stress-free drawing
by the cycle-transport argument of the sign test.

### Self-stress, cycle products and return derivatives

At a faithful drawing, give each point and line a local
two-dimensional projective chart. For each incidence \(e=pL\)
let \(h_e=L\cdot p\) in the normalized representatives and
let \(D_{v,e}=d_vh_e\) be its row on the coordinates of its
endpoint \(v\). The incidence Jacobian \(J\) has one row
per edge and one two-column block per vertex. A self-stress
is an edge vector \(\sigma\) with \(J^{\mathsf T}\sigma=0\),
equivalently \(\sum_{e\ni v}\sigma_eD_{v,e}=0\) at each
vertex. This is the projective rigidity matrix of Berman
and collaborators in local coordinates.
[Projective rigidity](https://arxiv.org/abs/2407.17836)

Any two incident rows at \(v\) are independent. The two
incident objects give distinct linear forms vanishing on
the same representative of \(v\). Restriction of these forms
to a complementary velocity plane is an isomorphism.
This applies to points and, by duality, to lines. Order the
three incident rows as \(D_1,D_2,D_3\) and choose their
local dependence
\[
c_v=(\det(D_2,D_3),\det(D_3,D_1),\det(D_1,D_2)).
\]
The signed-minor identity gives \(\sum_{e\ni v}c_{v,e}D_{v,e}=0\).
All three coefficients are nonzero and the space of such
dependencies is one-dimensional.

Thus an equilibrium at every vertex has the form
\(\sigma_e=s_vc_{v,e}\) for \(e\ni v\). Agreement across
an edge \(e=uv\) is precisely
\[
s_v=r_{u\to v}s_u,\qquad
r_{u\to v}=c_{u,e}/c_{v,e},\qquad
r_{v\to u}=r_{u\to v}^{-1}.
\]
Connectedness implies that one nonzero multiplier determines
all others and that a nonzero stress has full support. Fix
one root multiplier to \(1\) and propagate on a spanning
tree. A nontree edge agrees with these values exactly when
the product of the directed ratios around its fundamental
cycle is \(1\). A nonzero stress therefore exists exactly
when the cycle products are \(1\), and in that case the
stress space has dimension one. Rescaling any \(c_v\)
multiplies the ratios by factors that cancel around a cycle.
[Spanning-tree replay](STRESS.md)

The same test works with the isometric binary cycle basis
used by the algorithm. Orient the edges once and let \(r_e\)
be the ratio in that orientation. For an oriented cycle
\(C\), let \(\chi_C(e)\in\{0,1,-1\}\) be its signed edge
vector. Set \(\nu_e=1\) for \(r_e<0\) and \(0\) otherwise,
and \(\ell_e=\log|r_e|\). The sign of the cycle product is
determined by \(\langle\chi_C\bmod 2,\nu\rangle\) over
\(\mathbb F_2\), and its log absolute value is
\(\langle\chi_C,\ell\rangle\) over \(\mathbb R\).
The basis detects both conditions. Its binary vectors span
the binary cycle space. The corresponding integer signed
vectors have an odd maximal minor, so they are independent
over \(\mathbb R\), and they span the real circulation
space by its dimension \(m-N+1\). If every basis product
is \(1\), both tests vanish on every cycle. The logarithms
are used only to prove the equivalence.

Now fix the exterior of a basis cycle at a faithful drawing.
At each cycle vertex \(v\), choose a nonzero direction
\(u_v\) in the one-dimensional kernel of the attachment
row. Write its infinitesimal motion as \(z_vu_v\) and set
\(a_{v,e}=D_{v,e}u_v\) for the two cycle edges. Both values
are nonzero by pairwise independence. The derivative of
the lift across an edge \(e=vw\) of the oriented cycle
is the transport \(z_w=-a_{v,e}z_v/a_{w,e}\).
If \(e_{\mathrm{in}}\) and \(e_{\mathrm{out}}\) denote the
cycle edges entering and leaving \(v\), the local dependence
evaluated on \(u_v\) gives
\[
c_{v,e_{\mathrm{in}}}a_{v,e_{\mathrm{in}}}
+c_{v,e_{\mathrm{out}}}a_{v,e_{\mathrm{out}}}=0.
\]
Multiplying the transports and reindexing the denominator
by the vertices of the cycle gives the derivative of the
return at the drawing's fixed ray.
\[
\prod_{v\in C}\frac{-a_{v,e_{\mathrm{out}}}}{a_{v,e_{\mathrm{in}}}}
=\prod_{v\in C}\frac{c_{v,e_{\mathrm{in}}}}{c_{v,e_{\mathrm{out}}}}
=\left(\prod_{v\to w\in C}r_{v\to w}\right)^{-1}.
\]
In a projective coordinate with the fixed ray at \(t=0\),
the return is \(t\mapsto \delta t/(\alpha+\beta t)\),
where \(\alpha\delta\ne0\). The fixed equation is
\(t(\delta-\alpha-\beta t)=0\). The root is simple exactly
when the derivative \(\delta/\alpha\) differs from \(1\).
Consequently a faithful drawing has independent incidence
gradients exactly when some tested basis cycle has a simple
fixed ray. A nonscalar return can still have a repeated
root. Its role in the sign test is to certify nonidentity of
the guard remainder, which guarantees a simple-root drawing
at some exterior in the two-root region.

## 2. Circulations at a stressed drawing

**Lemma 1.** At a faithful stressed drawing of a connected
cubic bipartite graph, the kernel of the full incidence
Jacobian is isomorphic to the real circulation space of the
graph. If a chordless cycle has an invertible lift and a
scalar return at this drawing, the exact curve moving the
cycle and fixing its exterior has a nonzero tangent which
corresponds to a circulation supported on that cycle.

For an edge \(e=pL\) define the local function
\(h_e=L\cdot p\) in smoothly normalized homogeneous
representatives. The two local incidence gradients act on the
two-dimensional velocities at \(p\) and \(L\). A nonzero
stress \(\sigma_e\) has no zero coordinates and is unique
up to scale, by propagation of the one local dependency.
For a tangent vector \(\dot x\), orient edges from points
to lines and set

\[
\phi_e
=\sigma_e\, d_p h_e(\dot p)
=-\sigma_e\, d_L h_e(\dot L).
\]

The two expressions agree on the incidence tangent. At
each vertex the sum of the incident signed fluxes is zero by
the local stress equation. If the entire flux is zero,
independence of two incidence gradients at every vertex
makes every velocity zero. The map to circulations is
therefore injective. The dimensions agree:

\[
2N-(m-1)=m-N+1
\]

by \(m=3N/2\) and the one-dimensional stress space. This
calculation concerns the linearized incidence equations.

For a scalar return, vary the initial point along its carrier
and follow the cycle, holding its exterior fixed. The return
stays valid for every sufficiently small variation and all
strict guards stay valid. The motion is nonzero on the
starting point. The resulting nonzero flux is zero on all
edges outside the cycle. At each attachment edge one
vertex is fixed and the moving vertex preserves that edge,
so its flux is also zero. A circulation supported on a
simple cycle is a multiple of its oriented cycle vector.
This proves the lemma.

## 3. Composing the cycle motions

**Lemma 2.** Fix an isometric cycle basis of a connected
cubic bipartite graph with no four-cycle. Suppose a faithful
stressed drawing exists and, at every faithful drawing, the
return for each basis cycle is scalar. For any edge \(e\),
its incidence polynomial in the peeling parameterization of
\(G-e\) then vanishes identically.

Fix the starting drawing \(x_0\). Delete the equation for
one edge \(e\). The remaining incidence gradients are
independent at \(x_0\), since any nonzero row relation in
the full system has all coefficients nonzero. The relaxed
incidences define a smooth local manifold \(\mathcal M\) of
dimension \(d=m-N+1\) by the implicit function theorem.
Its tangent at \(x_0\) also equals the tangent to all the
incidence equations.

For each basis cycle \(C_i\), define a local operation
\(\Phi_i(x,t)\) that varies its first point by an amount
\(t\) along its existing carrier, and reconstructs all
vertices of \(C_i\) by the join-and-meet formula. All
coordinates outside \(C_i\) are retained. These operations
are jointly smooth near \((x_0,0)\). Choose a smooth
local basis \(b_0,b_1\) on the first carrier and a finite
coordinate \(s\) for the initial point, represented by
\(b_0+s b_1\). Extend the coordinate \(s\) to a ratio of
two smooth linear coordinate forms with nonzero denominator
near the starting point. This also specifies \(s\) when the
point is perturbed off the carrier. Use
\(b_0+(s+t)b_1\) and normalize each cross product on a
coordinate that is nonzero at the starting drawing. This
defines the operation smoothly on an ambient neighbourhood.

On a faithful input these operations act as the identity
at \(t=0\). By the hypothesis of scalar returns, applying
each operation with small \(t\) gives another faithful
drawing. Starting at \(x_0\), compose all \(d\) operations,
with independent real parameters in a sufficiently small
open neighbourhood of zero. At zero, the partial derivative
in the \(i\)-th parameter is the tangent of the \(i\)-th
cycle motion. Indeed the subsequent zero-parameter
operations are the identity along that faithful curve.
By Lemma 1 these \(d\) derivatives are independent.
In local coordinates on \(\mathcal M\), the inverse
function theorem now gives an open neighbourhood of \(x_0\)
in \(\mathcal M\) consisting of faithful full drawings.

The graph \(G-e\) is two-degenerate. Every component has some
degree below three and the ordinary peeling uses at most
two earlier neighbours. In reverse peeling the choice at
a free vertex is a homogeneous triple. At one earlier
neighbour use its cross product with a free triple. At two
earlier neighbours use their cross product. This gives a
single polynomial parameterization that attains every
drawing satisfying the retained edges whose rays are distinct
within each type, up to scaling. Coverage includes \(x_0\)
because satisfying the omitted edge causes no obstruction
to any join or meet in \(G-e\).

Choose a preimage of \(x_0\) in the full real space of
free peeling parameters. Nearby parameters keep all
representatives nonzero and map continuously into the local
\(\mathcal M\) in the fixed projective charts. Therefore the
preimage of the open neighbourhood in \(\mathcal M\) is
open in the free parameter space and contains the chosen
preimage. The polynomial for the deleted incidence vanishes
on that nonempty open set, so it is identically zero.
This proves Lemma 2. [Peeling construction](NOTES.md)

## 4. The sign test contradicts the identity

Assume \(g\geq8\), \(\lambda_c\geq5\), and a faithful
real drawing exists. Suppose every such drawing has a stress.
By Section 1, any faithful nonscalar return on a basis
cycle would already give a simple-root drawing and hence
a stress-free one. All faithful drawings must therefore
have scalar returns on every basis cycle, as required by
Lemma 2.

Choose one basis cycle and omit its last edge \(e\). Use
free peeling parameters \(z\) for its exterior. Choose a
carrier pivot \(j\) valid at a faithful drawing of the full
graph. For the other two coordinate indices \(k,\ell\), use
the polynomial basis \(A_{0,j}e_k-A_{0,k}e_j\) and
\(A_{0,j}e_\ell-A_{0,\ell}e_j\), where \(e_k,e_\ell,e_j\)
are standard coordinate vectors. When \(A_{0,j}\ne0\),
two homogeneous parameters on this basis give the initial
direction. Lift by the prescribed joins and meets and stop
before closing the last edge. Let \(C\) be the polynomial
evaluation of the last line on the first point.

Let \(Q\) be the polynomial product of the pivot, the
nonzero-ray and within-part distinctness guards, and the
nonincidence guards for all nonedges of \(G\). These
guards leave \(e\) unconstrained. Exterior peeling covers
the chosen faithful drawing up to scale, so \(Q\) is
nonzero at a preimage of that drawing.

The sign-switch construction gives a nonempty open set
\(U\) of free exterior parameters with \(\det M<0\).
The pivot polynomial is nonzero because it is nonzero at
the faithful witness. Its zero set cannot contain \(U\).
At any \(z\in U\) with the pivot nonzero, the return is
nonscalar and invertible. An initial direction other than
its two fixed directions has \(C\ne0\). Thus \(C\) is
a nonzero polynomial. The product \(QC\) is nonzero and
has a nonzero evaluation in \(U\times\mathbb R^2\).
This gives a drawing of \(G-e\) satisfying every retained
incidence and all the guards, with \(e\) absent. It is
also attained by the peeling parameterization of \(G-e\),
contradicting the identity of Lemma 2.

We conclude that every faithful real yes-instance with
\(g\geq8\) and \(\lambda_c\geq5\) has a stress-free drawing.
Some basis cycle at such a drawing has a simple fixed ray.
A simple root and all strict guards persist near the
witnessing exterior. Choose rational peeling parameters
in that neighbourhood and take the corresponding root of
the rational fixed quadratic. All joins and meets stay in
that root's real field of degree at most two. This is a
field-degree bound. The bit length of the coordinates can
depend on the choice of the rational exterior.

## 5. The recognition algorithm and its bit complexity

### Selecting the polynomial circuits

Take a connected simple cubic bipartite graph of girth at
least eight. These input conditions can be checked in
polynomial time. Enumerate subsets of at most four edges in
increasing size. Look for a deletion leaving at least two
components that contain a cycle. Such a deletion gives a
cyclic cut of no larger size by taking one cyclic component
against the rest of the graph. Conversely, deleting the
boundary of a cyclic cut separates two cyclic components.
The enumeration uses \(O(m^4(N+m))\) adjacency-list
operations and finds a minimum cyclic cut if its size is at
most four.

If such a cut is found, use the small-cut charts. For a
two-edge cut the recognition condition is the conjunction
of the two piece guards, tested by their product on separate
peeling parameters. For three edges at least one of the
port-chart polynomials is nonzero exactly when the pieces
can be glued faithfully. The collinear shortcut in that
proof is sound because whenever
the two pieces are realizable and the three source ports
can be made noncollinear, the noncollinear gluing
already gives a valid drawing. For four edges the
off-carrier and named-carrier charts solve one or two
linear equations, using finitely many pivot choices,
and impose all remaining strict guards. These reductions
also give rational drawings for their yes-instances.
[Two- and three-edge charts](NOTES.md#2-exact-gluing-cubic-completion-and-two-edge-cuts) ·
[Four-edge charts](FOUR-CUT.md)

If there is no such cut, compute a minimum-length cycle
basis, using unit edge weights in Horton's polynomial-time
algorithm. The shortest-path lengths have \(O(\log N)\)
bits and basis independence is tested over \(\mathbb F_2\).
The circuit construction uses each of the
\(d=m-N+1\) basis cycles. For one cycle, reverse peeling
assigns its exterior vectors by free triples and
cross products. This uses \(O(N)\) arithmetic gates with
reuse of the earlier vectors. For each of three choices of
a carrier pivot, use a polynomial carrier basis as in
Section 4. Its two basis rays and the ray of their sum
give three choices of infinity. A nonscalar return has
at most two fixed rays, so at least one of the choices
makes the fixed equation a quadratic with nonzero leading
coefficient in a finite coordinate \(t\).

On a chart, the lifted vectors on the cycle are linear
in \(t\), including the last line before closure. The
fixed equation is the evaluation of that last line
on the initial point, a quadratic \(q(t)=At^2+Bt+C\).
At a nondegenerate exterior it has the same projective
roots as the return equation. The open guards test
nonzero representatives, distinct points, distinct lines
and the absence of every forbidden incidence. There are
\(O(N^2)\) guards. Replacing a vector guard by its
squared norm produces a polynomial \(g_i(t)\) of degree
at most four. A dot-product nonincidence can be used
directly.

Starting from \(R=1\), multiply \(R\) by \(g_i\) and
reduce it to degree at most one for each guard. With
\(P=R g_i\) of degree at most five, for \(j=5,4,3,2\)
replace \(P\) by \(A P-[t^j]P\,t^{j-2}q\).
The degree-\(j\) term cancels and the value at any root
of \(q\) is multiplied by \(A\). The final \(R\) is
therefore the ordinary remainder up to a power of \(A\),
where \(A\ne0\). Each step uses a constant number of
coefficient gates and no division. Multiply each of its
two coefficients by the pivot, the leading coefficient,
and any strictly required exterior or chart denominator
factors. These two integer polynomials are the tests
for the chart. A rational chart in the small-cut branch
can be treated by propagating numerator-denominator
pairs and imposing the nonzero denominator guards from
that chart.

Each cycle uses at most nine charts and two output
polynomials per chart. The \(O(N^2)\) coefficient gates
per chart give \(O(N^3)\) gates in the connected
high-connectivity branch. The small-cut branch has
polynomial-size circuits as well. All constructions use
integer constants of polynomial bit length. Let the tested
polynomials be \(T_1,\ldots,T_h\) and use the single
integer circuit
\[
F=\sum_{i=1}^h T_i^2.
\]
Variable lists can be padded to place all tests in one
polynomial ring. Since their coefficients are real, the
identity \(F=0\) holds exactly when every \(T_i\) is
identically zero.

### Correctness of the reduction

For the small-cut branch, the gluing results give
\(F\ne0\) exactly for realizable inputs. For the
high-connectivity branch, a nonzero \(T_i\) on a
fixed chart has a nonzero evaluation on the real open
two-root region of its cycle. The included factors make
the chart valid there. A linear remainder cannot vanish
at both distinct real roots, so a passing root gives
a faithful drawing. Conversely, a faithful drawing
implies the existence of a stress-free one by Section 4.
Some basis cycle then has a simple fixed ray. At its
faithful exterior and a chart with a finite quadratic,
the guard product is nonzero at that root. Hence
the remainder has a nonzero coefficient and \(F\ne0\).
Thus the integer identity test decides real realizability.
It does not need to compute the coordinates of a witness.

### One-sided modular testing

Let \(s\geq2\) bound the gate count, the number of input
variables and the bit length of the integer constants of
the circuit for \(F\). Such an \(s\) is polynomial in the
graph input size. At each gate the total degree at most
doubles the preceding maximum, starting at at most one,
so \(\deg F\leq2^s\). For an intermediate integer
polynomial \(f\), put
\(L(f)=\log_2\max(2,\lVert f\rVert_1)\), where the norm
is the sum of absolute coefficient values. Under
addition or subtraction, \(L\) increases to at most
\(1+\max(L(f),L(g))\), and under multiplication to at
most \(L(f)+L(g)\). Consequently
\[
\log_2 |a|\leq L(F)\leq(s+1)2^s\leq 2^{2s}
\]
for every nonzero coefficient \(a\) of \(F\).

Set \(D=2^{8s}\). One trial uses a uniform modulus
\(M\in\{D,\ldots,2D-1\}\) and, independently, sets each
input variable to a uniform integer in \(\{0,\ldots,D-1\}\).
Evaluate the division-free circuit modulo \(M\). Accept
if the result is nonzero. An identically zero integer
polynomial evaluates to zero in every residue ring,
including for composite \(M\).

Suppose \(F\ne0\), and fix one nonzero coefficient \(a\).
There are at most \(2^{2s}/\log_2 D\) primes in this
interval that divide \(a\). The product of distinct such
primes divides \(|a|\), and each prime contributes at
least \(\log_2 D\) to its bit logarithm. The interval
contains at least \(D/(2\log_2 D)\) primes, by
Rosser and Schoenfeld's bound
\(\pi(2x)-\pi(x)>3x/(5\ln x)\) at \(x=D\).
The endpoints are composite. Since \(2^{2s}\leq D/4\),
the probability of a prime modulus preserving \(a\) is
at least \(1/(4\log_2 D)\). For any such prime \(p\),
\(F\bmod p\) is a nonzero polynomial and its evaluation
grid has \(D\) distinct field elements in each coordinate.
The Schwartz–Zippel bound gives a conditional probability
of a zero evaluation at most \(2^s/D\leq 1/2\).
In the induction proof, if the last variable has degree
\(j\), the leading coefficient has total degree at most
\(\deg F-j\) in the other variables. Its probability of
vanishing is at most \((\deg F-j)/D\), and otherwise
the last variable makes the evaluation zero with probability
at most \(j/D\).
[Rosser and Schoenfeld, (3.8)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6) ·
[Schwartz, polynomial identity testing](https://pages.cs.wisc.edu/~cs787-1/Schwartz1980.pdf)

Each trial therefore accepts a yes-instance with probability
at least \(1/(8\log_2 D)=1/(64s)\).
After \(128s\) independent trials, the probability of
rejecting a yes-instance is at most \(e^{-2}<1/3\).
The sampler uses exactly \(8s\) random bits for each
modulus offset or variable value. It uses the sampled
modulus directly. The prime count is only for proving
the success probability. There are \(O(s)\) modular
gate operations per trial on \(O(s)\)-bit operands, using
\(O(s^3)\) bit operations per trial by schoolbook
arithmetic. The repetitions use \(O(s^4)\) arithmetic
bit operations and \(O(s^3)\) random bits. Together
with polynomial graph preprocessing and circuit
construction, this is an \(\mathrm{RP}\) algorithm.

For a disconnected input in the same girth range,
amplify the failure probability on each of its \(k\)
components to at most \(1/(3k)\) and accept if all
components pass. A union bound gives the same one-sided
error guarantee. Independently realized components can
be placed together by separate generic projectivities
avoiding all cross coincidences and incidences. The
field-degree bound here is for a connected input.

## 6. Replays

An exact circulation check uses the stressed rational Gray
drawing. All 28 cycle-basis returns are scalar there. Using
an independently calculated exact stress, the replay shows
that the 28 normalized cycle velocities give circulations
of rank 28, precisely the dimension of a one-edge relaxation.
Other previously checked exteriors of the same abstract graph
give simple directions. This illustrates the quantifier
in Lemma 2, which assumes scalar returns throughout the
faithful locus.

The Pappus configuration shows that the girth hypothesis
in the stress-free assertion matters. Its Levi graph has
girth six and minimum cyclic cut six. Delete the incidence
between the final Pappus intersection and the line through
the other two intersections. In a neighbourhood of any
faithful realization, the retained incidences still
construct the two triples on the source lines and the
three distinct intersections of the prescribed joins.
Pappus's theorem makes the intersections collinear and
forces the omitted incidence. An independent full
incidence Jacobian would allow that incidence to vary while
all the retained ones stay fixed, by the submersion
theorem. Thus every faithful Pappus drawing has a
self-stress. The replay verifies the minimum cut by
exhaustive edge deletion and checks stress dimension one
at the displayed rational drawing. [Pappus drawing and incidence list](verify_open15.py)

The replay also treats a concrete 244-vertex input at exactly
girth twelve and cyclic connectivity six. Start with two
copies of Tutte's 126-vertex 12-cage, delete each copy's
star at vertex zero, reverse the polarity of the second
copy, and match the six exposed vertices in index order.
The replay fixes the published LCF sequence and checks
degree, connectedness, girth and the exposed cut.
[Maple LCF table](https://www.maplesoft.com/support/help/view.aspx?path=GraphTheory%2FSpecialGraphs%2FLCFGraph) ·
[Tutte 12-cage construction](https://cage.ugent.be/~hvm/artikels/116.pdf)

The minimum cyclic cut is six. The two pieces contain
cycles and the seam is a six-edge cut. To rule out a
smaller one, use cyclic edge connectivity twelve of
the original edge-transitive cage. Both cyclic sides
of an at-most-five-edge partition cannot meet one
deleted-star piece in cyclic subgraphs. Otherwise putting
the star wholly on one of those sides extends the cut
to the original cage with at most three new crossings.
At least one side meets each piece cyclically by edge
count, since each piece has 122 vertices and 180 internal
edges. The opposite piece portion is thus a forest.

The forest identity for a portion of size \(s\) with \(c\)
components and \(p\) original seam endpoints is
\(s+2c=|\partial_{\mathrm{piece}}|+p\).
If the two cyclic portions lie on the same side, the
opposite side has at most \(5+12-4=13\) vertices, unless
one forest portion is empty and there is no seam cycle
there. Two distinct seam endpoints within a piece are
at distance at least eight, by combining any internal
path with the star path of length at most four in the
original girth-twelve cage. Thus a seam cycle has at
least 18 vertices, so the other side cannot be cyclic.
If the two cyclic portions lie on opposite sides, a
tree in either wrong-side portion with \(p\geq2\) seam
endpoints has at least \(4p\) vertices. The radius-three
balls around its marked endpoints are disjoint and each
contains at least four tree vertices. Such a tree costs
at least \(3p+2>5\) internal crossings. Otherwise each
wrong-side forest costs at least its number \(p\) of
seam endpoints, enough to pay for every crossing lost
from the six-edge seam. This excludes a smaller cyclic
cut. [Cage cyclic connectivity via edge transitivity](https://dml.cz/handle/10338.dmlcz/132921)

For the chosen 12-cycle of this example, the first
evaluated seed gives nonzero linear remainder coefficients
\((197573,652406)\) modulo \(1000003\). All denominators
used in the specialization are invertible there. This
is an exact certificate of nonidentity for the tested
guard remainder, and the sign argument proves existence
of a real faithful drawing for this graph. The finite-field
evaluation is evidence about the integer polynomial. The
sign-switch replay also includes a nonzero modular remainder
at a specialization whose real discriminant is negative.
The real existence argument for a nonzero test uses the
separate two-root region. [Sign-switch replay](cycle-sign-results.json)

Lean 4 checks the signed-minor equilibrium and local
proportionality, propagation of nonzero support, and
existence and uniqueness of root-normalized multipliers
under the closed-walk product condition. It checks the
product identity for the linearized cycle transport and
the nonzero-minor lift from \(\mathbb F_2\) to \(\mathbb R\).
The flux lemmas use zero weights and zero derivative rows
on nonedges where they index all point-line pairs. The
inverse-function and polynomial-vanishing lemmas take the
stated chart and differentiability conditions as hypotheses.
The projective Jacobian construction, the
identification of the cycle transport with the geometric
return derivative, the sign-region construction and the
end-to-end \(\mathrm{RP}\) proof are written arguments.
The exact replays use Python 3.12 and 3.15 on macOS arm64.

OpenAI Codex assisted with proof development, formalization, replays,
and manuscript preparation. GPT-6.2 Astra independently reviewed the
written main argument. [Source, companion proofs and replay files](https://github.com/easyvibecoding/math/tree/main/research/cg-open15)

~~~sh
python3 -B research/cg-open15/verify_cycle_flex.py \
  | diff -u research/cg-open15/cycle-flex-results.json -
lake env lean -DwarningAsError=true research/cg-open15/CycleFlex.lean
pandoc -f 'markdown+tex_math_single_backslash' -V geometry:margin=1in \
  research/cg-open15/CYCLE-FLEX.md -o research/cg-open15/cycle-flex.pdf
~~~

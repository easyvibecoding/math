---
title: Recognizing Triangle-Free Geometric 3-Configurations
subtitle: Composing cycle motions removes the girth-twelve cut exception
author: Chia Chuan Hsu
date: 5 December 2026 (version 2)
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
Here a simple graph is cubic if every vertex has degree exactly
three. The input contains the two parts or they can be computed.

**Main Theorem (Triangle-free recognition).** On connected simple
cubic bipartite graphs of girth at least eight, faithful real
point--line realizability belongs to \(\mathrm{RP}\). Every
yes-instance has a faithful realization over a real number field
of degree at most two over \(\mathbb Q\). For inputs in the same
girth class with \(\lambda_c\ge5\), every yes-instance has a faithful
realization at which the full incidence Jacobian has independent
rows. If \(\lambda_c\le4\), the field can be taken to be \(\mathbb Q\).

Section 4 establishes the independent-gradient conclusion and the
quadratic field bound for \(\lambda_c\ge5\). Section 5 proves the
bit-model decision bound. The small-cut branch and the sign-region
lemma are proved in Appendices B and A, respectively.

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
zero when \(M\) is scalar. For \(g\ge8,\lambda_c\ge5\), Appendix A proves that for each
isometric cycle there is a faithful exterior after adding a single
specified contact between one adjacent carrier and center, and that
this contact crosses zero transversely among drawings of the
unaugmented exterior. All other determinant factors remain nonzero.
Thus the space of free exterior parameters contains a real open
region with \(\det M<0\) and two distinct real fixed directions.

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
[Spanning-tree replay](https://github.com/easyvibecoding/math/blob/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/cg-open15/STRESS.md)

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
This proves Lemma 2. [Peeling construction](https://github.com/easyvibecoding/math/blob/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/cg-open15/NOTES.md)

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
[Two- and three-edge charts](https://github.com/easyvibecoding/math/blob/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/cg-open15/NOTES.md#2-exact-gluing-cubic-completion-and-two-edge-cuts) ·
[Four-edge charts](https://github.com/easyvibecoding/math/blob/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/cg-open15/FOUR-CUT.md)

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
at the displayed rational drawing. [Pappus drawing and incidence list](https://github.com/easyvibecoding/math/blob/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/cg-open15/verify_open15.py)

The replay also treats a concrete 244-vertex input at exactly
girth twelve and cyclic connectivity six. Start with two
copies of Tutte's 126-vertex 12-cage, delete each copy's
star at vertex zero, reverse the polarity of the second
copy, and match the six exposed vertices in index order.
Number each cage from 0 to 125. Besides the two cycle edges at
vertex \(i\), put in the edge from \(i\) to \(i+d_{i\bmod18}\) modulo
126, using the following LCF offsets.
~~~
(17, 27, -13, -59, -35, 35, -11, 13, -53,
 53, -27, 21, 57, 11, -21, -57, 59, -17).
~~~
The replay checks degree, connectedness, girth and the exposed cut.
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

For the lexicographically first 12-cycle selected by the
[pinned exact replay](https://github.com/easyvibecoding/math/blob/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/cg-open15/verify_cycle_flex.py), the first
trial using seed 120506 gives nonzero linear remainder coefficients
\((197573,652406)\) modulo \(1000003\). All denominators
used in the specialization are invertible there. This
is an exact certificate of nonidentity for the tested
guard remainder, and the sign argument proves existence
of a real faithful drawing for this graph. The finite-field
evaluation is evidence about the integer polynomial. The
sign-switch replay also includes a nonzero modular remainder
at a specialization whose real discriminant is negative.
The real existence argument for a nonzero test uses the
separate two-root region. [Sign-switch replay](https://github.com/easyvibecoding/math/blob/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/cg-open15/cycle-sign-results.json)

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
written main argument. [Source, companion proofs and replay files](https://github.com/easyvibecoding/math/tree/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/cg-open15)

~~~sh
python3 -B research/cg-open15/verify_cycle_flex.py \
  | diff -u research/cg-open15/cycle-flex-results.json -
lake env lean -DwarningAsError=true research/cg-open15/CycleFlex.lean
pandoc -f 'markdown+tex_math_single_backslash' -V geometry:margin=1in \
  research/cg-open15/CYCLE-FLEX.md -o research/cg-open15/cycle-flex.pdf
~~~


## Appendix A. A transverse extra incidence on the exterior

**Lemma A.1 (One added incidence).** Let \(G\) be connected, simple,
cubic and bipartite with \(\lambda_c\ge5\). Let \(S\) be a vertex
subset whose complement contains a cycle. If \(H\) is \(G[S]\) with
at most one added edge of opposite types, and \(H\) is subcubic
and four-cycle-free, then \(H\) has a faithful rational drawing.

To see that \(H\) has a degree-two peeling order, a cubic component
would have zero boundary in \(G\) without the added edge, or boundary
two with it. Zero contradicts connectedness. In the second case the
component still contains a cycle after removal of the added edge:
with \(v\) vertices it has \(3v/2-1>v-1\) original edges.
Together with the cycle in the complement this contradicts
\(\lambda_c\ge5\). Thus each component has a degree deficit, and
successively removing deficient vertices peels it completely.

In reverse peeling, place a vertex \(u\) by free choice, a
choice on a pencil, or the join or meet of its two preceding
neighbors. The first two choices avoid finitely many excluded
objects. In the last case the constructed object cannot equal a
preceding object of its own type, by faithfulness of the prefix
and the absence of four-cycles. It can gain an unwanted incidence
with a preceding opposite-type vertex \(v\).

The prescribed prefix equations have full row rank. A nonzero
relation of incidence rows would propagate through a connected
component by the two-row independence at each vertex from
Section 1, and would hit a degree deficit. It suffices to show
that at any unwanted incidence \(uv\), its derivative on the
prefix tangent is nonzero. Otherwise there would be a row
dependence with a nonzero coefficient on \(uv\) after adding
that edge temporarily. Let \(W\) be the component of the prefix
minus \(v\) containing \(u\). Only \(v\) can exceed degree three
in the temporarily augmented graph. The same local independence
propagates nonzero coefficients throughout \(W\), so every
vertex there has three neighbors in \(W\cup\{v\}\).
Simplicity and bipartiteness give at least three vertices of
each type in \(W\cup\{v\}\), hence \(|W|\ge5\).

Let \(b\le3\) count original \(G\)-edges from \(W\) to \(v\).
Saturation implies \(|\partial_G W|\le b+3\): inside the
prefix only edges to \(v\) leave \(W\), and outside it the
only possible original missing slots are the at most three
extra edge ends in \(W\). Since a forest on \(|W|\) vertices
in a cubic graph has boundary at least \(|W|+2\ge7\), \(W\)
contains a cycle. If \(b\le1\), its boundary has size at most
four. For \(b\ge2\), adjoining \(v\) gives boundary at most
\((b+3)+(3-2b)=6-b\le4\). The other side still contains the
cycle outside \(S\). This contradicts \(\lambda_c\ge5\).

The implicit function theorem on the prefix equations now
realizes a tangent avoiding the finitely many unwanted
incidences, since their differentials are nonzero on that tangent
space. Existing strict guards persist. This proves faithful real
existence inductively. The homogeneous polynomial peeling chart
covers the final faithful drawing, and its guards are open,
so a rational choice of chart parameters gives a rational drawing.

**Lemma A.2 (Two-root region).** If also \(G\) has girth at least
eight, then for every isometric cycle \(C\) there is a nonempty
open region in the full exterior peeling parameter space with
faithful exterior and an invertible return of negative
determinant.

Write the cycle as \((P_0,L_0,P_1,L_1,\ldots)\), with \(A_i\)
the exterior line of \(P_i\) and \(B_i\) the exterior point on
\(L_i\). Isometry and the girth assumption make these ports
distinct and exclude edges between ports. A repeated port
gives a length-two outside path between same-parity anchors,
and an edge between ports gives a length-three outside path
between opposite-parity anchors. Isometry supplies a shorter
or equal internal path, forming a cycle of length at most six.
Add \(B_0\in A_0\). Its endpoints had exterior degree two, and
a four-cycle using the new edge would combine a length-three
exterior path with the length-three path through \(P_0,L_0\)
in \(G\), contradicting girth. Lemma A.1 gives a faithful
augmented exterior. Its incidence Jacobian has full row rank
by propagation to a deficit. On dropping the extra equation,
its value therefore varies with nonzero derivative along a
smooth path on the other equations.

The step projecting a point \(u\) from \(A_i\) through \(B_i\)
onto \(A_{i+1}\) is \(F_i(u)=A_{i+1}\times(B_i\times u)\).
For \(u,v\) on \(A_i\),
\[
 F_i(u)\times F_i(v)=
 (A_{i+1}\cdot B_i)\bigl(B_i\cdot (u\times v)\bigr)A_{i+1}.
\]
Multiplying these area factors and using the same initial
and final basis gives
\[
 \det M=\prod_i (A_i\cdot B_i)(A_{i+1}\cdot B_i).
\]
Precisely the \(A_0\cdot B_0\) factor vanishes at the augmented
exterior. On one side of the transverse motion, \(\det M<0\)
and all faithfulness guards of the original exterior hold.
This open set has a nonempty open inverse image under the
polynomial chart of the exterior. Negative determinant gives
positive fixed-direction discriminant and two simple real
directions in the projective line.

## Appendix B. The cyclic-cut branch

**Theorem B.1 (Two to four edges).** For a connected simple cubic
bipartite graph with no four-cycle and \(\lambda_c\le4\), faithful
real recognizability reduces in polynomial time to nonidentity
of integer arithmetic circuits. Every real yes-instance has
a faithful rational drawing.

For a vertex side \(S\), the number of point-to-outside-line
edges minus the number of outside-point-to-line edges is
\(3(|P\cap S|-|L\cap S|)\). There is no bridge. All two-edge cuts
are cyclic since a nonempty forest side on \(v\) vertices leaves
at least \(v+2\) edges. Choose a minimum cyclic cut, with connected
sides: without a two-edge cut every component of a side has
at least three outgoing edges. Each side has a degree deficit
and the polynomial peeling chart covers all its faithful
placements. In each construction below the chart product includes
the strict guards on both sides and in the combined drawing.

**Cut of size two.** There is one crossing of each polarity.
The point and line port cannot be incident on both sides, for
this would give a four-cycle. Move a side whose pair \((q,M)\)
is nonincident, keeping the other side with ports \((p,L)\)
fixed. Choose the image \(q'\) on \(L\) off all other old lines
and points, and choose \(M'\) through \(p\) avoiding all other
old points, old lines and \(q'\). A projectivity maps \((q,M)\)
to \((q',M')\). The stabilizer acts by a block change on \(M'\)
and \(q'\). A nonfixed point ranges over \(M'\) or the points
off \(M'\) other than \(q'\); the line orbits are dual.
Since \(M'\) is not an old line and \(q'\) is not an old point,
each extra incidence or equality is a proper exclusion. Their
finite union is avoidable over the same infinite field by a
nonzero-polynomial specialization. Thus the cut is realizable
exactly when both sides pass their own peeling guard tests,
with rational gluing for rational sides.

**Cut of size three.** All three crossings have one polarity,
say source points \(p_i\) on the moving side and lines \(L_i\)
on the fixed side. Without a two-edge cut there is no vertex
separator of size at most two. A cut vertex is impossible by
cubicity and the absence of a bridge. If two vertices separate
the graph, each remaining component needs at least three
edges to them. There must be two components and the two
separator vertices are nonadjacent. Each component sends
two edges to one separator vertex and one to the other,
because absence of a cut vertex forces both attachments.
Putting each separator vertex with its two-edge component
creates a two-edge cut. This proves the claim and forces
three distinct endpoints on each side of the size-three
cut, since a cyclic side still has vertices after deleting
its repeated boundary endpoints.

If a faithful moving side can have noncollinear \(p_i\),
take pins \(q_i\) on \(L_i\) avoiding the other fixed lines
and points. They can be chosen noncollinear with pairwise
joins avoiding all fixed points. Each condition excludes a
proper polynomial zero set on the product of three distinct
carrier lines. Move the source triangle to the pins. Under
its diagonal stabilizer, nonpin points range on a triangle
side or an open plane orbit, and nonfixed lines range in
a pencil through one pin or an open dual orbit. The fixed
joins of two pins were chosen to avoid unwanted contacts.
Thus all cross guards can be met. Use free pencil
parameters \(q_i=L_i\times w_i\), and an adjugate to send
the basis \((p_1,p_2,p_3)\) to \((q_1,q_2,q_3)\). This is a
guarded polynomial test for the noncollinear case.

For the collinear case choose a free target normal \(D\) for
the carrier and take \(q_i=L_i\times D\). A faithful full
drawing with collinear ports has \(D\ne L_i\) for each \(i\),
since otherwise the other pins acquire an unwanted contact.
Use source and target frames \((p_1,p_2,e_j)\) and
\((q_1,q_2,e_k)\), choosing coordinate axes with nonzero
frame determinants. In these frames let \(\alpha,\beta\) and
\(c,d\) be the first two coordinates of \(p_3,q_3\), up to
common nonzero scales. Send the three source-frame vectors
to \(c\beta q_1,d\alpha q_2\), and a free triple. With
nonzero coefficients and determinants this places the
three collinear pins as required and captures every faithful
collinear extension. Test all nine charts. If the source
collinearity determinant is identically zero in its peeling
parameters, these charts always impose the last incidence.
If it is a nonzero polynomial and both sides are realizable,
it can hold nonzero jointly with their guards, and the
noncollinear construction guarantees a yes-instance. This
justifies taking the disjunction of all charts without adding
a zero-polynomial test inside the randomized algorithm.

**Cut of size four.** There are two crossings of each polarity.
Every side's port endpoints are distinct. Moving a vertex
with two or more crossing edges to the other side reduces the
cut to at most three and preserves a cycle on both sides,
since it removes a vertex of internal degree at most one from
its old side. This contradicts minimality. Write the contacts
\(p_i\in L_i\), \(a_j\in M_j\) for \(i,j=1,2\), with \(p_i,M_j\)
on the moving side. As in a faithful drawing the carrier
\(S_0\) of \(p_1,p_2\) may equal one named \(M_j\), use two
chart types. If it equals neither, both \(a_j\) can be moved
off the image carrier while keeping the four incidences:

- Start with points \(e_1,e_2\) on \(z=0\), and fixed lines
  \(L_1=(0,1,m)\), \(L_2=(1,0,n)\).
  Perturb the first two projectivity columns to
  \(X=(1,-mz_1,z_1)\) and \(Y=(-nz_2,1+\delta,z_2)\),
  keeping the third \(V\) near \(e_3\).
  These enforce the two \(p_i\) contacts.
- If just \(a_1=(1,t,0)\) lies on the carrier, then
  \(M_1=(t,-1,m_1)\), \(t\ne0\). The derivative of
  \(M_1\cdot T^{-1}a_1\) in \(\delta\) is \(t\), and
  its derivative in \(V\) vanishes. The off-carrier
  \(a_2\) gives a nonzero derivative in a coordinate of
  \(V\). Solve those two variables by the implicit function
  theorem. The derivative of \(a_1\cdot(X\times Y)\)
  is \(-(z_1+t z_2)\), so a displacement takes it off
  the carrier.
- If both \(a_j=(1,t_j,0)\) lie there, the two different
  \(t_j\) are nonzero. Write \(M_j=(t_j,-1,m_j)\).
  Their derivative rows in \((z_1,z_2,\delta)\), divided
  by \(t_j\), are \((-(m+m_j)/t_j, nt_j-m_j,1)\).
  Equality of the rows means \(m_j=nt_j-m\) for both,
  or concurrence at \(L_1\cap L_2\). A small motion of
  the moving side fixing \(z=0\) pointwise moves this
  off-carrier intersection while preserving the four
  contacts. With independent rows the implicit function
  theorem gives a nonzero tangent with nonzero
  \((z_1,z_2)\) part. The two different functionals
  \(z_1+t_jz_2\) cannot both vanish there. The
  preceding case then takes a remaining point off the
  carrier. All motions preserve the strict guards.

For the rational charts, take a source basis
\((p_1,p_2,e_k)\). In the off-carrier case choose first
target columns \(X\in L_1,Y\in L_2\) from free pencils.
If \(M_1\) is the source carrier, choose a line \(D\)
through \(a_1\) and choose \(X,Y\) by intersecting \(D\)
with \(L_1,L_2\), with independent nonzero scales.
Faithfulness excludes \(D=L_i\). The \(a_1\) contact
then holds by construction. For each remaining contact
write the source normal in the frame as \((m_{j1},m_{j2},m_{j3})\).
With \(\Delta_j=a_j\cdot(X\times Y)\ne0\), the third
column \(V\) must satisfy
\[
 \begin{aligned}
 C_j\cdot V+m_{j3}\Delta_j &=0,\\
 C_j\cdot V &=
 m_{j1}a_j\cdot(Y\times V)+m_{j2}a_j\cdot(V\times X).
 \end{aligned}
\]
Evaluating \(C_j\) on \(X,Y\) shows it is nonzero. Two
such rows are independent at a solution, since proportional
rows together with compatible constants would make the two
source normals proportional. Solve by Cramer's rule in
one or two pivot coordinates of \(V\), and include all
nonzero determinants and the required guards. The small
motions just proved and the named-carrier case cover all
real yes-instances. Each valid chart gives a faithful full
drawing.

For every size of cut there are polynomially many circuits of
polynomial size. One can enumerate subsets of at most four edges
to find a minimum cut. For a minimum cyclic cut both sides are
connected, so the components after deleting its edges give the
partition to check. A rational chart with nonzero guard product
has a rational specialization, and the two-edge gluing works over
that field. Section 5's modular test gives the stated bit bound.

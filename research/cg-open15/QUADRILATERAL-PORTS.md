---
title: Six-Contact Realization of Geometric 3-Configurations
subtitle: A complete quadrilateral case of CG-Open15
author: Chia Chuan Hsu
date: 5 December 2026 (version 2)
---

[Source, companion manuscripts and replay files](https://github.com/easyvibecoding/math/tree/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/cg-open15)

## Abstract

Exact real realization of a connected cubic Levi graph is in
\(\mathrm{RP}\) if the graph has a complete quadrilateral with six
distinct external lines and the exterior satisfies a boundary condition
stated below. The condition holds if there is no cyclic edge cut of size
at most five. Every real yes-instance in this class has a rational
drawing. A rank-five placement is either covered by a constant-size
case or can be deformed to a faithful rank-six placement. We also
construct an infinite rationally realizable family with minimum cyclic
edge cut six in which arbitrary generic abscissa pinning requires at
least one free coordinate per six points.

The general decision question is CG-Open15 in the Compendium of
Schaefer, Cardinal and Miltzow. Projective rigidity and self-stresses
provide the incidence-Jacobian framework used here. Clarke, Masiero
and Mohammadi already characterize the projected complete
quadrilateral by bracket equations over \(\mathbb C\). The pinning
result below uses a local determinant obstruction on disjoint blocks
inside a family of connected cubic instances. [Compendium](https://arxiv.org/pdf/2407.18006#page=88) ·
[Projective rigidity](https://arxiv.org/abs/2407.17836) ·
[Quadrilateral liftability, Theorem 7](https://doi.org/10.3390/math12193041)

## 1. Main theorem and the attachment matrix

A faithful drawing assigns distinct projective rays to points,
distinct projective normals to lines, and incidence exactly on edges.
A finite projective drawing can be transferred to an affine chart.
Let \(G\) be a connected cubic bipartite graph without a four-cycle.
A complete quadrilateral \(B\) consists of four named line vertices
with distinct pairwise intersection points \(p_{ij}\), one for each
pair \(1\leq i<j\leq4\). Assume each third line through a port \(p_{ij}\)
is outside \(B\) and that the six such lines \(\ell_{ij}\) are distinct.
Call them connectors. Write \(H\) for the induced graph after deleting
\(B\) and all six connectors.

**Theorem 1 (Six external contacts).** Suppose every component of \(H\) with exactly three
edges to the connectors is a singleton. On this promised class the
faithful real realization problem is in \(\mathrm{RP}\), with rational
drawings for all yes-instances. The theorem also holds with the point
and line parts exchanged.

**Corollary (No cyclic cut of size at most five).** If \(G\) has no
edge cut of size at most five with a cycle on each induced side, a
complete quadrilateral in either polarity suffices for the conclusions
of Theorem 1.

To verify the corollary, note that each component of \(H\) has all
outgoing edges at its point vertices. A component with boundary three
must be a tree, since its complement contains \(B\) and hence a cycle.
In a cubic graph a tree with three outgoing edges has one vertex.
The six connectors are distinct whenever \(G\) has at least 16
vertices. With a repeated connector, adding its line vertex to
the ten vertices of \(B\) leaves at most five crossings, and there
are at least five vertices in the complement. A cubic induced
side with \(v\ge5\) and \(b\le5\) outgoing edges has
\((3v-b)/2\ge v\) internal edges and hence a cycle.

For fewer than 16 vertices, the bipartition has size \(n\le7\) on
each side. The absence of four-cycles gives
\(3n\le\binom{n}{2}\), since each line accounts for three distinct
point pairs. Thus \(n=7\) and every point pair belongs to a listed
triple. This graph has no faithful real drawing. The seven points
must be noncollinear, but there is no ordinary line, contrary to
the real Sylvester--Gallai theorem. One proof chooses a point \(P\)
and a line \(L\) on two named points with minimum positive
distance. If \(L\) has three named points, there are two, \(A,B\),
on the same side of the foot (allowing \(A\) to be the foot), with
\(A\) nearer. The distance from \(A\) to \(PB\) is positive and
is \(d(P,L)|AB|/|PB|<d(P,L)\), a contradiction.

Use source line normals \(L_1=e_1,L_2=e_2,L_3=e_3,L_4=(1,1,1)\).
A faithful drawing of \(B\) has no three concurrent lines and is a
projective image of this template. Place it against a faithful
exterior by a \(3\times3\) matrix \(T\). The six contact equations are

\[
\ell_{ij}^{\mathsf T}T p_{ij}=0 .
\]

Write \(A\) for the matrix of these six equations in nine entries of
\(T\). On its kernel impose \(\det T\ne0\), all mixed distinctness
and all forbidden mixed incidences. These are nonvanishing conditions
on polynomials after using the adjugate for the internal line normals.
At a faithful placement the product of these conditions is nonzero.
For a vector condition such as inequality of two rays we use the sum
of the squares of the corresponding cross-product coordinates.

## 2. The rank-five normal form

At a faithful attachment use its invertible \(T\) to pull the target
coordinates back, so that the displayed template is already in place.
This replaces the columns of the contact system by an invertible
linear change. The rows \(12,13,23\) have disjoint supports in
off-diagonal entries and are linearly independent. The rows \(14,24,34\)
can be scaled to connector normals
\((1+a,1,1),(1,1+b,1),(1,1,1+c)\) respectively. The constants used
to rescale are nonzero because each connector misses the other five
ports. In particular \(a,b,c\ne0\). These three contact rows have
diagonal parts of rank two. Hence \(\operatorname{rank} A\geq5\).

If the rank is five, there is one row dependence. In a dependence
the coefficients of rows \(14,24,34\) are proportional to \(1,-1,1\)
by their diagonal parts. All three are nonzero, since the other
three rows are independent. In their normalized sum the coefficients
on the pairs \((T_{13},T_{23})\), \((T_{12},T_{32})\), and
\((T_{21},T_{31})\) are respectively \((-a,b),(a,-c),(-b,c)\).
The three remaining rows must cancel these pairs. Consequently,
up to nonzero individual scalars, the connector normals are differences
of the four vectors

\[
R_1=a e_1,\qquad R_2=b e_2,\qquad R_3=c e_3,\qquad R_4=-(1,1,1),
\qquad
\ell_{ij}\sim R_i-R_j .
\]

All six row-dependence coefficients are nonzero. If the affine span
of the \(R_i\) is two-dimensional then all six connectors concur.
Its dimension is at least two by distinctness. In dimension three
use the independent differences \(R_i-R_4\), \(i=1,2,3\), as a
covector basis. The four complementary triangle concurrences then
form a projective frame \(Q_1,Q_2,Q_3,Q_4\). Here \(Q_i\) is the
concurrence of the three connectors whose indices both differ from
\(i\). The connector \(\ell_{ij}\) is the join of the two complementary
corners. These four corners account for every triple concurrence:
among three edges of a \(K_4\) at least two share a corner, and a third
edge avoiding that corner has a join missing it.

In this latter case the four matrices \(T_i=Q_i L_i^{\mathsf T}\)
form a basis of \(K=\ker A\). For the row \(jk\), either \(i\) is an
endpoint and \(L_i^{\mathsf T}p_{jk}=0\), or \(\ell_{jk}\) contains
\(Q_i\). For independence, if a combination of the \(T_i\) vanished,
each of its three columns would give a relation involving \(Q_4\)
and a different \(Q_i\). Independence of each such pair gives zero
coefficients. The dimension of \(K\) equals four.

## 3. Moving the exterior when the rank drops

Delete \(B\) while keeping the connectors. The remaining incidence
equations are smooth at every faithful drawing. In local affine
charts every pair of the incident derivative rows at a vertex is
independent, since the incident objects are distinct. A dependence
with any nonzero edge coefficient must therefore propagate through
every edge at a degree-three vertex. Each exterior component has
a connector of degree two, where no nonzero dependence can persist.
Thus the incidence Jacobian has full row rank. The implicit function
theorem gives a local manifold with its linearized tangent space.
This argument concerns the exterior, including when the full drawing
itself has a stress.

Let \(V\) be the 12-dimensional space of independent infinitesimal
connector motions in their local projective charts. Let \(U\subseteq
V\) be the image of the exterior tangent space in \(V\). Write the
Jacobian as \([J_0\ J_1]\), where \(J_0\) contains the coordinates
of the nonconnector vertices. Then

\[
U^\perp = J_1^{\mathsf T}\ker J_0^{\mathsf T}.
\]

Use \({}^\perp\) here for the annihilator in the dual space.
An element of \(\ker J_0^{\mathsf T}\) has at most one independent
multiplier per component of \(H\). Every nonzero multiplier
propagates to nonzero coefficients on all the edges incident to
the component. The reason is the same three-row local dependence
and propagation as above. In particular \(\dim U^\perp\leq c_H\),
where \(c_H\) is the number of components of \(H\). If just one edge
of a connector enters a component, the component's nonzero covector
on that connector is a nonzero multiple of evaluation at that edge's
incident point. The pairing between the tangent coordinates of
\(\ell\) and point vectors in \(\ker\ell\) is nondegenerate. One can
normalize \(\ell(w)=1\) for a fixed \(w\), so a vector in \(\ker\ell\)
annihilating the entire tangent \(\delta\ell(w)=0\) would lie in
the span of \(w\) and must vanish.

At a rank-five attachment choose five independent rows, and smooth
Gaussian-elimination coordinates \(E(s)\) for their four-dimensional
kernel, with \(s\) parametrizing the nearby exterior. In these
coordinates the remaining row is a covector \(\rho(s)\) vanishing
at \(s_0\). With \(w\) the row dependence of \(A(s_0)\), normalized
to have coefficient one on the remaining row, its derivative sends
\(v\in V\) to

\[
D(v)\in K^*,\qquad
D(v)(T)=\sum_{ij} w_{ij}\, \delta\ell_{ij}(T p_{ij}).
\]

This follows by differentiating the first five row equations and
using the dependence of the sixth. The map \(D:V\to K^*\) is
surjective. A matrix \(T\in K\) pairing to zero with every \(v\)
must vanish on every \(p_{ij}\), by the nondegenerate pairing
and all \(w_{ij}\ne0\). The ports span the source. Hence \(D^*\)
is injective. It follows that

\[
\operatorname{rank}(D|_U)
  = 4-\dim\bigl(U^\perp\cap \operatorname{im}(D^*)\bigr).
\]

For \(c_H\leq2\), this rank is at least two. If \(c_H=3\), the
boundaries are \(6,3,3\) and the latter two components are distinct
named singleton points. This rules out the rank-five shape in which
all connectors concur. The singleton points are therefore two
reciprocal corners, denoted \(Q_a,Q_b\). The other corners are
\(Q_c,Q_d\). The covector of the six-boundary component \(C\), if
nonzero, cannot lie in \(\operatorname{im}(D^*)\). To see this,
write a hypothetical preimage \(T=\sum_i\alpha_i T_i\). The
connector joining \(Q_a,Q_b\) has no \(C\)-edge, so \(T p=0\)
on its corresponding port \(p\). The two uncancelled summands are
in the independent \(Q_a,Q_b\) directions, with nonzero
\(L_a^{\mathsf T}p,L_b^{\mathsf T}p\). Thus
\(\alpha_a=\alpha_b=0\). The connector joining \(Q_a,Q_c\)
has one exterior point at \(Q_a\) and its other exterior point in
\(C\). This latter point must equal \(Q_c\), since the covector on
that connector is proportional both to evaluation at that point
and to evaluation at \(T p'\), which is in the \(Q_c\) direction.
The coefficient there is nonzero by propagation. A named point at
\(Q_c\) would have all three of its edges to connectors and would
therefore be another singleton, a contradiction. Thus the intersection
dimension is at most two also for \(c_H=3\).

In all these cases, at least two independent limiting last-row
directions are available. Let \(F\) be the product of the restricted
faithfulness polynomials on \(K\) at \(s_0\). It is nonzero at the
starting attachment. A linear hyperplane can be contained in the
zero set of \(F\) only if its defining form divides \(F\).
There are only finitely many such hyperplanes. Choose
\(v\in U\) with \(D(v)\ne0\) and \(\ker D(v)\) outside that
finite list. The exterior manifold admits a curve \(s(t)\) with
connector velocity \(v\). We have \(\rho(s(t))/t\to D(v)\) in
the four kernel coordinates. Choose a point in \(\ker D(v)\)
where \(F\ne0\), and continuously adjust one of its four
coordinates so that \(\rho(s(t))\) annihilates it. For small
nonzero \(t\) the contact system has rank six and the guard
polynomials stay nonzero. This produces a full faithful drawing.

If \(c_H=4\), all four components are singletons and the whole
graph has ten point and ten line vertices. In the rank-five
case, the four named points are exactly the four reciprocal
corners. This case is the Desargues incidence graph, in its
complete-quadrilateral presentation. Identify \(p_{ij}\) with the
complement of \(\{i,j\}\) in \(\{1,2,3,4\}\), and \(Q_i\) with
\(\{i,5\}\). Identify \(L_i\) with the complement of \(i\) in
\(\{1,2,3,4\}\), and \(\ell_{ij}\) with the complement of
\(\{i,j\}\) in \(\{1,2,3,4,5\}\). The incidences are the
containments from pairs to triples. It has a rational drawing by
the normal form with \((a,b,c)=(1,2,3)\) or by the supplied
exact certificate. Every relabelling allowed by this rank-five
pattern uses that same certificate.

## 4. Decision procedure

Find a block in polynomial time by testing quadruples of line
vertices and compute the boundaries by graph traversal. In the
\(c_H=4\) case, test the Desargues incidence pattern as well as
the rank-six test below. In every other case
with a real drawing, the preceding argument supplies one with
contact rank six.

Parametrize the exterior using its degree-two peeling order.
Each component is subcubic with a deficit, so the peeling is
complete. The induction uses a free homogeneous triple, a cross
product with a free triple for one earlier neighbour, and a cross
product of two earlier neighbours for two earlier neighbours. These
expressions form polynomial-size arithmetic circuits. Every
faithful exterior occurs up to projective scaling of each ray.
The description above covers every faithful exterior, so existence of a
chart polynomial that passes its guards gives the required equivalence.

For each of the \(\binom96\) possible pivot-column sets, use the six
contact equations to solve for the pivot entries in terms of three
free entries. Put all nine entries over the pivot determinant and
use the numerators as the homogeneous matrix. Multiply the pivot
determinant and all exterior and full-drawing guards into one
polynomial circuit. This construction has polynomial size. A real
rank-six faithful drawing exists exactly when one such circuit is
nonzero. Write \(F\) for the sum of the squares of the chart
polynomials. Its integer circuit uses addition, subtraction and
multiplication after the determinant denominators are cleared
and included as guards. The number of gates and the bit size of
its constants are polynomial in the graph input length.

**Bit cost and one-sided error.** Let \(s\ge2\) bound the number of
gates, variables and constant bit lengths. Degree at most doubles
at each gate, so \(\deg F\le 2^s\). If \(L_f=\log_2\max(2,\|f\|_1)\)
for the coefficient \(\ell^1\) norm, an addition or subtraction
gives at most \(1+\max(L_f,L_g)\), and multiplication gives at most
\(L_f+L_g\). Thus \(\log_2|a|\le(s+1)2^s\le2^{2s}\) for each nonzero
coefficient \(a\). In one trial set \(D=2^{8s}\), draw a uniform
modulus \(M\in[D,2D)\), draw independent coordinates in
\(\{0,\ldots,D-1\}\), and evaluate the circuit modulo \(M\).
An identity always returns zero, including at composite moduli.

If \(F\ne0\), a fixed nonzero coefficient has at most
\(2^{2s}/\log_2 D\) prime divisors in the interval. The
[Rosser--Schoenfeld interval bound, (3.8)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6)
gives at least \(D/(2\log_2 D)\) primes there. A prime preserving
the coefficient is therefore sampled with probability at least
\(1/(4\log_2 D)\). Conditional on such a prime the grid has \(D\)
distinct field elements per coordinate, so
[Schwartz's polynomial zero bound](https://pages.cs.wisc.edu/~cs787-1/Schwartz1980.pdf)
gives success probability at least \(1-2^s/D\ge1/2\).
There are \(128s\) independent trials with failure probability
at most \(e^{-2}<1/3\). Each trial uses \(O(s)\) modular operations
on \(O(s)\)-bit residues. Sampling and schoolbook evaluation take
polynomial bit time, with no need to decide whether \(M\) is prime.
For rationality, a nonzero chart polynomial is nonzero at some
rational parameter value. The exceptional Desargues drawing is rational
as well. This proves Theorem 1.

## 5. A linear obstruction to generic coordinate pinning

**Theorem 2.** There are infinitely many connected rationally
realizable \(n_3\) configurations with minimum cyclic edge cut six
for which fewer than \(n/6\) free abscissas never suffice for generic
independent pins. This statement allows the choice of which labels
to leave free after the candidate pins are supplied.

For a complete quadrilateral with ports ordered \(12,13,14,23,24,34\),
the four height rows of the horizontal projection matrix have rank
at most three in every faithful drawing. They annihilate the three
independent columns \(1,x,y\). The determinant of their first four
columns is a nonzero polynomial in the six abscissas. At
\((0,1,2,4,8,16)\) it equals \(192\). Thus every complete
quadrilateral block requires its own exceptional abscissas.
For disjoint blocks and generic pins, a block with all six
abscissas pinned fails this necessary condition. The word
*generic* here excludes a finite union of proper polynomial zero
sets. It applies simultaneously to all choices of the free labels.
For a concrete obstructing table, translate the six displayed
abscissas by \(32j\) in block \(j\). The minors still equal \(192\).

To build the family, choose a prime \(m>18\). Use \(m\) complete
quadrilateral blocks indexed by \(\mathbb Z_m\) and \(2m\) new
connector lines. For every \(i\), one connector meets one port in
each of \(i+\{0,1,3\}\), and one meets one port in each of
\(i+\{0,4,9\}\). Match the six connectors at a block bijectively
to its ports in any order. The six pair differences
\(1,2,3,4,5,9\) are distinct up to sign, so two blocks share
at most one connector. The final graph is cubic and bipartite
with \(n=6m\) points and \(n\) lines.

Here is a placement proof for any such assembly of quadrilaterals
where distinct blocks share at most one connector. Allow all connector
normals to vary freely. Each block's \(6\times9\) contact matrix has
rank six for generic normals. In the template, take the successive
target normals \(e_1,e_3,e_1,e_2,e_2,e_3\) in port order.
The six rows are independent on the off-diagonal coordinates
and the identity matrix meets them. Vary the six normals
within their respective pencils through the template points to avoid
other points and line equalities, preserving that rank. This gives
a witness for every guard internal to a block and its incident
connector lines. For a connector not assigned to the block,
its normal is free to avoid any given point or line of the block.

For a guard involving two blocks, use the local witnesses and
move one by a projectivity. When they share one connector, place
that connector in common and use the projectivities fixing it as
a line. Such projectivities act transitively on the points on
the line, on points off it, and on lines other than it.
No internal line equals the shared line, so this motion can
avoid any given mixed coincidence or incidence. The two
rank-six conditions are invariant under these changes.

These individual witnesses give a simultaneous generic
specialization. Indeed use the fixed off-diagonal pivot columns
on the nonempty open set where every corresponding minor is nonzero.
The solutions on this set have three freely varying entries
per block. At a witness for a guard, the one or two relevant
matrices have rank six, so their placements extend continuously
for small changes of their connector normals. The witness can
therefore be perturbed into the fixed pivot charts while preserving
the guard. Any other connector normals can then also be chosen
in the required open set, because its complement is the zero set
of a nonzero polynomial. Every guard is thus a nonzero polynomial
in the same rational chart after clearing denominators. Their
product admits a rational specialization. This gives a faithful
rational drawing of the assembly.

To check its cyclic connectivity, partition the vertices and
round each block to the side of the majority of its four internal
lines, breaking a tie by its six port vertices. A block with
minority count \(t\) among its lines has \(t(4-t)\) crossing
internal edges from pairs of split line labels, and two more for
each mismatched port between two lines on a common side. For
\(t=0\) or \(1\) this cost bounds the number of ports moved by
rounding. For \(t=2\) at most three ports move and the cost is at
least four. Removing the internal crossings pays for any new
connector crossings.

If both sides of the rounded partition contain blocks, each of the
six step sizes \(1,2,3,4,5,9\) gives a distinct Hamilton cycle
in the shadow graph on blocks, since \(m\) is prime. Each such
cycle contributes at least two crossing shadow edges. Every split
connector triple contributes exactly two shadow edges and costs at
least one Levi edge. The rounded cut then has size at least six.

If all blocks round to the same side and the original cut has size
at most five, the other side can contain internal lines in at most
one block, since splitting each block's internal lines costs at least
three. There are at most two internal lines on that side. A cycle
there would have to use internal lines, since ports and connectors
alone form disjoint stars. A connector cannot connect two ports
of the same block, so a cycle using only one block's internal
lines stays inside that block. An internal cycle requires three
internal lines. Thus the cut is acyclic on that side. Isolating a
whole block gives a cut of size six; the block contains a cycle,
and its complement has at least six vertices, giving at least
as many internal edges as vertices there. This proves
Theorem 2 and bounds the reach of pinning by independent generic
values. Graph-dependent pins satisfying the required equations remain
possible.

## 6. Verification and scope

- The exact replay checks the projected determinant, all 1,024 local
  rounding cases, a rational Desargues certificate, and the two
  rank-five connector shapes. A 14-point configuration with exterior
  boundaries \(3,3,6\) moves from rank five to six when one connector
  parameter is changed by \(1/97\). In a separate rank-six system
  with all connectors concurrent, the entire kernel consists of
  matrices with image in the common point direction. The determinant
  guard rejects every candidate. The 114- and 138-point family
  members are checked against every listed and forbidden incidence.
- The Lean companion checks the local normalized contact-row algebra
  and the pinned height equations. The deformation, assembly and
  complexity arguments above are written proofs.
- The cutoff depends on finding a complete quadrilateral. Cubic inputs
  with no such block remain outside Theorem 1.

GPT-6.2 Astra independently checked the three-component rank argument
and the exterior tangent assumptions. The local replay and proof
integration were produced in this research session.

~~~sh
python3 -B research/cg-open15/verify_quadrilateral_ports.py \
  | diff -u research/cg-open15/quadrilateral-ports-results.json -
lake env lean -DwarningAsError=true research/cg-open15/QuadrilateralPorts.lean
pandoc -f 'markdown+tex_math_single_backslash' -V geometry:margin=1in \
  research/cg-open15/QUADRILATERAL-PORTS.md \
  -o research/cg-open15/quadrilateral-ports.pdf
~~~

# Local chart for the 143-ray node

[Exact witness](witness.json) · [Construction and replay](witness.py)

The witness solves the incidence circuit
\[
X(1-X)=Y(1-Y)
\]
at \(X=Y=1/2\). It uses two multiplication cells, two three-port copy
cells (only two ports of each are connected), and five two-center
wires. Both inputs to the first multiplication cell are supplied by
the first copy cell, with one wire interchanging the zero and one
marks. The second pair is identical with \(Y\) in place of \(X\).
The last wire equates the two products. The multiplication, copy,
and wire constructions are the ones from the
[bounded-degree arithmetic manuscript](../../bounded-degree-orthogonality/paper.tex).
The node certificate assembles these cells deterministically and
independently verifies the resulting graph's complete orthogonality
relation.

## Local scheme calculation

For a bipartite graph with point and normal parts, the edge equations
are the incidence equations in the same product of projective planes.
Distinctness and the exact zero pattern are open conditions. A fixed dual
shear sends the verified incidence point to the faithful orthogonal
point and induces an isomorphism of the incidence schemes, so we can
compute the germ before the shear. The faithful orthogonal scheme
has this same germ after taking its open restriction.

The following charts are taken on nonzero projective minors at the
constructed point. Joins, intersections, and extraction of coordinates
use rational functions with invertible denominators on these charts.
Consequently the parametrizations identify the local equations as
schemes, including multiplicities.

- **Multiplication.** The three carrier intersection points form a
  projective triangle. Near the witness the triangle is noncollinear,
  and the three reference pins have nonzero coefficients relative to
  the two vertices of each side. Normalize the first two coefficient
  ratios to one by diagonal changes of the basis. The reference
  collinearity gives the third ratio. This leaves a projective frame,
  of dimension eight, and the three variable pins of coordinates
  \(x,y,z\). Their collinearity is \(z=xy\) times a unit. The reference
  line and variable line are each the uniquely recoverable join of
  their first two pins.
- **Copy.** The center, an ordered triple of distinct rays through it,
  and three transversals avoiding it give \(2+3+3\cdot2=11\) free
  projective parameters. The triple fixes the projective pencil
  coordinates \(0,\infty,1\). A fourth radial line then carries the
  scalar \(x\). All twelve pins are the intersections of the four
  radial lines with the three transversals. This makes the three
  decoded coordinates equal and reconstructs the cell from those
  eleven parameters and the common scalar. Interchanging the zero
  and one pins separately on a wire transmits \(1-x\).
- **Two-center wire.** Let \(L,R\) be the old carrier lines and \(M\)
  the middle carrier. Project from the first center onto \(M\) and
  from the second center onto \(R\). Both projections are invertible
  projectivities in the chart. The first three correspondences
  specify their composite, so the fourth gives equality of the
  decoded coordinates. Let \(p(t),q(t)\) be corresponding
  homogeneous affine parametrizations of \(L,R\) in a common finite
  parameter chart. Write \(M\cap L=p(a)\), \(M\cap R=q(b)\).
  Since the second projection fixes \(q(b)\), the first center is on
  the join of \(p(b),q(b)\). In the witness chart it is uniquely
  \([p(b)+\lambda q(b)]\). Then
  \[
  r(t)=(b-t)p(a)-\lambda(t-a)q(b)
  \]
  lies on \(M\) and is the first projection of \(p(t)\).
  For each pin it projects through the common center
  \([p(a)+\lambda q(a)]\) to \(q(t)\). Two distinct outgoing
  connector lines recover that second center uniquely. Every new
  line is a join, every new pin is given by the displayed formula,
  and \(a,b,\lambda\) are free with their chart determinants nonzero.
  This proves the inverse and the three-dimensional smooth factor of
  each wire. A shared parameter chart with all four marked values
  finite exists near this witness.

There are \(2\cdot8+2\cdot11+5\cdot3=53\) independent geometric
parameters in the assembled chart. The two product outputs are
eliminated using the multiplication equations and the five decoded
wire matches. The one remaining equation is
\[
X(1-X)-Y(1-Y)=(X-Y)(1-X-Y).
\]
The change \((X,Y)\mapsto(u,v)=(X-Y,1-X-Y)\) has determinant \(-2\).
The faithful germ is therefore an open neighborhood of the origin in
\(\mathbb R^{53}\times\{(u,v):uv=0\}\). In particular, the local
dimension is 54 and the tangent dimension is 55. The two axis
branches are actual distinct local branches, so an equation dependency
alone plays no role in inferring singularity.

## Geometric verification

The exact witness has 74 point rays and 69 normal rays, 232 edges,
maximum degree four, connected bipartite incidence graph, and no
four-cycle. The independent all-pairs arithmetic check compares the
specified edge set with the actual zero dot products after the dual
shear. The modular rank computation gives 231 over each of two small
primes, independently consistent with the local chart calculation.
The rank check is supplementary evidence for the tangent dimension.

~~~sh
node=research/degree-four-orthogonal-singularities/construct
python3 -B "$node/witness.py" --check "$node/witness.json"
~~~

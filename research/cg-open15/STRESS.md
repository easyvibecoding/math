# What a self-stress can constrain in a subcubic layout

The incidence Jacobian is the projective rigidity matrix of
Berman, Lundqvist, Schulze, the Servatiuses, Stokes and Whiteley.
They derive its force-balance interpretation and compute stresses
for Pappus and Desargues. The arguments here use the special case
where every vertex has at most three incidences.
[Projective rigidity](https://arxiv.org/html/2407.17836v3) ·
[Counting for rigidity, §7](https://arxiv.org/html/2503.07228v1#S7)

## A finite spanning-tree test

At any faithful drawing of a connected cubic Levi graph, the
space of row dependencies of the incidence Jacobian has dimension
zero or one. The choice can be decided with a spanning tree and
one check per edge outside the tree, given the coordinates.

Choose any local affine chart at each vertex. For its three edges
let `v₁,v₂,v₃` be the two-entry rows of the incidence derivatives
in its own coordinates. A dependency at that vertex is a scalar
multiple of its signed minor vector

```text
c = (det(v₂,v₃), det(v₃,v₁), det(v₁,v₂)).
```

Each entry is nonzero since every pair of incident objects is
distinct. If the stress has value `t_u c_{u,e}` at edge e from u,
the multiplier at the other endpoint v is forced to be
`t_v=t_u c_{u,e}/c_{v,e}`. Start with 1 at a root and propagate
through a spanning tree. A nonzero stress exists exactly when
every omitted edge agrees with this assignment. Equivalently
the product of these ratios around every fundamental cycle is
one. The test uses a linear number of field operations and
assumes an already faithful drawing. The geometry matters to
the ratios.

The exact replay cross-checks the spanning-tree test against
Gaussian elimination. It reports one stress for the rational
Pappus drawing and none for the rational 26-vertex five-cut
example. [Replay](verify_five_cut.py)

The cycle-motion proof derives the relation between the
cycle product and the derivative of the geometric return.
It also explains why both the sign and the magnitude tests
are detected by the chosen binary cycle basis.
[Self-stress and return derivatives](CYCLE-FLEX.md#self-stress-cycle-products-and-return-derivatives) ·
[Lean walk-product and transport proofs](CycleFlex.lean)

A connected cubic real drawing with no stress is a smooth point
of the incidence equations. If a stress exists, the equations
after deleting any one incidence have independent derivatives,
and the full system locally restores one equation with vanishing
first derivative along that smooth manifold. This follows from
the fact that a nonzero stress has no zero entries. It does not
determine the sign of the remaining equation.

## An obstruction to degree-reduction gadgets

Consider a connected faithful subcubic piece and some degree-two
point terminals. Suppose it has a drawing in which the terminals
lie on one unnamed line, different from every named line
incident to a terminal. If there is another vertex whose degree
is still at most two after adding one test at each terminal, the
terminal transverse displacements away from that fixed line can
be varied independently. The proof is the force propagation in
[the five-edge note](FIVE-CUT.md#2-the-rank-three-contact-case-can-be-moved).
At any vertex a nonzero dependency needs at least three nonzero
forces, hence all its internal edges are activated. Propagation
reaches the remaining deficient vertex, a contradiction.

For three or more distinct terminals this makes the displayed
collinearity avoidable in a nearby faithful drawing, even when
the carrier is allowed to move. Motions preserving collinearity
can realize only two independent transverse velocities, given
by a varying linear functional on the original carrier. The
dual conclusion holds for concurrency of degree-two line
terminals. In particular a proposed literal concurrency gadget
with four such outputs and an additional unused degree slot
cannot force concurrency in every faithful drawing. Gadgets
that encode a projective invariant or use up every degree slot
are outside this obstruction.

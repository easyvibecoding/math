# Realizability across a cyclic five-edge cut

**Theorem.** Exact real point-line realizability is in `RP` on connected
cubic bipartite graphs that have a cyclic edge cut of size at most five.
Every real yes-instance in this class has a rational realization.

A cut is cyclic when both induced sides contain a cycle. Four-cycles
give immediate no-instances. The [four-edge proof](FOUR-CUT.md) covers
smaller cuts. For five edges the method is different. Four crossing
incidences are linear constraints on the relative projectivity. The
fifth is the determinant of a two-by-two matrix. The determinant test
works because the allowed images have dimension at least three.

## 1. Contact conditions

Take a minimum cyclic cut of size five. Its two sides are connected
because any component of either side needs at least three cut edges.
Its five endpoints on each side are distinct. Moving an endpoint with
at least two cut edges across the cut would preserve a cycle on each
side and decrease its size. The difference of crossing edge counts of
the two polarities is divisible by three, so the counts are four and
one. Use the notation

```text
pᵢ ∈ Lᵢ  (i = 1, 2, 3, 4),     a ∈ T(M).
```

Here the source piece B has points `pᵢ` and line `M`. The target
piece A has lines `Lᵢ` and point `a`. In the first four conditions
`pᵢ` denotes its image under `T`. All five ports in either piece
have degree two inside that piece. Write `V_B,V_A` for the two
three-dimensional coordinate spaces, regard `M` as a vector plane in
`V_B`, and let `q: V_A → V_A/⟨a⟩` be the quotient.

For fixed faithful drawings of the pieces set

```text
K = {T ∈ Hom(V_B,V_A): Lᵢ(T pᵢ) = 0 for each i},
H = {q ∘ T|M : T ∈ K} ⊆ Hom(M, V_A/⟨a⟩).
```

When `T` is invertible, the final incidence holds precisely when
`Q(T) = det(q ∘ T|M) = 0`. The other tests are nonzero conditions
including `det T ≠ 0`, within-part distinctness and all nonincidences.

**The image has dimension at least three.** Put
`I = {i : pᵢ ∈ M}`, `J = {i : a ∈ Lᵢ}`. Both sets are known from the
piece graphs and have size at most two. If an index belongs to both,
the two distinct points `T pᵢ,a` on the two distinct lines
`Lᵢ,T(M)` would give a four-cycle. Reject this case.

The annihilator of `K` is the span `F` of the four elementary
tensors `Lᵢ ⊗ pᵢ`. The annihilator of `H` in its four-dimensional
ambient space identifies with `F ∩ (a^⊥ ⊗ M)`. For a representation
of an element of this intersection as `Σᵢ αᵢ Lᵢ ⊗ pᵢ`, its
coefficients satisfy

```text
Σᵢ αᵢ M(pᵢ) Lᵢ = 0,     Σᵢ αᵢ Lᵢ(a) pᵢ = 0.
```

If `|I|=2`, the first equation kills the two coefficients outside
`I` and the second kills those in `I`. If `|I|=1`, the first
equation leaves at most one free dimension outside `I` because three
distinct line normals span at least two dimensions. The second
equation determines the coefficient in `I`, since its multiplier
`Lᵢ(a)pᵢ` is nonzero there. The cases `|J|=2,1` follow by reversing
the roles of the equations. If both sets are empty and either family
of port vectors spans three dimensions, one of the equations already
has nullity one. Finally, if both spans have dimension two, write
`S_B = span(pᵢ)`, `U_A = span(Lᵢ)`. Then

```text
(U_A ⊗ S_B) ∩ (a^⊥ ⊗ M) = (U_A ∩ a^⊥) ⊗ (S_B ∩ M).
```

The identity follows by using bases adapted to each pair of subspaces.
Both intersections on the right have dimension one since `I,J` are
empty. In every case the codimension of `H` is at most one.

The determinant on real two-by-two matrices has signature `(2,2)`.
For example `det [[x+y,z+w],[z-w,x-y]]=x²+w²-y²-z²`.
Every subspace of dimension at least three meets a positive and a
negative plane in a nonzero vector, so `Q` on `K` is indefinite.
Regular points are dense in its real zero set. At a singular zero
the associated bilinear form vanishes against every vector, so
adding a small multiple of any regular isotropic vector gives a
regular zero.

## 2. The rank-three contact case can be moved

The four forward linear equations have rank at least three. Moreover,
rank three requires that all four source ports be collinear and all
four target lines concurrent. To see this, take a minimal dependent
set of `s ≤ 4` of the tensors `Lᵢ ⊗ pᵢ`. All its coefficients are
nonzero. If the `pᵢ` in the set have rank at least `s-1`, then every
vector of coefficients obtained by evaluating the `Lᵢ` lies in a
space of dimension at most one. This would make all the `Lᵢ` in
the set proportional. The same argument reverses the two families.
Distinctness therefore requires `s=4` and rank two for both families.
Applying the same argument to any three proves the lower bound three.

**Four independent transverse velocities in B.** At a drawing where
the four B ports are on a carrier `S`, keep the carrier fixed and
measure their four first-order displacements away from it. The map
from infinitesimal motions of the B drawing to these four numbers is
surjective. Here is a differential proof.

Work in local affine charts for the projective coordinates. At a
point incident with two distinct lines the two incidence derivatives
with respect to the point alone are independent. The dual statement
holds at a line. In fact, the incident homogeneous normals vanish on
the point ray and their restrictions to a two-dimensional chart
complement give the corresponding independent covectors. One
incidence derivative is always nonzero.

Consider any linear relation among the derivatives of the internal
incidences of B and the four equations `pᵢ ∈ S` with `S` fixed.
The carrier differs from every named B line since it contains four
distinct labelled points. At any old vertex a nonzero coefficient
in the relation must be accompanied by two other nonzero
coefficients. Every old vertex has total degree at most three when
the four new forces are counted. Therefore a nonzero coefficient
propagates along all old incidences of its endpoint. Connectivity
then brings a nonzero coefficient to the deficient line port
`M`, where only two internal incidences are available. This is
impossible. The derivatives of all the equations in the relation
are thus independent. In particular the internal equations define
a smooth manifold locally. Independence of the four added
derivatives modulo the internal ones gives the asserted
surjectivity. This argument concerns derivatives of the four
measurements and allows other points to lie on the unlabelled carrier.

Now start with a faithful glued drawing of forward rank three,
already expressed in a common frame, so the starting `T` is the
identity. Let `S` be the carrier of the four B point ports and
`O` the concurrence of the four A line ports. The point `O` is
off `S`. Otherwise two or more of the distinct `Lᵢ` would equal
`S`, since each contains the distinct point `pᵢ` of `S`.
Choose the third coordinate direction to be `O`, with `S` the
first two-coordinate plane. The projection of `T|S` onto that
plane must preserve all four different rays. A linear map on the
plane preserving at least three different rays is scalar, including
the zero map. Thus the full forward solution space has the form

```text
T = [ λ Id₂   v ]
    [  wᵀ    z ]
```

with `v,w ∈ R²`. Locally set `λ = 1` for the projective scale.
By indefiniteness, choose a nearby faithful regular zero of `Q`
in this affine slice. Homogeneity ensures that regularity on
`K` is preserved on the slice, since the derivative in the
radial direction at a zero is zero. The resulting relative
placements with A and B fixed form a four-dimensional manifold
locally. The subspace with a fixed value of `v` has dimension
three, so `v` takes at least two nearby values.

Let `α` be the unique forward row dependence, up to scale.
Its four entries are nonzero by independence of any three rows.
For an infinitesimal motion of B, the missing compatibility of
the four differentiated forward equations is the functional

```text
ℓ_v(dp) = Σᵢ αᵢ Lᵢ(T dpᵢ).
```

At two different values of `v` its difference is
`Σᵢ αᵢ Lᵢ(v-v') dzᵢ`, where the `dzᵢ` are the four transverse
velocities. This is a nonzero functional. The `Lᵢ` restricted
to `S` span the dual plane, the `αᵢ` are nonzero, and the four
velocities are independently available. At one of the two faithful
regular placements `ℓ_v` is therefore nonzero.

Allow T and B to move at this placement, keeping A fixed. The
derivatives of the four forward equations and the final determinant
equation have full rank five jointly. Indeed the T directions
give rank four because the forward rows have rank three and the
determinant is regular on their kernel. A B direction with
`ℓ_v ≠ 0` supplies the missing rank. The tangent space of the
joint solution manifold projects onto precisely `ker ℓ_v` in
the B tangent space, since the T directions can solve every
remaining compatible linearized equation. Its transverse
velocities consequently have dimension at least three. Velocities
of four points remaining collinear have dimension at most two
in these four coordinates, since their transverse velocities
would have to be the values of one linear functional on `S`
at the four ports. Choose a tangent with at least one triple
determinant having nonzero derivative. The implicit function
theorem gives an actual joint motion with that tangent.
Faithfulness persists by openness. After the motion B has
noncollinear ports and the forward rank is four.

## 3. A single quadratic and an identity test

Use the peeling coordinates for the two pieces. For the rank-four
case solve the forward linear constraints on T with any nonsingular
four-column pivot. The other five entries are free variables.
All coefficients are rational functions of the piece parameters.
Build the quotient and restriction defining `Q` in local charts
by choosing bases of `a^⊥` and `M` from cross products with
coordinate axes. The finitely many pivot and basis choices have
size bounded independently of the graph.

Let `P` be the product of the open guards on T, including its
invertibility and all exactness tests. At fixed real piece parameters
the preceding signature argument makes `Q` indefinite. Hence
there is an allowable T if and only if `Q` does not divide `P`.
For the less immediate direction, diagonalize `Q` over the reals
and divide in a variable with a positive square coefficient. On an
open set of the remaining variables the quadratic has two distinct
real roots because there is a negative direction. If P vanished on
the whole cone then its linear remainder would vanish at both roots
on that open set, forcing the two remainder coefficients to be zero
polynomials.

To test this division symbolically there is no need to diagonalize.
Choose a direction with `Q` nonzero from the five coordinate vectors
and their ten pairwise sums, and make it one coordinate direction.
The leading square coefficient is a nonzero rational function of the
piece parameters alone. Compute the remainder of P in this variable
and multiply by the guards for the valid piece and pivot parameters.
Clear denominators and include their nonzero conditions. The result
is a polynomial specified by a polynomial-size arithmetic circuit.
For example one can reduce the factors of P successively modulo the
monic quadratic, maintaining a linear remainder with rational
coefficients implemented by numerator and denominator circuits.
Specialization commutes with the division on the chosen chart.

A nonzero remainder circuit on some chart is equivalent to
realizability. For soundness specialize at a value where the
resulting polynomial is nonzero, then use the cone criterion. In
the other direction any faithful rank-four placement has a chart and
a nonzero remainder. Section 2 supplies a rank-four placement
whenever a faithful rank-three one exists. The [one-sided identity
test](NOTES.md#1-two-degeneracy-gives-an-identity-test) yields the
`RP` bound. The cut can be found by testing all sets of up to five
edges.

**Rational drawings.** A nonzero chart circuit can be specialized
at rational piece parameters, and the resulting real T can be
chosen rational as well. Over rational piece coordinates `H` is
either all two-by-two matrices or a rational hyperplane. In the
first case the rank-one matrices `u vᵀ` have dense rational
members. In the second case their one additional equation is
`uᵀ D v=0` for a nonzero rational two-by-two matrix `D`. If
`D` has rank one the equation is a product of two rational
linear factors in the two vectors. If `D` has rank two, for
every nonzero u the allowable v are scalar multiples of the
quarter-turn of `Dᵀ u`. The rational rank-one matrices are
dense in both cases. Lift their approximations to K by a
rational linear right inverse and approximate the kernel
component rationally. Invertibility, distinctness and
nonincidences survive sufficiently close approximation.

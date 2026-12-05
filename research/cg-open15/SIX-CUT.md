# Six crossing incidences can require an irrational gluing

This is a fixed-exterior obstruction at a balanced six-port interface.
It does not force irrational coordinates in a cubic graph whose
exterior can move. The previous
[fixed-exterior cycle example](NOTES.md#4-a-single-quadratic-for-the-last-cycle)
also gives a quadratic extension. Here the relative projectivity
calculation isolates the obstruction in six points and six lines.

Use A points `aᵢ=eᵢ` and lines with normals `Lᵢ=eᵢ` for
`i=1,2,3`. Thus the A labels form a six-cycle. Use B points
`pᵢ=eᵢ` and B line normals

```text
M₁=(1,1,1),    M₂=(1,0,1),    M₃=(1,1,2).
```

The only internal B incidence is `p₂ ∈ M₂`. Join the two
drawings by the matching constraints `T pᵢ∈Lᵢ` and
`aᵢ∈T(Mᵢ)`, prohibiting all other mixed incidences and
same-kind coincidences.

The first three conditions say the diagonal of T is zero.
Write the off-diagonal entries as

```text
T = [ 0  A  B ]
    [ C  0  D ]
    [ E  F  0 ] .
```

Faithfulness requires every displayed off-diagonal entry to be
nonzero. Define `x=E/F`, `y=C/D`, `z=A/B`. The last three
conditions use the respective columns of the adjugate. They are

```text
−DF+DE+CF=0,   BF+AE=0,   AD+BC−2AC=0.
```

They give `x+y=1`, `xz+1=0`, and `z+y−2yz=0`.
Elimination gives `x²+x−1=0`. Since there is no rational root,
there is no rational relative projectivity meeting the exact
incidences.

For either real root, take `B=D=F=1`, `y=1−x`, and
`z=−1/x`. The determinant of T is `−x≠0`. The nine evaluations
of the A points on the moved B lines, up to a common nonzero
scale, are

```text
[ 0    −x      −x ]
[ −x    0      −1 ]
[ y    −1−x     0 ] .
```

Every off-diagonal entry is nonzero. Every moved B point has exactly
two nonzero coordinates, so it cannot coincide with an A point.
The evaluations above similarly exclude coincident line directions.
The exact real gluing therefore exists for both roots.
[Lean algebra and absence of a rational root](FiveCut.lean)

## The general balanced interface

For a cyclic cut of size six, the polarity counts are either
zero and six, or three and three. If the cut is a minimum cyclic
cut then its endpoints are distinct, by the same vertex move
as in the five-edge proof. In the balanced case prescribe the
three moved B lines `Nⱼ=T(Mⱼ)` in the respective pencils through
the three A points. With each `Nⱼ` fixed, the forward conditions
give three linear equations on T and each moved line gives two
more. There are nine homogeneous linear equations in nine entries
of T. Their determinant, in homogeneous coordinates on the
three pencils, has degree at most two in each pencil. A zero is
necessary. At coefficient rank eight, the unique kernel
direction suffices exactly when its matrix is invertible and
the guard checks pass. Lower-rank fibres require testing the
guards on their entire kernel. This supplies an elimination
form for fixed pieces, with the irrational example above
showing why rational identities alone do not settle it.

## A sufficient test via a rank-two limiting matrix

There is also a constructive real-positive test. Take
`N₁=N₂=N=a₁a₂` and choose a line `N₃` through `a₃`.
The two equal-line conditions imply `N T=0), since the two
distinct source planes `M₁,M₂` span the source space. The
coefficient rank is therefore at most eight. Suppose its rank
is eight, its kernel matrix `T₀` has rank two, and
`k=ker T₀` is on neither `M₁` nor `M₂). Write
`b=M₁∩M₂`. In this situation `T₀b≠0`.

Move `N₁,N₂` in their respective pencils, with (N_3)
fixed, in nonzero pencil directions `D₁,D₂). At rank eight
there is a smooth relative placement curve in the pencil
parameters near `T₀`. To see this, impose a fixed nonzero
linear normalization of T and differentiate the nine linear
equations. The compatibility condition on the right-hand side
for variations `sD₁,tD₂` is

```text
(sD₁−tD₂)(T₀ b) = 0 .
```

Indeed this is necessary for the two assigned restrictions of
`N·dT` to agree on `b`. It is the only condition because the
matrix of the homogeneous system has codimension one in its
target, and this particular compatibility condition is a
nonzero functional. The last assertion follows because
`D₁|N,D₂|N` vanish at different points in the target plane.
Thus the two new parameters provide the missing Jacobian rank.
The implicit function theorem gives a curve with any compatible
nonzero pencil velocity.

On such a velocity the determinant derivative is nonzero. Put
`θ = N·dT`. If `θ(k)=0`, the two equations
`θ+sD₁T₀=μ₁M₁` and `θ+tD₂T₀=μ₂M₂` force both
`μᵢ=0` because `Mᵢ(k)≠0`. Since `T₀` maps onto N,
this would give `sD₁|N=tD₂|N` and consequently `s=t=0`.
For a rank-two three-by-three matrix the first derivative of the
determinant is a nonzero multiple of the pairing of the matrix
variation with the two kernel directions, here `θ(k)`.

For each mixed guard, test its value at `T₀` and its
derivative along the normalized tangent. Require one of those to
be nonzero. For a ray coincidence guard use the three cross
product coordinates, since squaring would erase a first
derivative at zero. If every guard passes, small nonzero
parameters give exact faithful real gluings. The
[exact checker](verify_six_cut.py) verifies such a certificate
using rationals and includes a case where the rank-eight
starting condition fails.

The replay also gives a 20-vertex cubic graph with a cyclic cut
of size six and no smaller cyclic cut. Its two pieces each
consist of two triples on intersecting lines and three of the
four joins between their other points. The exact first-order
certificate passes all 94 mixed guard tests for the full pieces.

The certificate is itself detectable by a polynomial identity
test with the pieces free. Parameterize both sides by peeling
and choose `N₃` via a free cross product with `a₃`. Solve for
`T₀,k,dT` with nonzero pivot charts. The coefficient rank at
the collapsed contact is at most eight identically, so a
nonzero eight-minor suffices there. The two coinciding carriers
also force `rank T₀≤2` identically. On the surviving charts,
the hypotheses and each guard-value-or-derivative test are
polynomial nonvanishing after clearing denominators. The
identity test certifies existence of this sufficient witness.
The coordinate-triangle case realizes the six contacts but
fails the rank test for this prescribed collision. The
criterion leaves other six-edge-cut cases undecided.

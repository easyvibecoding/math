# Realizability across a cyclic four-edge cut

**Theorem.** Exact real point-line realizability for connected cubic
bipartite graphs with a cyclic edge cut of size at most four is in
`RP`. Every realizable graph in this class has a rational realization.
Here a cut is cyclic if both induced sides contain a cycle. A four-cycle
in the input is an immediate no-instance.

The proof uses the polynomial coordinates for connected noncubic
subcubic pieces from [the working note](NOTES.md#1-two-degeneracy-gives-an-identity-test).
The decisive step is that the four crossing constraints can be imposed
using rational coordinate formulas on a finite number of charts.

## The four ports on each side

The [two- and three-edge cases](NOTES.md#3-a-nontrivial-three-edge-cut-also-admits-an-identity-test)
handle any smaller cyclic cut. A cubic bipartite graph has no bridge
because the difference of the two crossing edge counts is a multiple of
three. Every two-edge cut is cyclic, since a forest side with `v > 0`
vertices has at least `3v - 2(v - 1) = v + 2` departing edges.
We may therefore assume that both induced sides A and B of the four-edge
cut are connected. If a side were disconnected, each of its components
would need at least three departing edges, exceeding the cut size.
Both sides are noncubic and can be built by joins and meets.

The endpoints on either side are distinct. If a vertex supplies two or
more cut edges, its degree within its own side is at most one. Moving it
across the cut preserves a cycle on each side and decreases the cut to
at most three. There are two crossing edges of each polarity, again by
the difference-of-counts identity.

Use the names `p₁ ∈ L₁, p₂ ∈ L₂, a₁ ∈ M₁, a₂ ∈ M₂` for the four
crossing incidences. Here `aⱼ,Lᵢ` are on side A and `pᵢ,Mⱼ` are on
side B. Keep A fixed and move B by a projectivity. Let `S₀` be the
carrier of the two B points and `S` its image. One of the lines `Mⱼ`
can equal `S₀`. This occurs precisely when both port points are
incident with that line in B. At most one of the named B lines equals
the carrier.

## Eliminating accidental contacts with the carrier

Suppose neither B line equals `S₀`. From any faithful real drawing we
can obtain one with both `aⱼ` off `S` by a small motion of B alone.
Faithfulness is open within the equations for the required incidences.

In the initial drawing use coordinates where the B points are
`e₁,e₂` and `S` is `z = 0`. Represent the A lines by normals
`L₁=(0,1,m)`, `L₂=(1,0,n)`. Their displayed nonzero coefficients
follow from the two crossing nonincidences. Let `T` move B from its
initial position and perturb its columns near the identity using

```text
X = (1, -m z₁, z₁),     Y = (-n z₂, 1 + δ, z₂),     V near e₃.
```

The first two crossing equations then hold identically. The other two
equations are `Mⱼ · T⁻¹aⱼ = 0`. The derivative of `T⁻¹` at the
identity in direction `H` is `-H`.

* If exactly one A point is on the carrier, relabel the equations so
  that `a₁=(1,s,0)` is on it. Point distinctness gives `s ≠ 0`, and
  `M₁=(s,-1,t)` for some `t`. The derivative of its equation in
  `δ` is `s` and the derivative in `V` vanishes. The derivative of
  the other equation in `V` is `-a₂,z M₂` and is nonzero. The real
  implicit function theorem solves the two equations in `δ` and a
  coordinate of `V` for freely varying small `z₁,z₂`. The derivative
  of `a₁ · (X × Y)` is `-(z₁+s z₂)`, so `a₁` can leave the
  carrier while `a₂` remains off.
* If both A points are on the carrier, write `aⱼ=(1,sⱼ,0)` and
  `Mⱼ=(sⱼ,-1,tⱼ)`. Here `s₁,s₂` are nonzero and distinct. Divide the
  derivative row for equation `j` by `sⱼ`. Its entries in
  `(z₁,z₂,δ)` are
  `(-(m+tⱼ)/sⱼ, n sⱼ-tⱼ, 1)`. The two rows coincide exactly when
  `tⱼ = n sⱼ-m` for both `j`. This is precisely the condition that
  `M₁,M₂` pass through `L₁ ∩ L₂=(-n,-m,1)`. The intersection of
  `M₁,M₂` is off `S` because the lines meet `S` at two different
  points. In the coincident-intersection case a small projectivity
  fixing `S` pointwise moves only the B intersection, preserving
  all four crossing constraints and every guard. For example, add
  multiples of the third coordinate to the first two coordinates.
  Now the two rows are independent. The implicit function theorem
  gives a local curve of solutions with `V` fixed and a nonzero
  tangent in the kernel of these rows. That tangent has a nonzero
  `(z₁,z₂)` component because the last column of the Jacobian is
  `(1,1)`. The two functionals `z₁+sⱼ z₂` are independent, so at least
  one of the points leaves the carrier. The previous case handles
  the other if it remains on the carrier.

If a named B line is the carrier, relabel it `M₁`. Then `a₁`
has to be on `S` and `a₂` has to be off it by faithfulness.
This is the other chart type.

## Rational charts

Take the source basis `(p₁,p₂,e_k)` of B, trying the three coordinate
axes for `e_k`. Write `(mⱼ₁,mⱼ₂,mⱼ₃)` for the coefficients of
`Mⱼ` in this basis. Choose the first two columns `X,Y` of the target
basis as follows.

* For the off-carrier case choose `X ∈ L₁` and `Y ∈ L₂` freely
  using cross products with free triples.
* For the named carrier case choose a normal `D` through `a₁` as
  a cross product of `a₁` and a free triple. Take independently
  scaled nonzero `X=L₁ × D` and `Y=L₂ × D`. The carrier differs
  from both `Lᵢ` in any faithful solution because otherwise the
  opposite B point would gain an unlisted incidence.

In either case require that `(X,Y,V)` be a basis and that
`Δⱼ=aⱼ · (X × Y) ≠ 0` for each A point in an off-carrier equation.
For a B line other than the named carrier, its equation becomes

```text
Cⱼ · V + mⱼ₃ Δⱼ = 0,
Cⱼ · V = mⱼ₁ aⱼ · (Y × V) + mⱼ₂ aⱼ · (V × X).
```

The named carrier equation holds by construction when present. In
each remaining equation the row is nonzero, since
`Cⱼ · X = -mⱼ₁ Δⱼ`, `Cⱼ · Y = -mⱼ₂ Δⱼ`, and at least one of
`mⱼ₁,mⱼ₂` is nonzero. With two off-carrier equations the rows are
independent at any solution. If `C₂ = λ C₁`, evaluation on `X,Y`
and compatibility of the constant terms give
`Δ₂(m₂₁,m₂₂,m₂₃)=λ Δ₁(m₁₁,m₁₂,m₁₃)`. This contradicts the
distinctness of the original B lines.

Solve one or two coordinates of `V` by Cramer's rule and leave the
other coordinates free. There are at most three pivot choices for
either number of equations. Include determinant and denominator
guards, and test distinctness, nonzero representatives and every
unlisted point-line incidence. Equations are already imposed by the
construction. The small-motion argument and the row-rank calculation
show that every real yes-instance is reached by some chart. Every
passing chart gives a faithful realization.

After clearing denominators, the product of the guards in each chart
is a polynomial given by a polynomial-size integer arithmetic circuit.
The earlier [identity test](NOTES.md#1-two-degeneracy-gives-an-identity-test)
applies to these constantly many circuits. A nonzero chart polynomial
also takes a nonzero value at a rational assignment, proving the
rationality assertion. Testing up to four deleted edges finds a
cyclic cut in polynomial time.

The proof leaves the cyclically five-edge-connected case. In particular,
a four-edge cut isolating an adjacent point and line is outside the
theorem.

# Abelian group labels and realizations on a cubic

This route gives a deterministic polynomial-time test for the
cuspidal cubic and a sharp obstruction at ten points. There is
a geometric `(10₃)` configuration whose points in every faithful
realization avoid lying together on any real plane cubic. For
this statement a cubic is the zero locus of any nonzero
homogeneous polynomial of degree three.

Let `A` be the line-by-point zero-one incidence matrix. Set

```text
U = Z^{points} / ⟨rows of A⟩.
```

Its marked generators are the point labels. A labelling in any
abelian group with sum zero on every listed triple is precisely a
homomorphism from U to that group. Ellis, Nash, Needleman and
Raney already use the integer row-space obstruction to distinct
labellings and the rational nullspace criterion for integral
labellings. Their common-sum convention gives the same
obstructions because a row combination giving a point
difference has coefficients summing to zero.
[Non-magic Hypergraphs, Main Theorem and Theorem 7](https://arxiv.org/pdf/1802.10392#page=12)

## Realization on two fixed cubics

**Cuspidal cubic.** A faithful drawing with its points on the
smooth part of `Y² Z = X³` exists exactly when
`ker_Q A` contains a vector with pairwise distinct entries.
Use the parametrization `t ↦ [t:1:t³]`. For distinct parameters
the determinant of the three rays is, up to sign, the product
of the three differences and the sum of the parameters. Every
nonzero line equation restricts to a nonzero polynomial of
degree at most three, so no named line can acquire a fourth
point. Thus a distinct null vector gives every required incidence
and every nonincidence. Conversely the parameters of any such
drawing form a real null vector with distinct entries.

Compute a rational basis of the nullspace. A pair of labels is
forced equal precisely when the corresponding coordinate
functionals agree on the basis. If no pair is forced equal,
a rational witness can be chosen in polynomial time. For a
basis `v₀,…,v_{r-1}` try `Σ t^j vⱼ` for nonnegative integer t.
Every pair excludes at most `r−1` values, so a polynomial number
of trials suffices. The rational basis from Gaussian elimination
and the resulting parameters have polynomial bit length.

**Acnodal cubic.** For `Y² Z = X²(X−Z)`, parametrize its smooth
points by `[t²+1:t(t²+1):1]` and include `t=∞). The point has
circle coordinate `(t−i)/(t+i)`, with value 1 at infinity.
The collinearity condition for three different points is that
their three circle coordinates multiply to one. For instance, use
homogeneous parameters `[a:b]` and the ray
`[b(a²+b²):a(a²+b²):b³]`. Its three-point determinant factors
as the three homogeneous pair determinants times the imaginary
part of the product of the three numbers `a+ib`.
Each line restricts to a nonzero homogeneous cubic, so it cannot
meet four different parameters.

Thus this fixed curve admits precisely the graphs for which
one circle-valued character of U separates the marked generators.
If U is finite cyclic, this holds precisely when all generators
are already distinct in U, using a faithful character. More
generally, a Smith decomposition separates the free and torsion
parts. Differences with a nonzero free part can be avoided by a
generic choice of the free characters. The remaining finite
question is whether a single torsion character is nonzero on
all remaining differences. Separate characters for each pair
do not suffice. The same method for the two real components of
a smooth cubic uses a circle character together with a character
to `Z/2Z`.

The curve group laws and use of torsion to construct geometric
configurations are established. The geometric certificates here
test the applicability of these constructions to prescribed Levi
graphs.
[Green and Tao, Theorem 2.5](https://arxiv.org/abs/1208.4714) ·
[Halbeisen, Halbeisen and Hungerbühler](https://doi.org/10.2140/iig.2022.19.111) ·
[Elliptic matroids and modular curves](https://arxiv.org/abs/2608.05299)

## Exact controls beyond small cuts

* In the Cremona–Richmond configuration label points by pairs
  `ij` of six elements and lines by the 15 perfect matchings of
  those elements. Set `t_{ij}=3(2^i+2^j)−63` with `0≤i<j<6`.
  The parameters are distinct by their binary expansions.
  Along a perfect matching the sum of the three parameters is
  zero. The cuspidal parametrization gives a direct replay of
  an integer drawing for this classical geometric graph.
  The Levi graph is the Tutte–Coxeter graph, with cyclic edge
  connectivity eight by the theorem for transitive cubic
  graphs. [Incidence description and girth](https://bica.the-ica.org/Volumes/91/Reprints/BICA2020-20-Reprint.pdf#page=3) ·
  [Nedela and Škoviera](https://dml.cz/bitstream/handle/10338.dmlcz/132921/MathSlov_45-1995-5_3.pdf#page=2)
* The cyclic nine-point configuration has an acnodal witness
  modulo 27, with point labels
  `7,22,19,25,13,10,16,4,1` in order. The sums of the listed
  triples vanish modulo 27 and all residues differ.
* The Fano plane has distinct zero-sum labels in
  `(Z/2Z)^3`, one for each nonzero vector, and no faithful
  real drawing. Arbitrary abelian groups give more labellings
  than the groups of real cubics.
* The [20-vertex six-cut positive instance](SIX-CUT.md) also has
  a small integer relative projectivity with columns
  `(-3,-10,-2),(3,0,6),(9,16,2)`. All 30 incidences and
  the full guards pass. Rational realizability of the geometric
  ten-point types has prior results. Sink's analysis goes further
  and proves density of rational realizations under the stricter
  convention that also excludes unlisted collinear triples.
  [Line configurations and K3 surfaces](https://arxiv.org/abs/2312.07542)

## The ten-point obstruction and minimality

For the 20-vertex example, in the order of the five A lines
followed by the five B lines, the coefficients
`(0,−1,0,1,1,0,−1,1,−1,0)` combine the rows to
`e_(A,0)−e_(B,3)`. Thus every group labelling identifies
those two distinct points. In the dual of the same configuration
the coefficients `(−1,0,0,0,1,−1,1,−1,1,0)` on the
transposed incidence rows likewise give `e_(A,1)−e_(B,2)`.
Thus switching which side is the point family cannot avoid
the obstruction.

On an irreducible cubic a labelled singular point would have
intersection multiplicity at least two with each incident line.
The other two distinct labelled points on that line contribute
at least one each, exceeding degree three. All labelled points
must therefore be smooth, and the cubic group law applies.
This contradicts the forced group equality.

The following counts exclude reducible cubics for every geometric
`(10₃)` configuration.

* For a line and a quadratic with no real line component, every
  named line other than the component line must include exactly
  one labelled point on that component. The quadratic accounts
  for at most two points on any such line. If the component is
  unnamed, the ten lines cannot be partitioned into groups of
  three at its labelled points. If the component is named,
  its three points have just six available incidences on the
  remaining nine lines.
* One or two distinct line components cannot support ten named
  lines containing three points each. With three distinct
  components, each named noncomponent line must include one
  point exclusively on each component. A labelled intersection
  of two components could be on no noncomponent line. It would
  require all three components to meet there and all three to
  be named. Those named lines contain at most seven distinct
  points in total, so the ten-point case has no such labelled
  intersection. If `c` components are named, each named
  component then has just six incidences available to cover the
  `10−c ≥ 7` noncomponent lines. If no component is named,
  the ten lines cannot be partitioned into threes at the
  points of each component.

Thus this ten-point configuration lies on no cubic in any
faithful realization. Ten is optimal. The real vector space of
homogeneous cubics in three variables has dimension ten, so
vanishing at any nine or fewer points imposes too few linear
equations to force the zero polynomial.

The [exact replay](verify_cubic_labels.py) checks the integer row
certificate, the circle residues and both rational drawings. The
[Lean algebra](CubicLabels.lean) checks both determinant
factorizations and the explicit forced group equality. The
Bézout and reducibility arguments are written proofs.

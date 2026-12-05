# Eliminating the heights from geometric 3-configuration recognition

GPT-6.2 Astra proposed this route after reviewing the existing
CG-Open15 work. The current local evidence is a written argument and
an exact rational replay. The full case with freely varying abscissas
remains open.

Earlier work split the graph along cuts, froze the outside of a cycle,
or constrained the drawing to a cubic curve. Here one keeps the full
incidence graph and eliminates all vertical coordinates together.
The matrix is the one-dimensional affine rigidity matrix from scene
analysis. The use of its exceptional rank strata and appended
nonincidence rows is the route tested here.
[Gortler, Gotsman, Liu and Thurston](https://arxiv.org/abs/1011.5553) ·
[Jordán and Kaszanitzky, §2.2](https://egres.elte.hu/tr/egres-13-05.pdf#page=5)

The same pencil of equations appears in the planar discriminantal
arrangement. Under point-line duality, fixing the abscissas fixes the
slopes of the dual lines. The triple conditions are the hyperplanes
in the space of vertical translates where three dual lines concur.
This literature studies how the intersection lattice changes with
the slopes. It provides a direct source of methods for the exceptional
abscissas. [Das, Saito and Settepanella](https://arxiv.org/abs/2506.23124)

## Exact condition at fixed abscissas

Choose an affine chart and projection in which the point coordinates
are `(xᵢ,yᵢ)` with distinct `xᵢ`. This loses no real realizations
when the abscissas are free. The set is finite, so the line at infinity
can avoid all named points and lines, and the projection direction can
avoid all joining directions of pairs of named points.

For a listed triple `i,j,k`, make a row with entries
`(xⱼ−xₖ, xₖ−xᵢ, xᵢ−xⱼ)` in those columns and zeros elsewhere.
Stack the rows in `A(x)`. For each forbidden incidence between a
listed line and a point `q`, make a row `g(x)` from two endpoints
of the line and `q`.

**Rank criterion.** A faithful lift at these abscissas exists exactly
when every appended row satisfies
`rank([A;g]) = rank(A)+1`. Identical prescribed triples on two named
lines are rejected first. To see the criterion, every listed
collinearity is a linear equation on `y`, so the available heights
form `ker A`. Each forbidden incidence excludes a hyperplane there.
It is avoidable exactly when its row is outside the row span. A finite
set of proper hyperplanes cannot cover the kernel. Distinct abscissas
separate the points, and checking the forbidden incidences also
prevents any two lines with different triples from coinciding.
Unlisted triples on unnamed lines are unrestricted.

For rational abscissas a rational witness is constructive. Given a
rational kernel basis `v₀,…,v_{d−1}`, test
`y=v₀+t v₁+⋯+t^{d−1}v_{d−1}` at successive integer `t`.
Each guard is a nonzero polynomial of degree at most `d−1`, so
`1+(d−1)·number_of_guards` trials suffice.

**Why generic abscissas fail in the hard part.** The kernel always
contains `1` and `x`. If the rank is `n−2`, these are the only
two basis directions and every lift puts all points on one line.
In a connected cubic Levi graph with no cyclic three-edge cut, every
set of `n−2` rows is generically independent. Indeed, for a nonempty
subfamily S of at most `n−2` lines, `|N(S)| ≥ |S|` by cubicity.
Equality would make `S ∪ N(S)` a component. A surplus of one gives
a three-edge cut because all `3|S|` edges from S end in N(S).
Both sides have more than one vertex, and a side of a cubic
three-edge cut with more than one vertex necessarily contains a
cycle. Thus `|N(S)| ≥ |S|+2`. This is precisely the sparsity
condition for generic independence of the selected rows by the
one-dimensional case of [Whiteley's criterion, Theorem 2.6](https://egres.elte.hu/tr/egres-13-05.pdf#page=6).

## One free abscissa

Fix `n−1` distinct rational abscissas and allow only `x_v=t`
to vary. The unknown appears in at most three rows of `A`.
Every minor of `A` therefore has degree at most three in `t`.
Every minor after appending one guard has degree at most four.
Five distinct rational trials suffice to identify the generic
rank of every matrix, since a nonzero minor of maximal rank
cannot vanish at all five trials.

If every appended row raises the generic rank, the fiber has a
rational solution. Extract a nonzero maximal minor of each
matrix and choose a rational value away from their roots and the
fixed abscissas. If some appended row fails to raise the generic
rank, a feasible abscissa must lower the rank of `A` itself.
It must then be a root of any one nonzero maximal minor of `A`.
This gives at most three real candidates. Isolate their roots
and check all ranks exactly, skipping duplicate abscissas.
Gaussian elimination, bounded-degree polynomial arithmetic and
the rational sample search use polynomial bit time. This
does not specify which `n−1` abscissas to pin in a general
instance.

## Exact replay

Run from the repository root with Python 3.12 or later. The
replay uses the standard library and the existing exact fixtures.

```sh
python3 -B research/cg-open15/verify_abscissa_rank.py
```

| Graph and abscissas | Rank of A | Forbidden incidences avoidable |
| --- | ---: | ---: |
| Pappus, abscissas `0,…,8` | 7 | 0 of 54 |
| Pappus, unique feasible last abscissa with the other eight fixed | 6 | 54 of 54 |
| The existing 20-vertex graph of cyclic edge connectivity six, abscissas `0,…,9` | 8 | 0 of 70 |
| The same graph, unique feasible last abscissa with the other nine fixed | 7 | 70 of 70 |
| Anti-Pappian, abscissas `0,…,9` | 8 | 0 of 70 |
| Anti-Pappian at the tested rank drop | 7 | 58 of 70 |

For Pappus the pinned abscissas are
`0,2,5,14,17,21,34/5,35/4`, and the unique feasible completion
is `71/7`. The controlling minor from Astra's check is
`51408(71−7t)/5`.

For the [20-vertex graph](SIX-CUT.md) the pins are
`1,3/11,7/17,11/29,1/3,47/147,3/7,71/219,23/59`.
The controlling minor is
`−1024(21t−1)(23t−11)(59t−23)/24106312598907`.
The root `23/59` duplicates a pin, and `11/23` leaves the
rank at eight. Only `1/21` passes all checks. The replay checks
the stated minor formulas at four exact values under the
degree-three bound and builds a full rational drawing from each
successful kernel.

The [Anti-Pappian](MARTINETTI.md) is a negative control for
testing rank alone, also with cyclic edge connectivity six.
Place the four base points in the standard projective frame
and place each of the six remaining points at the intersection
of its prescribed join with the carrier `2X+3Y+5Z=0`.
The required triples hold if the four original lines share
that carrier. Project to distinct rational abscissas. These
abscissas lower the rank, but twelve forbidden incidences
remain unavoidable in every lift.

## Next constrained calculation

With k free abscissas, at most `3k` listed rows can change.
Eliminate all constant rows by Gaussian elimination first.
Each changing row lies in a fixed two-dimensional row space
before elimination because it is supported on one triple
and its entries sum to zero. Thus the remaining rank problem
uses at most `6k` column directions for the listed rows, or
`6k+2` when testing one appended guard. The useful next
question is whether those small rank loci can be searched
with enough freedom in the pins to retain realizations of the
original graph.

The complete-quadrilateral family now places a linear lower bound
on this strategy with independently supplied generic pins. Its
members have minimum cyclic cut six and each of their disjoint
six-point blocks needs at least one free abscissa. Structured pins
that satisfy the block equations are still possible.
[Theorem 2 and exact controls](QUADRILATERAL-PORTS.md#5-a-linear-obstruction-to-generic-coordinate-pinning)

# Local charts for degree-four arithmetic

English · [繁體中文](README.zh-TW.md) · [Proof source](charts.tex)

Every scheme of finite type over the integers or rationals, based at
a real point, has a corresponding local faithful distinct-ray orthogonal
realization scheme in dimension three. The construction gives a finite
connected bipartite graph of maximum degree four without four-cycles.
Near the chosen point the orthogonal equations are isomorphic to an
open chart in the product of the original real scheme with an affine
space. At a rational point all choices can be made over the rationals.

The key step is to identify the local equation scheme, including
nonreduced structure. The inverse maps apply over local rings
with nilpotents, which determines that structure.

| Piece | Prescribed scalar condition | Free coordinates |
|---|---|---:|
| Multiplication cell | Output is the product of the two input values | 8 |
| Constant-two cell | The marked scalar is two | 8 |
| Copy cell | Three marked coordinates read the same scalar on different carriers | 11 |
| Two-center wire | Matched coordinates agree, with reference marks optionally exchanged | 3 |
| Connecting rail point | None | 2 |

Local coordinates for the wire come from its middle carrier's
intersections with the two endpoint carriers and from a ratio describing
the first center. Two central projections determine the other geometric
labels. Recovering those coordinates by unit minors gives the inverse
map over the local coordinate ring. For an addition gate, one
division by the output, a unit at the chosen point, removes the
auxiliary fraction. Translating the input variables and splitting an
even multiple of each polynomial into two positive expressions keeps
all program values away from the forbidden port marks.

The earlier bounded-degree paper supplies the gadgets and generic
exact placement, and its Lean file checks the forward wire identities.
The local inverse and universality argument are written scheme
proofs. [Prior paper](../../bounded-degree-orthogonality/paper.pdf) ·
[Earlier Lean identities](../../bounded-degree-orthogonality/BoundedArithmetic.lean) ·
[Faithful dual change](../../orthogonal-realization-spaces/paper.pdf)

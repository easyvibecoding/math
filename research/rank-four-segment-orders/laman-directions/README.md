# Contact abscissas and rigidity in rank-four segment orders

[繁體中文](README.zh-TW.md) · [Paper](paper.pdf) · [Exact results](results.json) · [Independent review](REVIEW.md)

Given one rational candidate abscissa for each marked intersection of a simple carrier graph, the recursive rank test either identifies a full-rank induced subgraph or constructs a nearby generic rational line layout. Its bit cost is polynomial in the input and requested rational tolerance. Strict separation between the two blocks on each support persists for a small enough tolerance.

Every rank-four profile on a Laman-sparse carrier is realizable. The paper also covers sparse pieces joined through one block per support, Laman circuits with a simple cycle using one block per support, and sign certificates for an oriented chamber of a Laman circuit. Given a circuit, two rational assignments with opposite determinant signs in the same chamber suffice to construct a rational drawing. The general recognition problem still requires finding an abscissa assignment.

The replay cross-checks 120 seeded inputs against all induced vertex subsets and checks 26,456 literal point–segment pairs. It includes a hidden full-rank obstruction, a two-level lift and a circuit chamber where binary labels miss both determinant signs. Lean 4 checks the abscissa error, strict order under coordinatewise minimum and the affine zero interpolation.

[Finite levels and parameter slices](parametric-slices/README.md) gives the nine-level static construction, four-level geometric obstructions and a fixed-dimensional decision algorithm.

[Rigidity-cluster decomposition](rigidity-clusters/README.md) reduces any rank-four profile to disjoint induced clusters of overlapping rigidity circuits and gives a rational assembly algorithm.

[Short block cycles](high-connectivity-stress/README.md) combines row relations in a highly connected quartic core and gives an exact tied-cycle test for a connected loopless suppressed complement. Mixed direct and indirect links can obstruct tying even in realizable profiles.

Every rank-four profile on a `(2,2)`-sparse carrier has a rational layout by [the subquartic circuit construction](circuit-construction/README.md). Unrestricted recognition reduces to the four-regular cores and the cores with exactly two cubic supports.

## Reproduction

The archived run used Python 3.15.2 and Lean 4.19.0 on macOS arm64. From the repository root run:

~~~sh
dir=research/rank-four-segment-orders/laman-directions
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/LamanDirections.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

Use `python3 -B "$dir/replay.py" --input candidate.json` to supply a candidate. The JSON fields are `blocks`, a list of lists of neighbor blocks indexed from zero, `abscissas`, triples `[u,v,"value"]` covering each marked contact once, and `error`, a positive rational tolerance as a string. The output gives rational line equations `ax+by+c=0` or the induced full-rank subset at the proposed candidate.

[Interlaced block cycles](interlacement-stress/README.md) exactly characterize unit circulation dependencies and supply sufficient conditions at high cut size.

[Two cubic supports and a spanning block trail](spanning-trail/README.md) classifies the one-path, one-spanning-cycle case with all edge-cut sizes.

[Separating closed block trails](two-closed-separation/README.md) proves realizability for quartic profiles with at least three block cycles and essential cut size six. It gives additional two-cycle sufficient conditions and a three-cycle obstruction across a two-contact cut.

[Two repeated supports](single-private-pair/README.md) classifies the two-cycle case with one private support in each cycle. Its constructions require no cut bound.

[Essential six-cut recognition](low-private-trail/README.md) gives a polynomial-time classification for simple four-regular carriers with every essential cut of size at least six, allowing free supports.

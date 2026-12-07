# Comparing oriented sides on separate rank-four references

English · [繁體中文](README.zh-TW.md) · [Draft PDF](paper.pdf) · [TeX source](paper.tex) · [Previous reference-transfer result](../reference-transfer/README.md) · [One-sided reinsertion and fixed-input audit](../../../one-sided-insertion/README.md)

Two split contact triangles compare the signs of two signals on separately oriented references. Each reference is directed from its labelled pivot block to its anchor block. The old references stay separate. The comparison adds a shared auxiliary reference and a doubly incident signal on the two new carriers. The ordinary auxiliary split forces agreement and the crossed split forces disagreement in every legal drawing. Each direct comparison adds 13 vertices and six segments. No fixed coordinates or planarity hypotheses enter this direction.

## Extension of fixed inputs

The previous parallel example has input areas `−1/2,+1/2` and requires the crossed mode. The direct crossed construction cannot attach to any co-oriented parallel input references. For the exact archived input, the direct construction in either mode is geometrically blocked with all old marks fixed. Moving the right signal and its owner to `x = 5/4` supplies the agreement control.

One relay per lane makes both comparison modes work on those respective fixed inputs and on an open neighbourhood of each input drawing. The replay includes a rational tilt of the right reference in each case. The extensions keep all 12 old marked positions and all six old segment hulls. The reference segments created by the relays may be enlarged at the next attachment. Arbitrary fixed-input extension of the buffered geometry is open.

## Joining and closing comparisons

Identify the two entire reference rows and the degree-one signal for each shared lane. Every attached comparison contributes one pivot and one anchor on that reference. A shared signal now belongs to exactly two carriers. A cycle with `n` comparisons has `16n` vertices and `8n` segments. Every segment has four vertices and every vertex has degree two. Parity forces an even number of crossed comparisons. Conversely, appropriate small rational perturbations of two prototype ports realize every balanced cycle and every path. The construction uses logarithmic bit length per coordinate and runs in polynomial time when given the signed graph. The replay includes compatible two-comparison joins and balanced three-comparison cycles with zero or two crossed comparisons. A single crossed comparison in the three-edge cycle yields an exact obstruction on 48 vertices and 24 segments.

The new class is governed by signed-graph balance. General rank-four recognition still requires a different argument. [Dobler et al., Section 7](https://arxiv.org/html/2411.13985v4#S7)

## Renewable turn ports

Theorem 5 gives an input and output of the same type on two intersecting split supports. Every nondegenerate input extends with its old marked positions fixed. The relay preserves or reverses the determinant sign according to the named blocks. The explicit collinear control is legal before the relay and fails its nondegeneracy assumption. A direct fork of this relay would exceed the one remaining slot on its first row.

Proposition 6 connects turn ports and open side ports. The replay checks both signs through two successive turn relays between a writer and a reader. At triangle arms the port signs agree. For a cycle of four or more supports, Theorem 7 constructs every joint sign assignment. Proposition 8 bounds the arms of an edge-connected union of triangles and covers all budget-compatible three-arm placements on a six-support cycle with one chord.

## Two frames sharing three supports

Theorem 9 compares the orientations of two core triangles through three shared exterior rows. If their directions agree on all three rows or reverse on all three, the orientation product is the parity of the ear permutation. Reversing only one or two rows permits both products. The twelve rational certificates cover the normal forms. Proposition 10 gives reversed-orientation witnesses after deleting either kind of marked contact in the coherent identity join.

Theorem 12 constructs a rational drawing of every network of these frames when each exterior row is used by at most two frames. A common-pole drawing exists unless two frames share all three rows with mixed alignment. The mixed component is drawable by the earlier two-frame certificates. The same direction construction gives a criterion for single-variable paths from a satisfying assignment to its complement in signed three-variable NAE clauses with at most two occurrences per variable.

Theorem 14 changes the three core splits. All 27 choices have rational layouts. Exactly 16 have a common-pole layout, of which 13 can use balanced exterior directions. The necessity analysis uses the signs of the three corner parameters and their differences.

Theorem 15 uses the \(\mathrm{MMM}\) split to force the three exterior marked spans to be pairwise disjoint. Every two standalone disjoint spans satisfying the joining-line condition extend with both original rows fixed. Three prescribed pairwise disjoint rows can fail to extend. The replay checks a rational example with nonparallel supports, five fixed positive inputs and two negative controls.

Proposition 16 classifies the split words that accept any two prescribed exterior supports and gap points with a balanced direction triple. Exactly 25 work. For \(\mathrm{MMM}\) and \(\mathrm{TMT}\) the two gap points cannot both be the support intersection. The \(\mathrm{TMT}\) obstruction needs balance, and the replay includes an unbalanced crossing.

Theorem 17 constructs networks of changed frames by deleting and then reinserting eligible vertices with at most two fixed exterior rows. It covers forests and additional cases with cycles, including an exceptional component with two cycles. A cyclic core where the procedure stops remains outside the theorem. [The prototype bank](altered-frame-witnesses.json) covers all eleven cyclic word classes. [The two-row bank](two-ear-altered-witnesses.json) covers the 25 positive two-row cases. Lean checks the scalar exclusion for balanced \(\mathrm{TMT}\).

## Replay

Run from the repository root. The exact replay was checked on arm64 macOS with Python 3 and Lean 4.19.0.

```sh
dir=research/rank-four-segment-orders/seam-reuse/joint-bridges/side-comparison
python3 -B "$dir/replay.py" > /tmp/rank-four-side-comparison.json
cmp "$dir/results.json" /tmp/rank-four-side-comparison.json
python3 -B "$dir/turn-replay.py" > /tmp/rank-four-turn-ports.json
cmp "$dir/turn-results.json" /tmp/rank-four-turn-ports.json
python3 -B "$dir/ear-frame-replay.py" > /tmp/rank-four-ear-frames.json
cmp "$dir/ear-frame-results.json" /tmp/rank-four-ear-frames.json
python3 -B "$dir/frame-network-replay.py" > /tmp/rank-four-frame-networks.json
cmp "$dir/frame-network-results.json" /tmp/rank-four-frame-networks.json
python3 -B "$dir/split-frame-pole-replay.py" > /tmp/rank-four-split-frame-pole.json
cmp "$dir/split-frame-pole-results.json" /tmp/rank-four-split-frame-pole.json
python3 -B "$dir/noncrossing-frame-replay.py" > /tmp/rank-four-noncrossing-frame.json
cmp "$dir/noncrossing-frame-results.json" /tmp/rank-four-noncrossing-frame.json
python3 -B "$dir/altered-frame-replay.py" > /tmp/rank-four-altered-frames.json
cmp "$dir/altered-frame-results.json" /tmp/rank-four-altered-frames.json
lake env lean -DwarningAsError=true "$dir/SideComparison.lean"
lake env lean -DwarningAsError=true "$dir/TurnPorts.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
```

[Results](results.json) include rational coordinates, segment hulls, incidence tables and sign data. [Lean](SideComparison.lean) checks interval block separation, the scalar comparator, the two direct geometric obstructions in affine coordinates, and the parity implication. The reduction from plane incidences to these scalar hypotheses and the general rational construction are proved in the paper.

The [turn results](turn-results.json) record all reference attachments and the coverage of the [chord certificates](turn-chord-witnesses.json). [Lean](TurnPorts.lean) checks the determinant, area and capacity steps. The finite replay verifies the literal point–segment pairs.

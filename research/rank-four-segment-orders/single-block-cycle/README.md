# One block cycle in rank-four segment orders

[繁體中文](README.zh-TW.md) · [PDF](paper.pdf) · [TeX](paper.tex)

Proposition 1 recasts the determinant parity equations as local orientation rules on marked triangles. Theorem 2 constructs a satisfying orientation for a single block cycle. The same construction applies whenever the block-occurrence graph formed by all edges of triangles crossed at two or more sites is a union of paths. The parity result permits further Grassmann–Plücker or geometric obstructions.

Theorem 3 gives a sufficient condition for straight chords based on the circular distances of the partner occurrences of a marked pair. Proposition 4 produces one-cycle carriers on \(h(2h+1)\) supports for each \(h\ge2\) by an explicit modular pairing.

At seven supports, a regular polygon gives opposite signs for two required comparisons at the same support. Exact rational sine enclosures certify the conflict. A rational nonregular polygon with the same cyclic order realizes that prescription. The replay checks 15,088 point–segment pairs across this layout and the modular layouts on 10, 21 and 36 supports. Lean checks the local orientation templates, midpoint argument, and modular identities.

Theorem 8 realizes every single block cycle and every union of block paths by a polynomial-time rational construction. It places the blocks around a circle, translates the shortest chords to tangents, and checks that each marked contact is on the required half-line. Proposition 9 applies the construction with free supports when splitting only the prescribed supports leaves a connected graph or all nontrivial components have odd-degree vertices. Cases with multiple closed components and the general rank-four recognition problem remain open. [Dobler et al., §7](https://arxiv.org/html/2411.13985v4#S7)

Theorem 5 has a complete rational catalogue for every quartic single-cycle prescription through nine supports. A degree-vector count independently verifies the carrier list. Theorem 6 treats arbitrary size when both pairs at every support are marked. The only carriers are \(K_5\), the octahedral graph and cycle squares. A disk argument uses the single-cycle condition, and the cycle squares have explicit tangent layouts.

Theorem 7 settles every single-cycle prescription on \(C_n^2\), at arbitrary size. One operation smooths a support whose two contact pairs are unused. The other operation deletes two consecutive near–far supports and reverses that deletion by tilting two new lines near the old lines. The exact replay checks 16,176 literal point–segment pairs.

Proposition 10 and Theorem 11 give a deletion rule for a block path or cycle that shares at most two supporting lines with the rest. The return fixes all retained support lines and old marked crossings. Proposition 12 shows the threshold is sharp for an unconditional return. Two individually drawable cycles sharing three supports form a five-support obstruction. Lean checks the local crossing formula and incompatibility of the two required signs.

Theorem 13 gives a single layout for simultaneous, independent states on disjoint unmarked pairs of one-occurrence supports. Corollary 14 realizes forests of block components joined by at most two shared supports per pair. Theorem 15 reduces a carrier to its shared supports if at most two shared supports per component have contacts to private supports. This reduction also applies to some cyclic interactions.

Theorem 16 realizes a cycle of components joined by one- or two-line bundles under the stated private-return conditions. It works even with four active shared supports in every piece. The rational replay checks rings with five, nine and twenty-one pieces, including marked bundle crossings, isolated grid returns, and the two-contact smoothing.

Theorem 17 aligns up to three bundle directions at each component and interpolates the two endpoint offsets of every guide. The interaction graph may have cycles and need not be planar. Proposition 18 classifies compatible labeled direction cross ratios on five centers. It obstructs fixed direction requests at four neighbors, within the clustered construction.

Corollary 19 also permits four-neighbor components if no two are adjacent. Each new center is chosen on the conic for its requested cross ratio and avoids all earlier lines. Two adjacent centers with the same three other neighbors illustrate an exact compatibility failure for equal prescribed direction ratios.

Theorem 20 allows adjacency among the high-interaction components if they form a forest under the degree conditions stated there. A parent can vary an unassigned guide in an open direction interval, and a four-neighbor leaf is selected on its viewpoint conic. The replay includes an adjacent pair with the same three other neighbors and a five-neighbor branching component.

Theorem 21 closes a single cycle per component of the high-interaction graph, including some with trees attached. For a cycle with constant low-neighbor pair, the remaining guide-ratio condition is a product of one. The replay gives both a feasible product-one choice and prescribed intervals that violate it.

Theorem 22 handles some networks with arbitrarily many interaction cycles. Move selected lower-degree centers after the high-degree centers. A selected center with at most two high-degree neighbors can meet their open ray intervals; every high-degree center must retain at most three other neighbors.

Theorem 23 removes the restriction on the interaction graph when the local private constraints can be smoothed to matched pairs. The fixed-guide replay covers five mutually neighboring components with eight active shared supports per component and no movable lower-degree center.

Proposition 24 and Theorem 25 handle fixed guides when the constrained private graph consists of common-block cycles or paths, and mixed-block trees whose endpoint half-planes intersect. The path case needs no feasibility condition. The replay includes a twelve-support private cycle and mixed private paths in a closed \(K_5\) interaction network.

Theorem 26 extends every generic fixed drawing of the free supports when the constrained private graph has maximum degree two. The cycle construction orders the two free crossings at each switching support and uses different slope scales for the two-switch shared-receiver case. Twenty-eight exact replays check 8,176 point–segment pairs. Lean checks the scalar parameter comparison.

Theorem 27 decides projective gluing of two given rational layouts along three fixed lines, including changes of the affine chart. Separate one-line tests can succeed while the cyclic product of three ratios forbids a common alignment. Theorem 28 forces unequal exterior sides of two transversals in the original carrier and gives six of nine feasible mutual-contact splits. Propositions 29 and 30 bound direct gluing and the option of releasing a corner. With one corner unmarked and the two transversals unmarked with each other, all 1,024 split prescriptions admit a drawing in which a transversal misses the triangle. The replay covers them with 29 rational layouts and 140,800 literal checks, and [TriangleInterface.lean](TriangleInterface.lean) verifies the scalar product laws.

Theorem 31 shows that an exterior transversal on a fully marked triangle has exactly six cyclic ray patterns. Two copies share two sides and one transversal under rank four. Their closing rays satisfy an implication, with exactly eight joint states after the two free intercept signs are included. Proposition 32 shows that any connected direct overlap of fully marked copies uses at most five supports. Four- and five-line replays check 1,728 literal pairs. Lean checks the exterior tests and the scalar implication.

Theorem 33 classifies every split on a cycle square with at least seven supports. A word is unrealizable exactly when it has no same-side split and an odd number of near–far splits. Corollary 34 proves that every such obstruction becomes realizable on deleting one marked point, including a private overlap pin. The seven-line bank checks 189 feasible classes and 72 deletion classes. [CycleSquareClassification.lean](CycleSquareClassification.lean) checks the parity and 44 local polynomial inequalities. The replay accepts a split word using N (near–far), S (same-side), X (the third pairing), and F (free), with optional `--delete U V` or `--open V`.

## Reproduce

Run from the repository root.

~~~sh
dir=research/rank-four-segment-orders/single-block-cycle
python3 -B "$dir/replay.py" > /tmp/rank-four-single-cycle.json
cmp "$dir/results.json" /tmp/rank-four-single-cycle.json
python3 -B "$dir/quartic-catalogue.py" > /tmp/rank-four-quartic-catalogue.json
cmp "$dir/quartic-results.json" /tmp/rank-four-quartic-catalogue.json
python3 -B "$dir/square-lifting-replay.py" > /tmp/rank-four-square-lifting.json
cmp "$dir/square-lifting-results.json" /tmp/rank-four-square-lifting.json
python3 -B "$dir/circular-offset-replay.py" > /tmp/rank-four-circular-offsets.json
cmp "$dir/circular-offset-results.json" /tmp/rank-four-circular-offsets.json
python3 -B "$dir/two-line-return.py" > /tmp/rank-four-two-line-return.json
cmp "$dir/two-line-return-results.json" /tmp/rank-four-two-line-return.json
python3 -B "$dir/component-interfaces-replay.py" > /tmp/rank-four-component-interfaces.json
cmp "$dir/component-interfaces-results.json" /tmp/rank-four-component-interfaces.json
python3 -B "$dir/cyclic-interfaces-replay.py" > /tmp/rank-four-cyclic-interfaces.json
cmp "$dir/cyclic-interfaces-results.json" /tmp/rank-four-cyclic-interfaces.json
python3 -B "$dir/three-directions-replay.py" > /tmp/rank-four-three-directions.json
cmp "$dir/three-directions-results.json" /tmp/rank-four-three-directions.json
python3 -B "$dir/private-cycles-replay.py" > /tmp/rank-four-private-cycles.json
cmp "$dir/private-cycles-results.json" /tmp/rank-four-private-cycles.json
lake env lean -DwarningAsError=true "$dir/CyclicBlockSigns.lean"
lake env lean -DwarningAsError=true "$dir/CircularOffsets.lean"
python3 -B "$dir/triangle-interfaces-replay.py" > /tmp/rank-four-triangle-interfaces.json
cmp "$dir/triangle-interfaces-results.json" /tmp/rank-four-triangle-interfaces.json
python3 -B "$dir/exterior-rays-replay.py" > /tmp/rank-four-exterior-rays.json
cmp "$dir/exterior-ray-results.json" /tmp/rank-four-exterior-rays.json
python3 -B "$dir/cycle-square-classification.py" > /tmp/rank-four-square-classification.json
cmp "$dir/cycle-square-results.json" /tmp/rank-four-square-classification.json
lake env lean -DwarningAsError=true "$dir/CycleSquareClassification.lean"
lake env lean -DwarningAsError=true "$dir/TriangleInterface.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

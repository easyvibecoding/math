# Exact triangle insertion for rank-four segment orders

English · [繁體中文](README.zh-TW.md) · [Local paper](paper.pdf) · [TeX](paper.tex) · [One-sided reinsertion and fixed-input audit](../one-sided-insertion/README.md)

[Follow-up on two simultaneous orders and cyclic obstructions](joint-ports/README.md)

For the nine-support carrier with two private triangles and a shared marked path, all 19,683 block prescriptions have rational realizations. The verifier checks every incidence of the original rank-four, degree-two hypergraph for each of the 9,963 symmetry classes. Each lift has 34 points and 18 segments.

With the other supports fixed, two adjacent degree-three supports can be deleted and restored by testing at most 96 strict linear feasibility systems in two variables, with arbitrary open contact windows. This includes windows lying strictly away from the old corners. Four exact growth controls use 8, 10, 14, and 20 supports belonging to the unbounded three-connected family described in the proof.

Two independent patches can be glued through one strict contact order on a shared support. In a fixed five-support layout, one exact example has independent witnesses on both sides and forces the two shared contacts into the reverse order with a gap of \(59/630\). The same prescription has a literal rational representation when the five supports may move. Separate remote-coordinate projections can lose correlations when both remote contacts matter. The general recognition complexity remains unresolved by these results.

Theorem 5 decides the generic fixed-layout extension for any two missing supports of degree at most four. It includes a common receiver that compares both new marks, and it permits the mutual intersection to be unmarked. The algorithm cuts the two cones of line equations by the pencil through their proposed intersection, reducing the search to strict linear systems in two variables. One six-support profile passes with moved old lines and fails with a particular fixed drawing, by a separate sign calculation. The replay verifies 2,432 literal point–segment pairs. [QuarticSections.lean](QuarticSections.lean) checks the cut-ray and crossing identities and the final scalar inequality.

Theorem 6 gives finite polygonal sets for a single returning point along a tree of one- or two-support nodes. The replay implements single-support propagation and verifies 4,911 literal pairs on two trees, including nested branching. A leaf has a nonconvex return set with a false midpoint under convexification. Proposition 7 gives an exact curved two-remote-contact boundary in the affine coordinates and a separated reciprocal change that makes the full adjacent-cubic port relation polyhedral. Shared reciprocal poles require the same common receiver, which can support at most two patches at this rank.

Theorem 8 gives an exact two-parameter description for two pinned contacts, using signs of bilinear polynomials. A pure five-support carrier has a pair of disallowed pins surrounded by feasible pins. Proposition 9 shows that three boundary arcs of a fixed-window response force both reciprocal poles. Two patches sharing a receiver at different poles then have no single projective port coordinate that makes both responses polygonal. The fixed-window hypotheses are part of that result. The new replay checks 620 literal pairs.

Theorem 10 gives polynomial-time fixed-layout recognition for forests of two-support patches and for cactus networks whose split receivers have fixed orientations. A common receiver has no contacts with other patches. The algorithm compares marks in the actual coordinate of each shared receiver. Directed cycles use nondecreasing fractional-linear transfer with an exact strict closing test. The replay restores two chains and one ring with a supplied cut, verifying 10,225 literal point–segment pairs. [ThresholdPaths.lean](ThresholdPaths.lean) checks strict transfer through a list and the same-direction elimination rule. The full cactus and bit-complexity arguments are in the paper.

## Reproduce

From this directory, use Python 3.12 for the pinned replay.

~~~sh
set -o pipefail
python3 -B build_nine.py | diff -u certificates.json -
python3 -B replay_nine.py | diff -u results.json -
python3 -B controls.py | diff -u control-results.json -
python3 -B two_wings.py | diff -u two-wing-results.json -
python3 -B growth.py | diff -u growth-results.json -
python3 -B adjacent-quartics.py | diff -u adjacent-quartics-results.json -
python3 -B tree-returns.py | diff -u tree-returns-results.json -
python3 -B pinned-ports.py | diff -u pinned-ports-results.json -
python3 -B patch-networks.py | diff -u patch-network-results.json -
python3 -B replay_nine.py --witness 222110110
~~~

The final command emits every exact line, point, and segment for the unfrozen instance. The [control log](control-results.json) includes the tried corner limits, rational reinsertions, checks of the interior formula against the full interval solver, and a two-port coupling example. The [two-wing log](two-wing-results.json) gives separate witnesses, the blocked fixed layout and its unfrozen representation. The [growth log](growth-results.json) records the three-connected examples. The six-line [source bank](../../value-ranked-extensions-2026-12-03/segments/six-line-witnesses.json) and the earlier [eight-line witness bank](../eight-line-cuts/certificates.json) are reused. Replayed with Python 3.12.8 on arm64 macOS. The scripts use only the Python standard library.

From the repository root, compile [ChordWindows.lean](ChordWindows.lean) and the draft.

~~~sh
lake env lean -DwarningAsError=true research/rank-four-segment-orders/nine-line-cuts/ChordWindows.lean
lake env lean -DwarningAsError=true research/rank-four-segment-orders/nine-line-cuts/QuarticSections.lean
lake env lean -DwarningAsError=true research/rank-four-segment-orders/nine-line-cuts/ThresholdPaths.lean
bash scripts/build-papers.sh /tmp/math-paper-preview research/rank-four-segment-orders/nine-line-cuts/paper.tex
~~~

The original Lean file covers the intersection identities, finite strict bound elimination, separation by a strict cut, interior order implications, and the shared-order inequality. The paper proves the geometric extension and scope of the projection. The complete finite coverage is checked in Python.

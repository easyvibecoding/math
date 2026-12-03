# Single-conflict and adaptable chromatic numbers of K6, K7 and K8

English · [繁體中文](README.zh-TW.md) · [Working paper](paper.pdf) · [Zenodo v1](https://doi.org/10.5281/zenodo.24773550)

**Theorem.** The single-conflict chromatic and adaptable choosability numbers of \(K_6,K_7,K_8\) are both \(3,3,4\), respectively. The six-vertex case has a short combinatorial proof. The seven-vertex case reduces to two explicit finite formulas with checked LRAT certificates. An explicit eight-vertex instance blocks all \(3^8\) assignments in both models.

In a single-conflict instance, each vertex has a list and an edge forbids one pair of local values at its endpoints. A valid choice selects one value per vertex and avoids all forbidden pairs. We also allow the constraint between a pair of vertices to be absent. The defining case for the single-conflict chromatic number has all lists of the same size. Local permutations of the lists preserve the problem. Casselgren and Eriksson tabulate the complete graphs through five vertices, and state that they believe the single-conflict chromatic number is three for \(K_6,K_7,K_8\). Their separation-choosability results use a different hypothesis. [Dvořák et al.](https://doi.org/10.1002/jgt.22646) · [Casselgren–Eriksson, Section 3](https://arxiv.org/html/2509.13913v1#S3)

## Six lists

Call a tuple a lower bound on the list sizes if the vertices can be labelled with at least those sizes. A choice on a vertex *activates* a conflict when it equals that conflict's local value on that vertex. After the choice is fixed, each activated conflict removes its forbidden value at the remaining endpoint.

1. Three lists of size at least \((2,2,2)\) admit a choice. At the first vertex, two available values divide at most two conflicts, so one activates at most one. The remaining lists have sizes at least \((1,2)\), which suffices for one possible constraint. Three lists of size at least \((1,2,3)\) also admit a choice, by fixing the first value and using \((1,2)\) on the remaining pair.
2. Four lists of size at least \((1,3,3,3)\) admit a choice. Fix the first value, leaving at least \((2,2,2)\). Four lists of size at least \((2,2,2,3)\) also admit a choice. At a binary list, one value activates at most one of its three conflicts, leaving at least \((1,2,3)\) or \((2,2,2)\).
3. For five lists of size at least \((2,2,3,3,3)\), consider a first binary list. If a value activates at most one conflict, use it. The remaining lists have size at least \((1,3,3,3)\) or \((2,2,2,3)\). Otherwise its two values activate two conflicts each, because there are at most four other lists. Choose the value that leaves the other binary list untouched. The two activations shrink two ternary lists, leaving \((2,2,2,3)\).
4. For six lists of size at least \((2,3,3,3,3,3)\), choose a value in the first list that activates at most two of the five possible conflicts. The previous case applies.

The lower bound of three follows from an explicit two-colour obstruction on four vertices. For pairs \(01,02,03,12,13,23\), forbid \((0,0),(0,0),(1,0),(1,1),(0,1),(0,1)\), respectively. If vertex 0 uses 0 then 1 and 2 must both use 1. If vertex 0 uses 1, vertex 3 must use 1 and again 1 and 2 must both use 1. Either violates pair \(12\). The obstruction remains after including these four vertices in a larger complete graph.

## Seven lists and the two residual formulas

Suppose seven ternary lists admit no valid choice. Every value at every vertex must activate at least two conflicts. A value activating at most one would leave six lists of sizes at least \((2,3,3,3,3,3)\). Since each vertex has exactly six incident conflicts, each of its three values activates exactly two. Fix any value at any vertex and remove it. Exactly two other lists become binary. Each removed value originally occurred in two conflicts, one with the fixed vertex and one with another surviving vertex. The latter conflict disappears. In particular, at least one binary vertex has an absent constraint to some other surviving vertex.

Rename the two binary vertices 0 and 1 and the ternary vertices 2–5. The designated absent pair can be \((0,1)\) or \((0,2)\), up to these renamings. In each case an uncolourable residual assignment remains uncolourable when we add arbitrary conflicts to fill every other vacant pair.

For each filled pair \(ij\) and possible combination \((a,b)\), use a Boolean variable asserting that this combination is forbidden. Require exactly one such variable per filled pair. For every tuple of the six lists, a clause requires some forbidden pair to occur in that tuple. These clauses express uncolourability. Independently permute the labels at each filled neighbour of vertex 0 so that the forbidden value there is 0, and require these normalizations by unit clauses. There are 324 tuples. Both resulting CNFs are unsatisfiable.

| Absent pair | Variables | Clauses | LRAT actions accepted |
| --- | ---: | ---: | ---: |
| binary–binary | 102 | 690 | 37,563 |
| binary–ternary | 100 | 679 | 42,958 |

An exact control with every pair present and list sizes \((2,2,3,3,3,3)\) is uncolourable, as checked by the 324-tuple inventory. The absent pair is therefore necessary for the two residual statements as formulated.

## Eight lists

For a three-colour instance on eight vertices, the table records the forbidden pair for each ordered column \(j>i\), with the value at \(i\) written first. A Python pass checks all 6,561 choices against the JSON inventory. A standalone Lean enumeration checks the same complete-edge and uncolourability properties. The assignment disproves the \(K_8\) part of the expectation in Casselgren–Eriksson's Section 3.

| \(i\backslash j\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 00 | 00 | 10 | 00 | 20 | 10 | 10 |
| 1 | | 11 | 01 | 22 | 01 | 01 | 11 |
| 2 | | | 20 | 11 | 01 | 20 | 20 |
| 3 | | | | 10 | 02 | 22 | 12 |
| 4 | | | | | 01 | 01 | 11 |
| 5 | | | | | | 20 | 20 |
| 6 | | | | | | | 12 |

For the matching upper bound, start with four colours at every vertex and fix the choice at any vertex. Each of the seven remaining lists loses at most one colour. The seven-list result supplies a simultaneous choice, even though the residual lists may have different surviving colour names. [Witness inventory](k8/witness.json) · [Lean check](k8/K8Conflict.lean)

## Adaptable choosability

An adaptable list instance places a colour on each edge, and its forbidden pair occurs when both endpoints select that colour. This produces at most one forbidden pair per edge, so all the upper bounds proved above apply. The binary four-vertex obstruction works with ordered lists \((A,B),(A,C),(A,C),(B,A)\), and the eight-vertex obstruction works with the following ordered lists:

\[
ABC,\quad ADE,\quad ADB,\quad BAF,\quad ADE,\quad CAB,\quad BAF,\quad BDA.
\]

In both cases the local indices in each forbidden pair designate the same global colour at the two endpoints. Give the edge that colour. All lists have distinct entries, so each edge produces exactly the prescribed forbidden pair. The Lean eight-vertex certificate also checks this global interpretation. Since Casselgren–Eriksson's separation-choosability value for \(K_8\) is three, this gives a strict separation between separation and adaptable choosability on that graph. [Casselgren–Eriksson, Section 3](https://arxiv.org/html/2509.13913v1#S3)

## Replay and relation to Kochen–Specker

From this directory run `bash check.sh` with the repository's Lean 4.19 executable on `PATH`. The script reconstructs both CNFs, checks the stored compressed proofs with the existing Lean Std LRAT checker, and exhaustively replays the two explicit controls. It also replays the eight-vertex witness in Python. The checker is pinned to the earlier repository snapshot. The two input reductions and the meaning of each formula are the mathematical arguments above. The LRAT checker establishes unsatisfiability of the resulting clauses. The Mathlib-dependent eight-vertex verification is run separately from the repository root with `lake env lean research/single-conflict-complete-graphs/k8/K8Conflict.lean`.

In real three-dimensional Kochen–Specker systems, two disjoint complete orthogonal bases have at most one cross orthogonality. For cross edges sharing an endpoint, that endpoint would equal a ray of the other basis. For cross edges with distinct endpoints, the edges and two within-basis edges would form an impossible four-cycle. Thus seven disjoint complete bases have an independent transversal even at the level of this simpler constraint system. The ten pairwise-disjoint bases in the 30-covered-ray boundary give a ten-list instance with geometric restrictions on its conflicts. The eight-list obstruction itself requires a forbidden four-cycle on options \((0,0),(1,0),(3,1),(4,0)\), where the coordinates give vertex and local value.

# Lean 4 verification

English · [繁體中文](README.zh-TW.md)

This companion checks the solution correspondences, local-support argument and quantitative inequalities in the paper with Lean 4.19.0 and Mathlib v4.19.0. The scope table specifies what each theorem proves and which mathematical steps are given in the paper.

## Run the checks

Run the following commands from the Math repository root with `elan` available. The shared toolchain selects Lean 4.19.0, and the [root Lake manifest](../../../lake-manifest.json) pins the Mathlib commit and its dependencies.

```sh
lake exe cache get
lake build SudokuGirth
lake env lean research/sudoku-girth/formal/Audit.lean
lake env lean research/sudoku-girth/formal/FollowupsAudit.lean
```

On macOS versions where the native cache executable fails to launch, use the interpreter for the cache step after Lake has checked out the dependencies.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake build cache
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
```

The two audits report the dependencies of the named theorems. The Math workflow also checks all safe declarations in the Sudoku library and accepts only Lean's standard `propext`, `Quot.sound` and `Classical.choice`. The proofs use checked finite decisions and standard tactics.

## Theorem inventory

| Paper step | Lean theorem or definition | Scope |
| --- | --- | --- |
| OR and named reference solution | `or_gate`, `alternativeModelsEquiv` | Unique OR auxiliaries and an equivalence from the guarded instance's alternative solutions to the original models. |
| Clause and variable wiring | `clause_signature`, `hub_choices`, `VariableCycles.networkEquiv` | Two-copy network equivalence for any variable-cycle record. The record supplies a variable-preserving permutation with one orbit per variable and one representative per orbit. |
| Alternating paths and closed pins | `alternatingEquiv`, `odd_path_same_ends`, `previous_pin_valid`, `previous_pin_injective` | A unique assignment of path colors per starting color, equality of odd-path terminals, and valid predecessor pin indices. |
| Lengthening the free cycles | `Subdivision.free_subdivision_girth` | An explicit subdivision graph with one named segment per stretched edge. The unchanged old edges must form a matching and the named endpoints of each segment must be different. |
| Bipartite precoloring to Sudoku | `GraphFrame.nativeCompletionEquiv`, `GraphFrame.native_available_iff`, `box_column_blank_scope` | An equivalence from proper colorings of a framed graph to native Sudoku completions, exact correspondence of the raw clue-defined candidate sets, and equality of the participating box and column blank scopes. The frame supplies the fixed complement matchings' covering and injectivity properties. |
| Candidate support | `UnitNetwork.girth_candidate_support` | Extension of a prescribed candidate to any smaller finite collection of units, using the acyclicity of the selected intersection graph. Premises specify support per unit and at most one shared blank per distinct pair of scopes. |
| Two-candidate count | `occurrences_exactly_two`, `binary_count`, `binary_count_infeasible`, `branchEquiv` | Incidence counting, the two choices per component of the opposite-choice graph, and the partition into disjoint branch fibers. |
| Fixed-power lower bound and analytic upper bound | `subdivision_budget`, `branching_from_moore` | Exact natural-power inequalities for a polynomial subdivision length and the real inequality bounding the number of degree-three vertices from the even Moore inequality. |

The paper proves the assembly of the complete precolored reduction, the Hall factorization of its complement, the passage from explicit size to a runtime bound, and the final complexity classification using SAT and counting SAT. The Lean inventory isolates the checked lemmas used by that argument. In particular, the even Moore bound enters `branching_from_moore` as a stated inequality proved by Alon, Hoory and Linial. The separate Python verifiers provide executable checks against concrete constructed instances.

## Follow-up papers

`SudokuGirth.Followups` checks the tally of exact-one incidences, the bound of `12κ` long-constraint occurrences from the Sudoku counts, and the compatibility and color uniqueness at a matched pair of endpoints. The follow-up audit command above prints the axioms of these five declarations. The complete counting reductions, algebraic graph construction and runtime bounds are proved in the manuscripts. [Follow-up papers and reproduction guide](../research/followups.md)

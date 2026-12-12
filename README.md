# Math

English · [繁體中文](README.zh-TW.md) · [Zenodo DOI index](research/zenodo-dois.md) · [Manuscript workflow](AGENTS.md#起稿與早期核對)

[![Research checks](https://github.com/easyvibecoding/math/actions/workflows/research.yml/badge.svg)](https://github.com/easyvibecoding/math/actions/workflows/research.yml)

A workspace for ongoing mathematics research. Each topic has a directory with a README linking to manuscripts, proofs, experimental results, and reproduction commands.

## Research

[Multi-stage research integration](research/integration-workflow/README.md) · [Rank-four acceptance case](research/rank-four-segment-orders/integration/README.md)

[Low-load benchmark replay](research/benchmark-replay/README.md)

[Pi math prompting, retry, and tools study](research/pi-math-context/README.md)

[Research follow-ups B–F](research/six-track-followups-2026-12-03/README.md)

[December research extensions](research/value-ranked-extensions-2026-12-03/README.md)

| Topic | Results and verification |
|---|---|
| [When an input domain exposes a representation collision](research/representation-collisions/README.md) | A fixed ReLU encoder exposes a sharp collision threshold. Exact certificates distinguish the worst loss, population error and the limits of any readout. [Paper](research/representation-collisions/note.pdf) · [Lean](research/representation-collisions/RepresentationCollisions.lean) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854129) |
| [Finite interpolation by integer ReLU networks](research/four-problem-screening-2026-12-02/README.md) | A fixed integer first layer fits compatible finite rational tables through the second layer. The finite-data result bounds the scope of point-evaluation obstructions for the integer MAX problem. [Paper](research/four-problem-screening-2026-12-02/finite-interpolation.pdf) · [Lean](research/four-problem-screening-2026-12-02/AxisLinearPatches.lean) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854141) |
| [CG-Open15 and triangle-free geometric 3-configurations](research/cg-open15/README.md) | Faithful recognition for connected cubic bipartite graphs of girth at least eight is in RP. Realizable inputs have coordinates in a real field of degree at most two. [Main paper](research/cg-open15/cycle-flex.pdf) · [Complete-quadrilateral case](research/cg-open15/quadrilateral-ports.pdf) · [Lean and replays](research/cg-open15/README.md#replay) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854000) · [Quadrilateral DOI](https://doi.org/10.5281/zenodo.24854120) |
| [Eleven complete bases in real three-dimensional Kochen–Specker sets](research/ks-and-segment-continuation-2026-12-03/ks30/README.md) | A single proof covers all families of at most ten bases, including shared rays. It combines a Lean-verified greedy step with two exact spherical replays. [Revised paper](research/ks-and-segment-continuation-2026-12-03/ks30/eleven-bases.pdf) · [Zenodo v3](https://doi.org/10.5281/zenodo.24855313) |
| [Simultaneous Gaps in Separation, Adaptable and Single-Conflict Colouring](research/simultaneous-colouring-gaps/README.md) | Both successive gaps can exceed any fixed integer on the same connected graph. Lean checks Theorem 1. A written construction prescribes both differences exactly. [Paper](research/simultaneous-colouring-gaps/paper.pdf) · [Lean](research/simultaneous-colouring-gaps/GapTheorem.lean) |
| [An Edge-Critical Planar Separation of Adaptable and Single-Conflict Colouring](research/planar-conflict-gap/README.md) | A planar graph with 18 vertices and 38 edges has (3,3,4). Every edge deletion gives (3,3,3). Lean checks the intact graph. [Paper](research/planar-conflict-gap/paper.pdf) · [Lean](research/planar-conflict-gap/PlanarGap.lean) |
| [Sharp Thresholds for Separated Lists on Complete Bipartite Graphs with Four Left Vertices](research/separated-list-thresholds/README.md) | Sharp thresholds with variable list sizes and the two highest finite thresholds for arbitrary left size. Lean checks selected graph and arithmetic results. [Paper](research/separated-list-thresholds/paper.pdf) · [Lean](research/separated-list-thresholds/ListThresholds.lean) |
| [Row Covers and Adaptable Choosability of Complete Bipartite Graphs](research/bipartite-row-covers/README.md) | The adaptable threshold on K(q+1,n) is q^q − (q−1)^q. Lean checks the three-list transition at 19 on K(4,n). [Paper](research/bipartite-row-covers/paper.pdf) · [Lean](research/bipartite-row-covers/RowCovers.lean) |
| [An Unbounded Gap between Separation and Adaptable Choosability in Uniform Hypergraphs](research/uniform-hypergraph-gap/README.md) | Every fixed positive gap occurs at every sufficiently large separation number for each uniformity at least two. Lean checks the root and copy bounds. [Paper](research/uniform-hypergraph-gap/paper.pdf) · [Lean](research/uniform-hypergraph-gap/HyperGap.lean) |
| [The single-conflict chromatic number of K(4,n)](research/k4n-single-conflict/README.md) | Seventeen is the first right-side size that can defeat three colours. Lean checks the threshold for all n. [Paper](research/k4n-single-conflict/paper.pdf) · [Lean](research/k4n-single-conflict/K4nConflict.lean) · [Zenodo v1](https://doi.org/10.5281/zenodo.25116874) |
| [Single-conflict and adaptable colouring of complete graphs](research/single-conflict-complete-graphs/README.md) | Both invariants are 3, 3, and 4 on $K_6,K_7,K_8$. An explicit $K_8$ counterexample has two solver-independent Lean checks. [Paper](research/single-conflict-complete-graphs/paper.pdf) · [Zenodo v2](https://doi.org/10.5281/zenodo.24855396) |
| [Strict segment representability at degree eight](research/strict-segment-degree-eight/README.md) | A chain of auxiliary point pairs gives real-existential completeness for three-uniform hypergraphs of maximum degree eight. [Paper](research/strict-segment-degree-eight/paper.pdf) |
| [Line orders for rank-four segment representability](research/rank-four-segment-orders/README.md) | Exact non-strict recognition is in P for rank at most four and point degree at most two. [Final paper](research/rank-four-segment-orders/three-contact-cuts/pairing-caps/paper.pdf) · [Zenodo v2](https://doi.org/10.5281/zenodo.24961301) · [Line-order reduction](research/rank-four-segment-orders/paper.pdf) |
| [Planar obstructions to three-dimensional orthogonal realization](research/orthogonal-cycle-obstructions/README.md) | Degree-four graphs give arbitrarily large minimal obstructions over the reals and complexes. Deleting any inner-cycle edge admits a rational realization. [Paper](research/orthogonal-cycle-obstructions/paper.pdf) · [Lean 4](research/orthogonal-cycle-obstructions/OrthogonalCycleObstructions.lean) |
| [Quantitative stability of planar orthogonality obstructions](research/orthogonal-cycle-stability/README.md) | The least residual has cubic order at each even cycle length and linear order at each odd length. Lean checks the real cubic bounds with noise on all edges. [Paper](research/orthogonal-cycle-stability/paper.pdf) |
| [A replayable Tiny BERT margin certificate](research/tiny-bert-certificates/README.md) | Two fixed inputs to a trained classifier have rigorous local margins along one shared embedding direction. |
| [Verification and zero counting in narrow ReLU networks](research/narrow-relu-verification/README.md) | On the full interval, zero existence is in P at width two and NP-complete at width three. Counting isolated zeros at width three is #P-complete with four allowed coefficients. [Paper](research/narrow-relu-verification/paper.pdf) · [Zenodo v1](https://doi.org/10.5281/zenodo.25007525) |
| [Counting zeros at hidden width three](research/width-three-relu-counting/README.md) | A fixed four-coefficient alphabet suffices for parsimonious counting of isolated zeros on the whole real interval. [Paper](research/width-three-relu-counting/paper.pdf) |
| [Certified entrywise approximation for rank-two Gram completion](research/rank-two-gram-approximation/README.md) | Fixed-precision approximation is tractable at degree two and gap-hard at degree three. Series–parallel instances have exact lower and upper certificates. [Paper](research/rank-two-gram-approximation/paper.pdf) |
| [Thirteen rays requiring irrational coordinates](research/perles-orthogonality/README.md) | The minimum is exactly 13 for both edge-only and faithful realization by distinct rays. The bipartite minimum is 18. [Construction](research/perles-orthogonality/paper.pdf) · [Minimum proof](research/perles-orthogonality/minimum/paper.pdf) |
| [Twenty-five rays require eleven KS bases](research/real-ks-ten-bases/README.md) | Shared-first selection and a count of available basis pairs exclude the entire ten-basis branch. [Paper](research/real-ks-ten-bases/paper.pdf) |
| [Rational realization spaces for 2-degenerate graphs](research/planar-orthogonal-elimination/README.md) | The nonempty spaces are smooth and rational, with an RP recognition algorithm and an exact planar screen through order 14. [Paper](research/planar-orthogonal-elimination/paper.pdf) |
| [Basis-count bound for real three-dimensional Kochen–Specker sets](research/real-ks-basis-bound/README.md) | Every real KS set in three dimensions requires at least ten complete bases. A spherical selection argument gives an additional density condition at ten bases. [Paper](research/real-ks-basis-bound/paper.pdf) · [Lean 4](research/real-ks-basis-bound/BasisBound.lean) |
| [Degree four and real orthogonal realization spaces](research/degree-four-orthogonal-singularities/README.md) | Explicit rational nodes on 24 and 143 vertices. The pointed universality construction uses finite connected bipartite graphs of maximum degree four with no 4-cycle. The paper also proves a subcubic obstruction. [Paper](research/degree-four-orthogonal-singularities/paper.pdf) · [Lean 4](research/degree-four-orthogonal-singularities/prior-matroid/MatroidNode.lean) · [Zenodo v3](https://doi.org/10.5281/zenodo.24854215) |
| [Strong satisfiability for complex qutrit projections](research/qutrit-satisfiability/README.md) | In $\mathbb C^3$, strong projection satisfiability is $\exists\mathbb R$-complete. An explicit rank-one template and a Hermitian realness test give the reduction. [Paper](research/qutrit-satisfiability/paper.pdf) · [Lean 4](research/qutrit-satisfiability/QutritSatisfiability.lean) |
| [Zero-edge rank-three PSD completion at degree four](research/degree-four-psd/README.md) | At maximum degree three, only $K_4$ components obstruct completion. On connected 4-regular graphs with clique number three the problem is $\exists\mathbb R$-complete. [Paper](research/degree-four-psd/paper.pdf) · [Lean 4](research/degree-four-psd/DegreeFourPSD.lean) |
| [Width-two ReLU verification on intervals and digit domains](research/width-two-relu/README.md) | Exact verification is in P on rational polyhedral domains, and scalar zero existence is NP-complete on the finite radix-four digit domain. [Paper](research/width-two-relu/paper.pdf) · [Lean 4](research/width-two-relu/WidthTwoReLU.lean) |
| [When low-precision Tiny BERT representations collide](research/representation-quantization/README.md) | Fixed encoder and 908 test cases. The paper gives the exact increase in unavoidable empirical errors from merging codes. Lean checks the underlying collision floor and coarsening inequality. [Working note](research/representation-quantization/note.pdf) · [Proof-chain index](research/claim-index.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.24854231) |
| [Text classification stability checker](research/verification-representations/neural/sentiment-stability/README.md) | An interactive local Tiny BERT tool checks a user-specified set of review edits, reports minimum flips, and shows coverage when the search budget runs out. |
| [Verifiable coupled attention](research/verification-representations/neural/coupled-attention/README.md) | Edge-based attention thresholds have exact graph certificates. Shared Taylor bounds resolved 34 of 36 seeded QK queries within 31 box visits each. [Paper](research/verification-representations/neural/coupled-attention/paper.pdf) · [Lean 4](research/verification-representations/neural/coupled-attention/CoupledAttention.lean) · [Certified minimum](research/verification-representations/neural/coupled-attention/minimum/README.md) |
| [Geometric stability of weakly interacting Craig interpolations](research/verification-representations/dobrushin/geometry/README.md) | For a gauge-invariant quartic on admissible $SU(5)$ backgrounds, the Berry comparison current converges through repeated refinement at fixed weak coupling. [Paper](research/verification-representations/dobrushin/geometry/paper.pdf) · [Lean 4](research/verification-representations/dobrushin/geometry/CraigGeometry.lean) · [Free-gap certificate](research/verification-representations/craig/free_gap.md) |
| [Verifying through smaller representations](research/verification-representations/README.md) | Certifies a Craig free-gap interval, compares neural threshold certificates, and checks selected voltages after local changes to periodic circuits. [Research report](research/verification-representations/report.pdf) · [Dobrushin follow-up](research/verification-representations/dobrushin/README.md) · [Onsite quartic](research/verification-representations/dobrushin/onsite/README.md) · [Geometric stability](research/verification-representations/dobrushin/geometry/README.md) |
| [Incremental multi-keyword search from edit intervals](research/revision-search/README.md) | With edit records available, exact overlapping counts for 48 patterns on six SQLite and CPython files are 24.1–42.5× faster than the fastest full scan. [Paper](research/revision-search/paper.pdf) · [Lean 4 proof](research/revision-search/RevisionSearch.lean) |
| [Verifiable handoffs after an interruption](research/revision-search/verified-handoff-template/README.md) | Replays a Flask maintenance task and checks version-bound test receipts, stale PASS results, and historical operation receipts on a local mock receiver. |
| [Passing feature tests is not a preservation certificate](research/coding-agent-worktree-preservation/README.md) | An empirical pilot on uncommitted work, false greens and a snapshot-bound delivery gate. [Paper](research/coding-agent-worktree-preservation/paper.pdf) · [Offline replay](research/coding-agent-worktree-preservation/reproduction/README.md) |
| [Exact shortest paths under temporary road closures](research/road-routing/README.md) | Across three original road networks with 32 road changes per query, the method is 2.92–3.62× faster than bidirectional ALT using the same landmarks. [Paper](research/road-routing/paper.pdf) · [Lean 4 proof](research/road-routing/RoadRouting.lean) |
| [Faster SQL equijoin counts with shared cutoffs](research/window-joins/README.md) | On real Divvy records, shared-cutoff queries are 1.76–6.19× faster than the fastest native baseline, including index construction. DuckDB checks individual results. [Paper](research/window-joins/paper.pdf) · [Lean 4 proof](research/window-joins/WindowJoins.lean) |
| [Minimum spanning forests under repeated price changes](research/range-spanning-forest/README.md) | Weight bounds classify always-selected and never-selected edges. On three transportation networks with ±5% price changes, the method is 6.18–23.66× faster than the fastest tested baseline. [Paper](research/range-spanning-forest/paper.pdf) · [Lean 4](research/range-spanning-forest/RangeSpanningForest.lean) |
| [Repeated cycle checks on large dependency graphs](research/dependency-cycles/README.md) | The algorithm reports each optional edge on a cycle. Tests on two arXiv citation graphs show 35.9–86.3× speedups. [Paper](research/dependency-cycles/paper.pdf) · [Lean 4](research/dependency-cycles/OptionalCycles.lean) |
| [Certified cut points for exact edit distance across revisions](research/certified-edit-distance/README.md) | Known edit intervals provide provably safe cut points. All 221 CPython and SQLite revision pairs agree with the full calculation. Batches across six files are 1.66–4.37× faster. [Paper](research/certified-edit-distance/paper.pdf) · [Lean 4](research/certified-edit-distance/CertifiedEditDistance.lean) |
| [Orthogonal embeddability in three dimensions](research/orthogonal-embeddability/README.md) | The projective convention cited by CG-Open16 is $\exists\mathbb R$-complete on connected bipartite graphs without four-cycles. The paper gives the same restriction for faithful variants and establishes weak and unrestricted-length coordinate hardness by guarded real arithmetic. [Paper](research/orthogonal-embeddability/paper.pdf) · [Lean 4](research/orthogonal-embeddability/OrthogonalConventions.lean) · [Dawar–Shah Lean 4](research/orthogonal-embeddability/DawarShahCounterexamples.lean) |
| [Smoothness and stresses of finite orthogonality graphs](research/six-track-screening-2026-12-03/orthogonal-degree/README.md) | Smoothness in the 2-degenerate case and an exact faithful Pappus stress witness. Jacobian row-corank is not a singularity-universality claim. [PDF](research/six-track-screening-2026-12-03/orthogonal-degree/note.pdf) · [Lean 4](research/six-track-screening-2026-12-03/orthogonal-degree/StressPropagation.lean) |
| [Orthogonal realization spaces](research/orthogonal-realization-spaces/README.md) | Any finite-type algebraic singularity occurs up to smooth equivalence on a connected bipartite graph without four-cycles. A 21-vertex graph forces a square root of 2 and refutes the cubic grid conjecture. [Paper](research/orthogonal-realization-spaces/paper.pdf) · [Lean 4](research/orthogonal-realization-spaces/OrthogonalRealizationSpaces.lean) |
| [Countable orthogonal realizability](research/countable-orthogonality/) | Every finite induced subgraph can fit in three dimensions while the whole graph cannot. On computable graphs, realizability by distinct directions is $\Sigma^1_1$-complete under this finite promise. [Paper](research/countable-orthogonality/paper.pdf) · [Lean 4](research/countable-orthogonality/CountableOrthogonality.lean) |
| [A degree-five orthogonal compactness counterexample](research/locally-finite-orthogonality/) | One fixed block repeated along a ray gives an infinite graph with maximum degree five. Every finite piece has a faithful rational realization, while the whole graph has no real placement by distinct directions. [Paper](research/locally-finite-orthogonality/paper.pdf) · [Lean 4](research/locally-finite-orthogonality/OrthogonalChain.lean) |
| [The compactness threshold for countable orthogonal graphs](research/bounded-degree-orthogonality/) | Four is the smallest maximum degree for failure of compactness and analytic completeness. Hardness already holds under faithful rational realizability of every finite induced subgraph. [Paper](research/bounded-degree-orthogonality/paper.pdf) · [Lean 4](research/bounded-degree-orthogonality/BoundedArithmetic.lean) |
| [Sharing nonincidence guards](research/orthogonal-incidence-compilation/) | Compiles exact point–line incidences into orthogonality graphs. A minimum vertex cover shares auxiliary points and lines, and forgetting the added coordinates gives a smooth surjection. [Paper](research/orthogonal-incidence-compilation/paper.pdf) · [Lean 4](research/orthogonal-incidence-compilation/IncidenceCompilation.lean) |
| [Gluing fixed orthogonal realizations](research/orthogonal-gluing/) | Two shared nonorthogonal rays give parity constraints. Two orthogonal rays give NP-complete isometric assembly even for fixed eight-vertex tree pieces whose union is a tree. [Paper](research/orthogonal-gluing/paper.pdf) · [Lean 4](research/orthogonal-gluing/OrthogonalGluing.lean) |
| [Canonicity of square-free graphs](research/square-free-canonicity/) | Resolves the two 2011 graph canonicity conjectures of Arends, Ouaknine, and Wampler. Checking the greatest column-wise adjacency word is coNP-complete even on connected bipartite graphs with faithful 3D integer coordinates supplied. [Paper](research/square-free-canonicity/paper.pdf) · [Lean 4](research/square-free-canonicity/SquareFreeCanonicity.lean) · [Zenodo v2](https://doi.org/10.5281/zenodo.24808657) |
| [Hermitian orthogonality and qutrit measurements](research/hermitian-orthogonality/README.md) | Complex Hermitian ray embeddability is $\exists\mathbb C$-complete on connected bipartite graphs without four-cycles. Exact certificates give a coordinate bound of five and a 36-basis optimum in a fixed measurement menu. A promised Fano chain has a quadratic quantum query separation. [Paper](research/hermitian-orthogonality/paper.pdf) · [Lean 4](research/hermitian-orthogonality/HermitianOrthogonality.lean) |
| [Exact affine realizations under sparse interventions](research/path-solve/exact-sparse-interventions.pdf) | Hidden edits obey projection constraints. Grounded stars separate symmetric and nonsymmetric state dimensions by an unbounded ratio. [Lean 4](research/path-solve/SchlafliGap.lean) |
| [Optimal approximate realizations under sparse edits](research/path-solve/approximate-sparse-edits.pdf) | A deterministic calibrated model uses 257 states for 4,096 branches and guarantees at most 4.26% voltage error on every pair. [Lean 4](research/path-solve/ApproximateSparseEdits.lean) · [IBM results](research/path-solve/sparse-sketch-ibm.json) |
| [Complexity of minimum-dimensional sparse realizations](research/path-solve/sparse-realization-complexity.pdf) | Orders one and two are polynomial-time decidable. Order three is NP-complete with an all-visible center pin. Rational rank-two PSD completion has a polynomial certificate. [Lean 4](research/path-solve/SparseRealizationComplexity.lean) |
| [Rank-two PSD completion over rational data](research/rank-two-psd-completion/README.md) | An NP certificate for real rank-two completions and NP-completeness even on one cycle. It also gives NP-completeness of exact zero testing for the Laurent–Mascarin–Telen cycle polynomial. [Paper](research/rank-two-psd-completion/paper.pdf) · [Lean 4](research/rank-two-psd-completion/RankTwoPSDCompletion.lean) |
| [Arithmetic parameters for rank-two Gram cycles](research/six-track-screening-2026-12-03/gram-arithmetic/README.md) | Exact completion on one cycle in the specified Gaussian-prime catalog. The distinct-type FPT bound assumes a supplied or polynomial-time constructible catalog. [PDF](research/six-track-screening-2026-12-03/gram-arithmetic/note.pdf) · [Lean 4](research/six-track-screening-2026-12-03/gram-arithmetic/ArithmeticBalance.lean) |
| [Exact counting on high-girth planar graphs](research/graph-counting/README.md) | One query still suffices when the planar bipartite query graph must stay connected after deleting any one vertex. A compact variant preserves a linear bound on $N/g$. [Biconnected reduction](research/graph-counting/biconnected-counting.pdf) · [Earlier follow-up](research/graph-counting/one-query.pdf) |
| [Selected-output Laplacian solves on long paths](research/path-solve/README.md) | Branching patches can be solved exactly with a fixed exterior network. On IBM PG2 with 768 edge changes per scenario, patch refactorization is 6.07× faster than CHOLMOD updates on the same condensed patch. A graph theorem also determines the generic minimum dimension of the response space. Hybrid routing on the generated PG2 mix is 1.82–1.85× faster than the best nominal-reference strategy. The affine-order formula for independent edits specializes earlier results. A shared scale on 512 conductances and four overrides is 2.93–2.99× faster than the fastest of eight selected-output baselines on PG2. [Shared-scale study and AMPS](research/path-solve/shared-scale-patches.pdf) · [Hybrid routing](research/path-solve/hybrid-patches.pdf) · [Native decision timings](research/path-solve/fast-decisions.json) · [Branching patches](research/path-solve/branching-patches.pdf) · [Earlier follow-up](research/path-solve/corridor-scenarios.pdf) On a grounded star with $m$ branches, the minimum affine order jumps from one for singleton queries to $m$ for all pairs. [Sparse-edit paper, revision 3](research/path-solve/sparse-edits.pdf) · [Lean 4 reduction from bounded real arithmetic](research/path-solve/SparseEditHardness.lean) |
| [Joint edits in feedforward circuits](research/neural-circuits/README.md) | Visible independent edits admit exact pairwise recovery, and anchored shared edits admit optimal fourth-order recovery. Held-out tests cover two released Transformers. With silent independent edits, binary queries can require exponentially many measurements. Graded queries achieve quadratic acquisition at the sharp support cap. [Original paper](research/neural-circuits/paper.pdf) · [Shared-weight study](research/neural-circuits/shared-edits.pdf) · [Silent-edit recovery](research/neural-circuits/silent-queries.pdf) |
| [Sudoku candidate counts, girth, and second solutions](research/sudoku-girth/README.md) | [Girth and second solutions](research/sudoku-girth/paper/sudoku-girth.pdf) · [Candidate compression and #SAT](research/sudoku-girth/paper/candidate-excess.pdf) · [Sharp girth bounds and global support](research/sudoku-girth/paper/sharp-girth.pdf). See the [Lean 4 proofs](research/sudoku-girth/formal/README.md) and [reproduction guide](research/sudoku-girth/research/followups.md). |

The high-girth counting and selective-solve studies both start from unbranched paths. The counting construction lengthens edges to control girth. The solver compresses paths and then recovers the requested entries.

To continue a study, start with its README and reproduction commands. [Research workflow](AGENTS.md)

## Verification and builds

Earlier manuscripts credit **Chia Chuan Hsu (許嘉銓) and GPT-6.2 Sol**. New manuscripts list their human authors and describe model contributions in an AI use disclosure. The three Sudoku papers and their original commit history are in `research/sudoku-girth`. GitHub Actions builds the Lean libraries, audits theorem dependencies, reruns native, Sudoku, and selected-voltage checks, and rebuilds and uploads the manuscripts as PDFs.

## Reproduce the project

The same checks run on Ubuntu 24.04 and macOS. Windows users can run the Ubuntu steps inside WSL 2.

### Ubuntu 24.04

Install the compiler, Python, TeX, and the Traditional Chinese font.

```sh
sudo apt-get update
sudo apt-get install -y --no-install-recommends \
  build-essential ca-certificates curl git python3 python3-venv \
  unzip xz-utils texlive-xetex texlive-pictures texlive-fonts-recommended fonts-noto-cjk
```

### Windows with WSL 2

From an administrator PowerShell, install Ubuntu 24.04. After installation, check that it runs as WSL version 2. Open Ubuntu, clone the repository inside its Linux home directory, and follow the Ubuntu steps. [Install WSL](https://learn.microsoft.com/en-us/windows/wsl/install) · [WSL file locations](https://learn.microsoft.com/en-us/windows/wsl/filesystems)

```powershell
wsl --install -d Ubuntu-24.04
wsl --list --verbose
```

### macOS

Use the Xcode Command Line Tools for the C++20 compiler. If needed, install them with `xcode-select --install`. With Homebrew, install Python, XeLaTeX, and the same font used by Ubuntu.

```sh
brew install python@3.12
brew install --cask mactex-no-gui font-noto-serif-cjk-tc
export PATH="/Library/TeX/texbin:$PATH"
```

### Verify and build

Install Elan and make `lake` available in your shell. The repository's `lean-toolchain` selects the Lean version. From the repository root, run the following to build and audit the Lean proofs, run the native and Sudoku verifiers, and write the manuscript PDFs to the output directory. [Lean installation](https://lean-lang.org/install/manual/)

```sh
paper_output="$(mktemp -d)"
bash scripts/reproduce.sh "$paper_output"
```

For the full experiments, create a Python 3.12 environment from the repository root and activate it before entering a topic directory.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
```

The topic READMEs give dataset downloads and experiment commands. The [Laplacian setup](research/path-solve/README.md) also builds the CHOLMOD, MUMPS, and NetworKit bridges. Published timings record the hardware used for those runs.

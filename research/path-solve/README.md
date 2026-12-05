# Faster repeated sparse linear solves with graph reduction

English · [繁體中文](README.zh-TW.md)

Picture a grounded circuit with 100 adjustable branches meeting at one node. Inject current and read voltage at that node. A single affine model needs **1 internal variable** to answer every one-branch edit. If it must also answer every two-branch edit, the minimum jumps to **100**.

[Paper (PDF)](sparse-edits.pdf) · [Lean 4 reduction](SparseEditHardness.lean) · [Solver benchmarks](#faster-repeated-solves-on-large-networks)

## Three studies on sparse conductance edits

| Paper | Main result | Artifacts |
| --- | --- | --- |
| A. Exact Affine Realizations under Sparse Interventions | Projection energies characterize hidden edits. On stars with $27^n$ branches, symmetric models require at least $9^n+1$ states and regular nonsymmetric pencils use at most $7^n+1$. | [PDF](exact-sparse-interventions.pdf) · [TeX](exact-sparse-interventions.tex) · [Hidden edits in Lean](HiddenPairRealizations.lean) · [Order separation in Lean](SchlafliGap.lean) |
| B. Optimal Approximate Realizations under Sparse Edits | In calibrated two-edit star models, the optimal order is determined by a spherical-code problem. A deterministic model uses 257 states for 4,096 branches with a $2/47$ relative voltage error guarantee. A randomized construction applies to general collocated multiport systems. | [PDF](approximate-sparse-edits.pdf) · [TeX](approximate-sparse-edits.tex) · [Lean](ApproximateSparseEdits.lean) · [IBM results](sparse-sketch-ibm.json) |
| C. Complexity of Minimum-Dimensional Sparse Realizations | Orders one and two are polynomial-time decidable. Order three is NP-complete with an all-visible center pin. Rational rank-two PSD completion has a polynomial-time sign verifier. Every fixed order from four on is $\exists\mathbb R$-complete. | [PDF](sparse-realization-complexity.pdf) · [TeX](sparse-realization-complexity.tex) · [Lean](SparseRealizationComplexity.lean) · [Certificate verifier](rational_planar_gram.py) |

In A, Lean checks the mixed response, the two-eigenvalue split from the norm identity, the rank-one obstruction, the bilateral construction and the tensor separation with symmetric lower bound $9^n+1$. The full projection and minrank characterizations are manuscript proofs. In B, Lean checks the calibrated response, its sharp error window and the kernel intersection bound. The sketch probability and finite-field construction are manuscript proofs. In C, Lean checks the determinant cancellation, the scalar Gram conditions, center pinning, the doubled network's odd mode and phase isolation by orthogonal characters. The complexity arguments and the sign certificate proof are in the paper. [Exact rational validation](sparse-extensions-verification.json)

Run from the repository root in the Python and Lean environments.

```sh
lake build HiddenPairRealizations SchlafliGap ApproximateSparseEdits SparseRealizationComplexity
lake env lean -DwarningAsError=true research/ProofAudit.lean
python -B research/path-solve/verify_sparse_extensions.py | diff -u research/path-solve/sparse-extensions-verification.json -
```

The numerical study uses positive resistor records from IBM PG1 and PG2 with a ground shunt on every node. It samples 256 queries per graph and edit budget and reports both voltage and decrement error. The order-129 sketch reached up to 3.14% voltage error and 42.12% decrement error. [Dataset](https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpgbench.html) · [Raw results](sparse-sketch-ibm.json)

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B research/path-solve/benchmark_sparse_sketch.py /path/to/ibmpg1.spice.bz2 /path/to/ibmpg2.spice.bz2
```

## Exact realization with one or two edits per query

Suppose only certain pairs of branches can change together. Each permitted pair fixes an inner product between its edit directions. When each edit is visible on its own, the smallest symmetric model that injects and reads at the same port has exactly the minimum rank of a positive semidefinite completion of this partial Gram matrix. Deciding whether four states suffice is $\exists\mathbb R$-complete even on a grounded star with an editable center shunt. On the opening example with $m$ branches, allowing every pair forces order $m$ even among nonsymmetric affine models. [Manuscript](sparse-edits.tex) · [Prior low-rank completion work](https://arxiv.org/abs/1203.6602) · [Prior paired-load measurements](https://arxiv.org/html/2403.08074#S3.SS1)

The baseline Gram graph connects edits whose directions have a nonzero inner product. With up to $k$ nonnegative conductance edits, the exact voltage corrections span the edit directions strictly fewer than $k$ steps from an input-sensitive edit in this graph. A scalar output can first change at budget $1+\operatorname{dist}(R,Q)$, where $R$ and $Q$ are the edits seen directly by the input and output. Both results hold with a fixed positive magnitude per edit. [Budget proofs](SparseEdits.lean)

Revision 2 incorporates an independent proof and literature review by GPT-6.2 Astra. The paper documents a counterexample to the cross-product argument used as the original hardness citation and proves three-dimensional orthogonality hardness directly from bounded real arithmetic with nested Clifton graphs. The cited literature covers both low-rank Gram completion and recovery of pair couplings. We found no matching statement of the exact prescribed-pair minimum-order theorem in the checked sources. [Bounded real arithmetic](https://arxiv.org/pdf/1704.06969#page=11) · [Nested Clifton graphs](https://doi.org/10.22331/q-2020-08-14-308)

The integrated CG-Open16 paper includes the bounded-arithmetic graph proof. It also gives a matroid reduction for distinct projective directions and covers the coordinate conventions, including distinct unit vectors and arbitrary lengths. [Orthogonal embeddability](../orthogonal-embeddability/README.md)

Lean 4 verifies the complete reduction from bounded real arithmetic to the four-state star decision. It checks the recursive Clifton graphs, the arithmetic constraints, both directions of the reduction, and the linear bounds on the compiled vertex and pair lists. The hardness reduction also works when every branch has positive unit conductance at the reference. For a rational grounded network with a positive definite reference and individually visible edits, it also proves the equivalence with quadratic feasibility. The external hardness theorem for ETR-INV and the bit-operation analysis are cited in the manuscript. The exact rational checker reproduces 192 budget spans, 84 downward-closed families, and 28 detection thresholds. [Hardness proof](SparseEditHardness.lean) · [Positive branch conductances](PositiveStar.lean) · [Rational reference matrices](PhysicalAffine.lean) · [Rational checks](sparse-edits-verification.json)

Run these checks from the repository root using the project's Lean and Python environments. [Environment setup](../../README.md#verify-and-build)

```sh
lake build SparseEditHardness PositiveStar
python -B research/path-solve/verify_sparse_edits.py \
  | diff -u research/path-solve/sparse-edits-verification.json -
```

## Faster repeated solves on large networks

Consider a fixed road or circuit network. Each query changes the inputs at a few vertices and reads the solutions at a few vertices. This solver replaces each long, unbranched path with an equivalent edge, solves the reduced graph, and recovers the requested values along the paths. It solves the same system of equations.

## Reproduction setup

Activate the Python 3.12 benchmark environment from the [project instructions](../../README.md). Run the commands below from this directory. Use one numerical thread for the comparisons.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 OMP_DYNAMIC=FALSE VECLIB_MAXIMUM_THREADS=1
```

The native comparisons use conda-forge packages. Install [Miniforge](https://github.com/conda-forge/miniforge) for Mamba, or set `MAMBA=micromamba` to use [Micromamba](https://mamba.readthedocs.io/en/stable/installation/micromamba-installation.html) on your PATH. Run the following in the same shell as the experiments.

```sh
native_build="$(mktemp -d)"
native_prefix="$native_build/suitesparse"
"${MAMBA:-mamba}" create -y -p "$native_prefix" --override-channels -c conda-forge \
  'libcholmod=5.3.1' 'mumps-seq=5.8.2' 'libblas=*=*openblas'
scenario_library="$(bash build-native.sh scenario "$native_prefix" "$native_build")"
review_library="$(bash build-native.sh review "$native_prefix" "$native_build")"
```

The build script uses `CC` and `CXX` when set. An existing CHOLMOD 5.3.1 prefix is sufficient for the `scenario` target. The small Python verifiers run before or after building the native libraries.

## Follow-up study on simultaneous resistance changes

When a corridor has no interior injection or observation points, all resistance changes along it combine into a two-terminal $2\times2$ update. A query that uses the interior adds back only the positions it needs. The prototype uses a tree to recompute affected sections of long corridors, scans short, dense sections directly, and supports setting conductance to zero. [Follow-up paper](corridor-scenarios.pdf) · [XeLaTeX source](corridor-scenarios.tex) · [Solver](corridor_scenarios.py)

On the positive-resistance subgraph of IBM PG1, with 256 resistance changes per query, the default method took a median of about 29.8 µs. Rescanning the short corridors on the same backbone took about 29.2 µs, CHOLMOD with a precomputed factorization and a multiple-rank update took about 305 µs, and the cached edge-by-edge Woodbury method took about 1,395 µs. A separate control used a 100,000-vertex corridor. With 512 edge changes per query, the default method was 5.45× faster than scanning each interval on the same backbone and 1.44× faster than skipping unchanged sections one at a time. On the original Belgium road network with 1,441,295 vertices, the median for 512 edge changes was about 46.2 µs. The experiments use a linear model with positive grounding and synthetic changes and currents. [Main experiment JSON](scenario-results.json) · [Repeat and million-vertex experiment](scenario-repeat.json) · [Original IBM data](https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpgbench.html)

The verifier solves the full equations in rational arithmetic for 96 small-graph scenarios. A weakly grounded example also distinguishes an open circuit from a tiny nonzero conductance exactly, even though the additive update rounds to $-1$ in binary64 for both. Lean 4 proves that a corridor of any length reduces to its endpoint energy and that the update rank is bounded by the number of affected endpoints. The PDF proves how the reductions fit together across the network and establishes the running-time bound. [Numerical verification](corridor-verification.json) · [Verifier](verify_corridor_scenarios.py) · [Lean source](CorridorMerge.lean)

These commands run the small-graph verifier, the three corridor methods, and the manuscript build.

```sh
python -B verify_corridor_scenarios.py
python -B benchmark_scenarios.py --control 100000 --trials 48 --seed 28123
xelatex -halt-on-error corridor-scenarios.tex
xelatex -halt-on-error corridor-scenarios.tex
```

For the full run, use the CHOLMOD bridge built above. The adjacent `road-routing/prepare.py` script converts the downloaded road networks to binary edge lists with their original topology.

```sh
scenario_data="$(mktemp -d)"
curl -fL https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpg/ibmpg1.spice.bz2 -o "$scenario_data/ibmpg1.spice.bz2"
curl -fL https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpg/ibmpg2.spice.bz2 -o "$scenario_data/ibmpg2.spice.bz2"
curl -fL https://nrvis.com/download/data/misc/luxembourg_osm.zip -o "$scenario_data/luxembourg_osm.zip"
curl -fL https://nrvis.com/download/data/misc/belgium_osm.zip -o "$scenario_data/belgium_osm.zip"
python ../road-routing/prepare.py "$scenario_data" "$scenario_data" --datasets luxembourg_osm belgium_osm
python -B benchmark_scenarios.py --cholmod-library "$scenario_library" \
  --trials 48 --seed 28123 --full-checks 2 --control 100000 \
  --ibm "$scenario_data/ibmpg1.spice.bz2" "$scenario_data/ibmpg2.spice.bz2" \
  --roads "$scenario_data/luxembourg_osm.bin"
python -B benchmark_scenarios.py --cholmod-library "$scenario_library" \
  --cholmod-backbone --native-reference --trials 24 --seed 28147 --full-checks 1 --control 100000 \
  --ibm "$scenario_data/ibmpg1.spice.bz2" "$scenario_data/ibmpg2.spice.bz2" \
  --roads "$scenario_data/belgium_osm.bin"
```

Run `lake build CorridorMerge` from the math repository root to check the Lean proof.

## Simultaneous edits in a branching patch

Fix the network outside a patch and eliminate it once. Subsequent queries can exactly recompute the response to any batch of registered resistance changes inside the patch, including open circuits, with injection and observation points inside the patch. In IBM PG2 the test patch had 480 interior vertices, 437 of degree at least three. With 768 changes per query, the median was 165.7 µs. CHOLMOD's multiple-rank updates on the same patch took 1,005.4 µs. CHOLMOD's updates were faster for single changes. The paper also compares full refactorization on the 1,441,295-vertex Belgium road network. [Paper PDF](branching-patches.pdf) · [Source](branching-patches.tex) · [Main experiment](patch-results.json) · [Second seed](patch-repeat.json)

The theorem identifies the smallest response space shared by the entire family of scenarios. At generic positive conductances, its dimension equals the size of a largest edge set that forms a forest in both contracted graphs. It can be computed by graphic matroid intersection. A common forest certifies the lower bound, and an edge partition certifies the upper bound. Lean 4 checks equivalence under exterior elimination, the fixed-space decomposition, the rank identity for positive definite scenarios, and the non-cancellation condition for coefficients on distinct monomials. [Solver](patch_scenarios.py) · [Graph certificate implementation](intervention_rank.py) · [Verification](patch-verification.json) · [Lean source](PatchRank.lean)

Reuse the data from the previous section, including the Belgium road network, and the same CHOLMOD bridge.

```sh
python -B verify_intervention_rank.py
python -B benchmark_patches.py --library "$scenario_library" --trials 24 --seed 84213 \
  --ibm "$scenario_data/ibmpg2.spice.bz2" \
  --roads "$scenario_data/luxembourg_osm.bin" "$scenario_data/belgium_osm.bin"
python -B benchmark_patches.py --library "$scenario_library" --trials 12 --seed 84241 \
  --ibm "$scenario_data/ibmpg2.spice.bz2" --roads "$scenario_data/belgium_osm.bin"
```

Run `lake build PatchRank` from the math repository root to check the Lean proofs.

## Follow-up study on hybrid patch solves

Route small changes to native sparse updates and use patch refactorization for larger changes. Two extra factors represent reusable editing families. The floor uses the lowest declared conductance of each edge and permits positive-only updates within its family. The modal reference uses the most frequent declared weight per edge. The router skips references whose precomputed mismatch count is too large for the current request. [Paper (PDF)](hybrid-patches.pdf) · [Source](hybrid-patches.tex) · [Solver](hybrid_patches.py) · [Lean 4](PatchReferences.lean)

Across two seeds on IBM PG2, the mixed trace averaged 79.9–86.7 µs per request with the hybrid and 147.5–157.3 µs with nominal routing, a 1.82–1.85× speedup. On Belgium the speedup was 1.71–1.73×. PG1 improved 1.11–1.12× against its fastest tested nominal-reference method. On PG2, the measured extra setup took roughly 373–401 requests to amortize against the best fixed method, or 84–91 requests when nominal calibration was already available. The PG2 P95 was 167.8–181.2 µs with the hybrid and 167.9–174.1 µs with nominal routing. The timing includes reference selection and uses generated edits and currents on original topologies. [Main timing](hybrid-results.json) · [Second seed](hybrid-repeat.json)

The floor bounds the represented update's relative energy error and minimizes the support of every nonnegative update among coordinatewise lower references. In a two-vertex check, a unit reference rounds both a closure and a conductance of $2^{-56}$ to the same delta. The floor route recovers voltages of 1 and $8/9$. The verifier also checks 128 patch requests against rational full-system solves. A threshold-only experiment screened 35–38 of 144 PG2 requests per seed at the median calibrated limit. Including the original array-based screen raised mean decision time by 2.5–3.1 µs on that trace. [Numeric verification](hybrid-verification.json) · [Screening results](hybrid-screening.json)

Reuse the Ubuntu/macOS environment, the CHOLMOD bridge, and the IBM and Belgium files prepared above. The numerical verifier and a 24-request PG2 smoke run also passed on Ubuntu 24.04. Run the commands from this directory and the Lean build from the repository root.

```sh
python -B verify_hybrid_patches.py --library "$scenario_library"
for seed in 94127 94211; do
  python -B benchmark_hybrid_patches.py --library "$scenario_library" --seed "$seed" \
    --ibm "$scenario_data/ibmpg1.spice.bz2" "$scenario_data/ibmpg2.spice.bz2" \
    --roads "$scenario_data/belgium_osm.bin" > "$native_build/hybrid-$seed.json"
  python -B screen_hybrid_patches.py --library "$scenario_library" --seed "$seed" \
    --ibm "$scenario_data/ibmpg2.spice.bz2" > "$native_build/screen-$seed.json"
done
python -B render_hybrid_report.py | diff -u hybrid-report.tex -
```

Run `lake build PatchReferences` to check the floor, routing, and voltage bounds.

### Native reference selection and screening

The native router adjusts mismatch and eligibility counts using the request's written edges. It also uses one pass over the sparse current list for voltage screening. Rebuild the scenario library with `build-native.sh` to enable packed routing. The two PG2 repeats gave matching route, delta and screening decisions. Mean reference selection went from 8.1–8.2 to 5.0 µs and screening from 12.2–12.5 to 5.9 µs. Solving every request with packed routing averaged 80.7–83.7 µs. Adding the native screen brought that mean to 72.8–75.4 µs, and the P95 moved from 172.0–172.7 µs to 177.6–178.9 µs. [Decision timing and checks](fast-decisions.json)

Use `--compare-native` with the screening command above to reproduce the comparison.

## Exact conductance sweeps and AMPS

[Paper (PDF)](shared-scale-patches.pdf) · [Lean 4](PatchTemplates.lean) · [Solver](template_patches.py) · [AMPS variants](amps_baselines.py) · [Timing run 1](amps-run-117031.json) · [Timing run 2](amps-run-117089.json) · [Rational checks](template-verification.json)

Even a single voltage observation can require an affine solver of the full edit rank. The manuscript specializes earlier results to independently adjustable conductances. Each component of the baseline Green matrix on edits contributes its edit rank when it couples to both inputs and outputs. A bordered determinant shows that the corresponding denominator survives cancellation by Al Ahmadieh's irreducibility criterion. The same lower bound follows from the Corfmat–Morse structural-controllability test via Proposition 3 of Liu and Morse. [Al Ahmadieh](https://arxiv.org/pdf/2309.00806#page=11) · [Corfmat and Morse](https://doi.org/10.1109/TAC.1976.1101135) · [Liu and Morse](https://arxiv.org/pdf/1707.08243#page=7)

The manuscript also gives finite shortest-path voltage witnesses. Lean 4 checks the path certificates, the inactive-component rule, the affine determinant degree bound, and exact reconstruction of the shared-scale solver. The remaining denominator and minimum-order arguments appear in the manuscript.

For a sweep with one multiplier on 512 edges, diagonalize the condensed patch once and solve only on the individual overrides per query. On the IBM PG2 resistor topology, the median is 7.04–7.47× faster with no overrides and 2.93–2.99× faster with four against the fastest of eight baselines. All AMPS variants use partial triangular columns or a prepared Green cache and return the same selected voltages. At 64 overrides, refactorization wins. On PG1 it wins from four overrides, and independent edits favor conventional baselines on both topologies. The edits and currents are generated.

From this directory, use the scenario library and IBM netlists prepared above.

```sh
python -B verify_template_patches.py --library "$scenario_library"
for seed in 117031 117089; do
  python -B benchmark_amps.py --seed "$seed" --library "$scenario_library" \
    --ibm "$scenario_data/ibmpg1.spice.bz2" "$scenario_data/ibmpg2.spice.bz2" \
    > "$native_build/amps-$seed.json"
done
python -B render_amps_report.py | diff -u shared-scale-results.tex -
```

## Original road networks and selected CHOLMOD solves

Each query specifies 32 inputs and reads 64 vertices. Belgium, the Netherlands, and Luxembourg use their original topology and the same ground conductance at every vertex. CHOLMOD runs triangular solves with a sparse right-hand side and specified output vertices. MUMPS was tested separately for sparse right-hand sides and selected inverse entries. The table shows first-run median query times in milliseconds on a single Apple M2 thread.

| Original road network | Vertices | Selected CHOLMOD | Kron with full recovery | Kron with pairwise recovery | Kron with two sweeps |
|---|---:|---:|---:|---:|---:|
| Luxembourg | 114,599 | 0.103 | 0.471 | 0.086 | 0.089 |
| Belgium | 1,441,295 | 0.660 | 5.137 | 0.595 | 0.590 |
| Netherlands | 2,216,688 | 0.613 | 8.660 | 0.529 | 0.524 |
| Germany | 11,548,845 | 2.174 | 42.518 | 2.202 | 2.166 |

Across two runs, the two-sweep method was 1.08–1.12× faster than selected CHOLMOD on Belgium and 1.05–1.17× faster on the Netherlands. Including the initial compilation cost of the three recovery variants, the estimated break-even point for these two million-vertex networks is about 23,000–74,000 queries.

On Germany, two runs compared selected CHOLMOD with all three Kron variants. Full recovery took about 42 ms per query. Two sweeps took 2.153–2.166 ms, and selected CHOLMOD took 2.174–2.223 ms.

NetworKit LAMG took 10.8, 277.8, and 512.0 ms on Luxembourg, Belgium, and the Netherlands, respectively, reaching the specified relative residual threshold of $10^{-10}$. The largest absolute difference from selected CHOLMOD on the same queries was about $6.9\times10^{-11}$.

The three Kron variants share the core matrix, its factorization, and boundary recovery. With uniformly sampled query vertices, inputs and outputs shared a path in only 0–4 of 100 queries per run on Belgium and the Netherlands, and the two-sweep and pairwise methods had similar overall times. When inputs and outputs were concentrated on one long path in an original road network, the two sweeps sped up **local recovery** by 2.4–2.6×. Selected CHOLMOD still completed the **whole query** faster. A synthetic control placed 2,048 inputs and 2,048 outputs on a chain of 65,537 vertices. The sweeps were about 76–77× faster than the pairwise method for recovery alone.

- [Original road networks and ablations](review-results.json) · [Independent repeat](review-repeat.json)
- [Original Germany road network](review-germany.json) · [Germany repeat](review-germany-repeat.json) · [NetworKit LAMG baseline](review-lamg.json)

## SuperLU and controlled subdivision

Each query specifies 32 inputs and reads 64 vertices. The table shows first-run medians on Apple M2. The baseline uses the faster of two SuperLU orderings. Both methods reuse their matrix factorization.

| Graph source | Vertices | Retained vertices | Full solve | Path solve | Speedup |
|---|---:|---:|---:|---:|---:|
| Original Minnesota road network | 2,642 | 1,204 | 62.3 µs | 53.3 µs | 1.17× |
| Original western US power grid topology | 4,941 | 3,285 | 113.6 µs | 99.2 µs | 1.14× |
| Original Luxembourg road network | 114,599 | 16,905 | 2.188 ms | 0.471 ms | 4.645× |
| Power grid topology with every edge subdivided into 64 segments | 420,363 | 3,285 | 5.308 ms | 0.158 ms | 33.70× |

A repeat in a separate Python process gave 4.705× on Luxembourg and 34.62× on the subdivided power grid. Each run had 9 groups of 180 timed queries. Against the two full solvers, the maximum error was about $1.77\times10^{-11}$ after normalizing by the largest absolute output in each query.

On Luxembourg, initial setup and factorization took 28.9 ms for the path solver and 57.7 ms for the full solver. With initial Numba compilation included, the two runs put the break-even point at about 638–659 queries. In this fixed-network solver, changes to the graph, weights, or grounding require rebuilding the factorization.

## Scope of the proof

The equations use a weighted graph Laplacian with a grounding term. Edge weights are positive, and every connected component has at least one positive ground conductance. For a fixed set of retained vertices and a fixed query size, lengthening the paths does not increase the work of solving at individual path vertices. Aside from the core solve, each query builds the core right-hand side and sorts and scans the requested inputs and outputs by position along each path.

The implementation combines Kron reduction, degree-two elimination, and tridiagonal inverse formulas in one interface. Inputs and outputs inside paths can change from query to query. The analysis proves that each query can skip unrequested vertices along the paths. The technical report gives the formulas, the proof for the two sweeps, the benchmark limits, and the references for the existing techniques.

- [Technical report PDF](note.pdf)
- [Full timings](benchmark-results.json) and [repeat results](benchmark-repeat.json)
- [Verification record](verification.json)

## Reproduce locally

The main API is in `path_solver.py`. The download-free `verify.py` script checks 23 Schur complements computed directly and 392 queries, including very long paths, cycles, repeated indices, and disconnected graphs.

```sh
python -B verify.py
```

```python
import numpy as np
from scipy.sparse import diags
from path_solver import PathSolver

# 0 — 1 — 2 — 3, with a unit ground conductance at every vertex
adjacency = diags([np.ones(3), np.ones(3)], [-1, 1], shape=(4, 4), format="csr")
solver = PathSolver(adjacency, ground=1.0)
print(solver.solve_selected(sources=[1], values=[1.0], targets=[2, 3]))
# [0.19047619 0.09523810]
```

The benchmark starts with the original graph topology and sets every original edge conductance to 1. A script constructs the grounded problem and the subdivided control. Download the three public datasets once and keep them locally.

```sh
mkdir -p data
curl -fL https://raw.githubusercontent.com/dgleich/matlab-bgl/master/graphs/minnesota.mat -o data/minnesota.mat
curl -fL https://public.websites.umich.edu/~mejn/netdata/power.zip -o data/power.zip
curl -fL https://nrvis.com/download/data/misc/luxembourg_osm.zip -o data/luxembourg_osm.zip
python -B benchmark.py --data-dir data > local-results.json
```

Use `--datasets luxembourg_osm --lengths 1` to run only the original Luxembourg road network.

### Native CHOLMOD and MUMPS baselines

Use the CHOLMOD and MUMPS bridge built above. The `data/` directory already contains Luxembourg from the previous step. The road-network tests use separate batches in their query schedule so each method processes its own queries consecutively.

```sh
curl -fL https://nrvis.com/download/data/misc/belgium_osm.zip -o data/belgium_osm.zip
curl -fL https://nrvis.com/download/data/misc/netherlands_osm.zip -o data/netherlands_osm.zip
python -B verify.py --library "$review_library"
python review_benchmark.py --data-dir data --library "$review_library" \
  --inverse-on luxembourg_osm belgium_osm netherlands_osm > local-review.json
```

Add `--seed 8713` to reproduce the second set of queries. For Germany, the following run compares selected CHOLMOD with the three Kron variants.

```sh
curl -fL https://nrvis.com/download/data/dimacs10/inf-germany-osm.zip -o data/inf-germany-osm.zip
python review_benchmark.py --data-dir data --library "$review_library" \
  --datasets germany_osm --selected-only --no-control --corridor-queries 0 > local-germany.json
```

### NetworKit LAMG

LAMG represents the same equations with an added ground vertex. After solving, subtract the solution at that vertex from the outputs. The pinned NetworKit package is available on Linux x86-64, Linux ARM64, and Apple Silicon. The commands build the LAMG bridge and reproduce the comparison on the three original road networks.

```sh
lamg_prefix="$native_build/lamg"
"${MAMBA:-mamba}" create -y -p "$lamg_prefix" --override-channels -c conda-forge 'libnetworkit=11.2.1'
mkdir -p "$native_build/tlx"
curl -fL https://codeload.github.com/tlx/tlx/tar.gz/2dd63ab839909f0b43cd02108a1869c4670b2c8e \
  -o "$native_build/tlx.tar.gz"
tar -xzf "$native_build/tlx.tar.gz" --strip-components=1 -C "$native_build/tlx"
lamg_library="$(bash build-native.sh lamg "$lamg_prefix" "$native_build" "$native_build/tlx")"
python lamg_benchmark.py --data-dir data --library "$review_library" \
  --lamg-library "$lamg_library" --datasets luxembourg_osm belgium_osm netherlands_osm \
  > local-lamg.json
```

To rebuild the figures and tables from the archived results, run `python report_assets.py` and `python review_assets.py`, then run `xelatex note.tex` twice.

## Zenodo DOI

- Optimal Approximate Realizations under Sparse Edits · [10.5281/zenodo.24855331](https://doi.org/10.5281/zenodo.24855331)
- Exact Conductance Scenarios in Branching Network Patches · [10.5281/zenodo.24682510](https://doi.org/10.5281/zenodo.24682510)
- Fast Exact Conductance Scenarios on Corridors · [10.5281/zenodo.24855337](https://doi.org/10.5281/zenodo.24855337)
- Exact Affine Realizations under Sparse Interventions · [10.5281/zenodo.24682532](https://doi.org/10.5281/zenodo.24682532)
- Hybrid Voltage Solves with Conductance References · [10.5281/zenodo.24855354](https://doi.org/10.5281/zenodo.24855354)
- Selected Laplacian Solves on Long Graph Paths · [10.5281/zenodo.24855368](https://doi.org/10.5281/zenodo.24855368)
- Exact Conductance Sweeps and Affine State Size · [10.5281/zenodo.24855373](https://doi.org/10.5281/zenodo.24855373)
- Affine Realizations under Sparse Conductance Edits · [10.5281/zenodo.24682382](https://doi.org/10.5281/zenodo.24682382)
- Complexity of Minimum-Dimensional Sparse Realizations · [10.5281/zenodo.24682594](https://doi.org/10.5281/zenodo.24682594)

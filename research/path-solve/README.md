# Faster repeated sparse linear solves with graph reduction

English · [繁體中文](README.zh-TW.md)

Consider a fixed road or circuit network. Each query changes the inputs at a few vertices and reads the solutions at a few vertices. This solver replaces each long, unbranched path with an equivalent edge, solves the reduced graph, and recovers the requested values along the paths. It solves the same system of equations.

## Follow-up study on simultaneous resistance changes

When a corridor has no interior injection or observation points, all resistance changes along it combine into a two-terminal $2\times2$ update. A query that uses the interior adds back only the positions it needs. The prototype uses a tree to recompute affected sections of long corridors, scans short, dense sections directly, and supports setting conductance to zero. [Follow-up paper](corridor-scenarios.pdf) · [XeLaTeX source](corridor-scenarios.tex) · [Solver](corridor_scenarios.py)

On the positive-resistance subgraph of IBM PG1, with 256 resistance changes per query, the default method took a median of about 29.8 µs. Rescanning the short corridors on the same backbone took about 29.2 µs, CHOLMOD with a precomputed factorization and a multiple-rank update took about 305 µs, and the cached edge-by-edge Woodbury method took about 1,395 µs. A separate control used a 100,000-vertex corridor. With 512 edge changes per query, the default method was 5.45× faster than scanning each interval on the same backbone and 1.44× faster than skipping unchanged sections one at a time. On the original Belgium road network with 1,441,295 vertices, the median for 512 edge changes was about 46.2 µs. The experiments use a linear model with positive grounding and synthetic changes and currents. [Main experiment JSON](scenario-results.json) · [Repeat and million-vertex experiment](scenario-repeat.json) · [Original IBM data](https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpgbench.html)

The verifier solves the full equations in rational arithmetic for 96 small-graph scenarios. A weakly grounded example also distinguishes an open circuit from a tiny nonzero conductance exactly, even though the additive update rounds to $-1$ in binary64 for both. Lean 4 proves that a corridor of any length reduces to its endpoint energy and that the update rank is bounded by the number of affected endpoints. The PDF proves how the reductions fit together across the network and establishes the running-time bound. [Numerical verification](corridor-verification.json) · [Verifier](verify_corridor_scenarios.py) · [Lean source](CorridorMerge.lean)

Run the commands from this directory with the Python packages in `requirements.txt` below. The small-graph verification and the comparison of three corridor methods run directly. The CHOLMOD baseline requires a compiled bridge.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python -B verify_corridor_scenarios.py
python -B benchmark_scenarios.py --control 100000 --trials 48 --seed 28123
xelatex -halt-on-error corridor-scenarios.tex
xelatex -halt-on-error corridor-scenarios.tex
```

The full run uses CHOLMOD 5.3.1. Set `CHOLMOD_PREFIX` to the installation directory containing `lib` and `include/suitesparse`. The adjacent `road-routing/prepare.py` script converts the downloaded road networks to binary edge lists with their original topology.

```sh
scenario_data="$(mktemp -d)"
curl -fL https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpg/ibmpg1.spice.bz2 -o "$scenario_data/ibmpg1.spice.bz2"
curl -fL https://web.ece.ucsb.edu/~lip/PGBenchmarks/ibmpg/ibmpg2.spice.bz2 -o "$scenario_data/ibmpg2.spice.bz2"
curl -fL https://nrvis.com/download/data/misc/luxembourg_osm.zip -o "$scenario_data/luxembourg_osm.zip"
curl -fL https://nrvis.com/download/data/misc/belgium_osm.zip -o "$scenario_data/belgium_osm.zip"
python ../road-routing/prepare.py "$scenario_data" "$scenario_data" --datasets luxembourg_osm belgium_osm
cc -std=c17 -O3 -fPIC -shared -I"$CHOLMOD_PREFIX/include/suitesparse" \
  -L"$CHOLMOD_PREFIX/lib" -Wl,-rpath,"$CHOLMOD_PREFIX/lib" scenario_cholmod.c -lcholmod \
  -o "$scenario_data/scenario_cholmod.so"
python -B benchmark_scenarios.py --cholmod-library "$scenario_data/scenario_cholmod.so" \
  --trials 48 --seed 28123 --full-checks 2 --control 100000 \
  --ibm "$scenario_data/ibmpg1.spice.bz2" "$scenario_data/ibmpg2.spice.bz2" \
  --roads "$scenario_data/luxembourg_osm.bin"
python -B benchmark_scenarios.py --cholmod-library "$scenario_data/scenario_cholmod.so" \
  --cholmod-backbone --native-reference --trials 24 --seed 28147 --full-checks 1 --control 100000 \
  --ibm "$scenario_data/ibmpg1.spice.bz2" "$scenario_data/ibmpg2.spice.bz2" \
  --roads "$scenario_data/belgium_osm.bin"
```

Run `lake build CorridorMerge` from the math repository root to check the Lean proof.

## Simultaneous edits in a branching patch

Fix the network outside a patch and eliminate it once. Subsequent queries can exactly recompute the response to any batch of registered resistance changes inside the patch, including open circuits, with injection and observation points inside the patch. In IBM PG2 the test patch had 480 interior vertices, 437 of degree at least three. With 768 changes per query, the median was 165.7 µs. CHOLMOD's multiple-rank updates on the same patch took 1,005.4 µs. CHOLMOD's updates were faster for single changes. The paper also compares full refactorization on the 1,441,295-vertex Belgium road network. [Paper PDF](branching-patches.pdf) · [Source](branching-patches.tex) · [Main experiment](patch-results.json) · [Second seed](patch-repeat.json)

The theorem identifies the smallest response space shared by the entire family of scenarios. At generic positive conductances, its dimension equals the size of a largest edge set that forms a forest in both contracted graphs. It can be computed by graphic matroid intersection. A common forest certifies the lower bound, and an edge partition certifies the upper bound. Lean 4 checks equivalence under exterior elimination, the fixed-space decomposition, the rank identity for positive definite scenarios, and the non-cancellation condition for coefficients on distinct monomials. [Solver](patch_scenarios.py) · [Graph certificate implementation](intervention_rank.py) · [Verification](patch-verification.json) · [Lean source](PatchRank.lean)

Run the following from this directory. Reuse the data and CHOLMOD shared library from the previous section, including the Belgium road network.

```sh
python -B verify_intervention_rank.py
python -B benchmark_patches.py --library "$scenario_data/scenario_cholmod.so" --trials 24 --seed 84213 \
  --ibm "$scenario_data/ibmpg2.spice.bz2" \
  --roads "$scenario_data/luxembourg_osm.bin" "$scenario_data/belgium_osm.bin"
python -B benchmark_patches.py --library "$scenario_data/scenario_cholmod.so" --trials 12 --seed 84241 \
  --ibm "$scenario_data/ibmpg2.spice.bz2" --roads "$scenario_data/belgium_osm.bin"
```

Run `lake build PatchRank` from the math repository root to check the Lean proofs.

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

Use Python 3.12. The main API is in `path_solver.py`. The download-free `verify.py` script checks 23 Schur complements computed directly and 392 queries, including very long paths, cycles, repeated indices, and disconnected graphs.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python verify.py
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
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
  python benchmark.py --data-dir data > local-results.json
```

Use `--datasets luxembourg_osm --lengths 1` to run only the original Luxembourg road network.

### Native CHOLMOD and MUMPS baselines

On macOS, use the Conda packages and clang to build the benchmark bridge, then download the public road networks. The `data/` directory already contains Luxembourg from the previous step. The road-network tests use separate batches in their query schedule so each method processes its own queries consecutively.

```sh
curl -fL https://nrvis.com/download/data/misc/belgium_osm.zip -o data/belgium_osm.zip
curl -fL https://nrvis.com/download/data/misc/netherlands_osm.zip -o data/netherlands_osm.zip
review_build="$(mktemp -d)"
review_native="$review_build/native"
mamba create -y -p "$review_native" --override-channels -c conda-forge \
  'libcholmod=5.3.1' 'mumps-seq=5.8.2' 'libblas=*=*openblas'
clang -std=c11 -O3 -dynamiclib -I"$review_native/include" -I"$review_native/include/suitesparse" \
  -L"$review_native/lib" -Wl,-rpath,"$review_native/lib" native_factors.c \
  -lcholmod -ldmumps_seq -o "$review_build/libpathbench.dylib"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_DYNAMIC=FALSE
python verify.py --library "$review_build/libpathbench.dylib"
python review_benchmark.py --data-dir data --library "$review_build/libpathbench.dylib" \
  --inverse-on luxembourg_osm belgium_osm netherlands_osm > local-review.json
```

Add `--seed 8713` to reproduce the second set of queries. For Germany, the following run compares selected CHOLMOD with the three Kron variants.

```sh
curl -fL https://nrvis.com/download/data/dimacs10/inf-germany-osm.zip -o data/inf-germany-osm.zip
python review_benchmark.py --data-dir data --library "$review_build/libpathbench.dylib" \
  --datasets germany_osm --selected-only --no-control --corridor-queries 0 > local-germany.json
```

### NetworKit LAMG

LAMG represents the same equations with an added ground vertex. After solving, subtract the solution at that vertex from the outputs. The following commands reproduce the iterative-solver comparison on the three original road networks.

```sh
lamg_native="$review_build/lamg"
mamba create -y -p "$lamg_native" --override-channels -c conda-forge 'libnetworkit=11.2.1'
mkdir -p "$review_build/tlx"
curl -fL https://codeload.github.com/tlx/tlx/tar.gz/2dd63ab839909f0b43cd02108a1869c4670b2c8e \
  -o "$review_build/tlx.tar.gz"
tar -xzf "$review_build/tlx.tar.gz" --strip-components=1 -C "$review_build/tlx"
clang++ -std=c++20 -O3 -DNDEBUG -Xpreprocessor -fopenmp -dynamiclib \
  -I"$lamg_native/include" -I"$review_build/tlx" -L"$lamg_native/lib" -Wl,-rpath,"$lamg_native/lib" \
  lamg_bridge.cpp -lnetworkit -lomp -o "$review_build/libpathlamg.dylib"
python lamg_benchmark.py --data-dir data --library "$review_build/libpathbench.dylib" \
  --lamg-library "$review_build/libpathlamg.dylib" --datasets luxembourg_osm belgium_osm netherlands_osm \
  > local-lamg.json
```

To rebuild the figures and tables from the archived results, run `python report_assets.py` and `python review_assets.py`, then run `xelatex note.tex` twice.

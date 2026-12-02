# Certifying Local Defects in a Periodic Circuit

[繁體中文](README.zh-TW.md)

A grounded periodic grid with a few changed bonds can answer selected voltage
queries without factoring the edited grid or computing a full voltage field.
One Fourier-derived Green column serves the entire grid. A second result is an
a posteriori certificate that checks that column once using rational
arithmetic and then checks each query at its requested vertices and defect
endpoints.

## What is proved

Let `A₀` be the Laplacian of an `m × m` torus with constant axis conductances
`gₓ, gᵧ` and a uniform ground shunt `μ > 0`. Its Fourier mode `(a,b)` has
eigenvalue

```text
λ(a,b) = μ + 4gₓ sin²(πa/m) + 4gᵧ sin²(πb/m).
```

Writing `N = m²`, the Green matrix `G = A₀⁻¹` is a translation of one column.
For edge defects, use oriented incidence columns `Bⱼ = eᵤ − eᵥ` and signed
conductance changes `D` on the diagonal. The edited system is
`A′ = A₀ + BDBᵀ`. For any right-hand side `b`, solve

```text
(I + DBᵀGB)y = DBᵀGb,
x = G(b − By).
```

Indeed, multiplying the proposed `x` by `A′` gives
`b + B(DBᵀGb − (I + DBᵀGB)y)`. If `A′` is invertible and
`(I + DBᵀGB)z = 0`, then `A′GBz = 0` implies `GBz = 0` and then `z = 0`.
Thus the small system allows deletions, zero changes and repeated columns as
long as the final system is invertible. Positive grounding and nonnegative
final bond conductances suffice. The same algebra works in the mean-zero
subspace for an ungrounded circuit with balanced input and an invertible
edited restriction. A local shunt edit uses an `eᵤ` column and requires the
full Green function in this formula.

The periodic inverse splits as `G = H + 11ᵀ/(μN)`, where `H` has zero
constant mode. Edge incidence annihilates the constant mode. Keep this mode
separate, so cancellation of bond differences occurs exactly in the
representation. An FFT prepares the table in `O(N log N)` time and
`O(N)` storage. Using straightforward dense linear algebra, a selected
query with `k` defects, `s` source vertices and `p` outputs uses
`O(k³ + k² + k(s+p) + sp)` arithmetic and avoids a full grid vector. The
full-field route adds an FFT and its inverse.

Fourier diagonalization of the periodic reference and Woodbury bond updates
are established methods. The circuit here uses a finite grounded reference,
selected queries and a residual certificate. [Strang's Fourier lecture](https://ocw.mit.edu/courses/18-065-matrix-methods-in-data-analysis-signal-processing-and-machine-learning-spring-2018/resources/lecture-31-eigenvectors-of-circulant-matrices-fourier-matrix/) · [Henderson and Searle (1981)](https://doi.org/10.1137/1023004) · [Cserti and Dávid, §3](https://arxiv.org/html/2506.18654v1#S3) · [The repository's PathSolve baseline](../../path-solve/README.md)

## What the certificate checks

Treat each rounded entry of the zero-mode-free Green column `ĥ` as its exact
binary rational. Using the physical stencil, compute
`ρ = ‖e₀ − 1/N − A₀ĥ‖∞`. Translation gives the same entrywise bound for
`I − A₀Ĝ`, where `Ĝ` includes the exact constant term. For a rounded reduced
coefficient vector `ŷ`, use the sparse vector `w = b − Bŷ` and the
conceptual field `x̂ = Ĝw`. At the defect endpoints, compute
`η = ŷ − DBᵀx̂`. Then

```text
b − A′x̂ = (I − A₀Ĝ)w + Bη,
‖b − A′x̂‖∞ ≤ ρ ‖w‖₁ + ‖Bη‖∞.
```

At a vertex where `|x − x̂|` is largest, sign the error so it is positive
there. Every edge term in that row is nonnegative. This gives
`‖x − x̂‖∞ ≤ ‖b − A′x̂‖∞/μ`. The reported bound adds the exactly checked
difference between the reported values and `x̂` at their targets. After the
one-column check, the bound needs at most `2k+p` rows of the convolution
against at most `s+2k` entries of `w`. These are arithmetic operation counts.
The reference checker uses Python rational arithmetic, with a separate
runtime cost. Lean 4.19 checks the maximum principle, translation
equivariance and sparse residual transfer. The three audited theorems use
`propext`, `Classical.choice` and `Quot.sound`. The Fourier calculation and
the reported numerical bounds are independently checked by the executable
fixtures. [Certificate implementation](selected_certificate.py) · [Lean 4 proof](GroundedResidual.lean)

The deterministic fixture uses exact Fourier inversion on a `3 × 4` and
a `4 × 4` torus. It checks 400 grounded inverse entries against an
independently assembled rational stencil, six full edited solutions
(including a shunt deletion) and 144 projected inverse entries on the
ungrounded `3 × 4` torus. A connected one-edge deletion gives exactly
`292/1025` at the origin. [Fixture checker](verify_exact.py) · [Exact results](exact-fixtures.json)

## Numerical results

One thread on arm64 macOS, Python 3.12.8, NumPy 2.2.6 and SciPy 1.16.1. Every
method gets the same seeded network, bond replacements, eight current source
vertices and eight targets. Each row records ten requests after one warmup.
SuperLU uses a fresh sparse assembly, ordering, factorization and full
solve per request. The selected column returns only those eight values, and the full-field
column gives the cost when all voltages are needed.
Times are medians in microseconds and exclude reusable setup, which is
measured separately. [Benchmark and complete measurements](benchmark-results.json)

| Grid | Bonds edited | FFT selected | FFT full field | SuperLU direct | Direct ÷ selected |
|---|---:|---:|---:|---:|---:|
| 16 × 16 | 1 | 68 | 79 | 324 | 4.73× |
| 16 × 16 | 8 | 70 | 82 | 326 | 4.66× |
| 16 × 16 | 32 | 123 | 133 | 314 | 2.56× |
| 16 × 16 | 256 | 2,308 | 2,297 | 331 | 0.14× |
| 48 × 48 | 1 | 70 | 100 | 4,400 | 62.80× |
| 48 × 48 | 8 | 76 | 102 | 4,586 | 60.53× |
| 48 × 48 | 32 | 136 | 160 | 4,509 | 33.14× |
| 48 × 48 | 256 | 2,425 | 2,474 | 4,515 | 1.86× |
| 96 × 96 | 1 | 98 | 194 | 22,172 | 227.02× |
| 96 × 96 | 8 | 100 | 192 | 22,198 | 222.86× |
| 96 × 96 | 32 | 175 | 234 | 22,418 | 128.09× |
| 96 × 96 | 256 | 2,765 | 2,703 | 21,901 | 7.92× |

Across all 120 requests the maximum selected absolute error against SuperLU
was `1.94e−16`. Maximum full-field absolute error was `1.78e−15` and
maximum full-field relative infinity-norm error was `1.85e−15`. The
rational checker certified the first timed request of each row, with a
largest selected error **upper bound** of `7.43e−15`, independent of the LU
answer. In the `96 × 96` series, FFT table setup was 0.072 ms and one-column
rational checking took 98 ms. Across the 12 certified requests, query
checking itself took 0.175–43.3 ms. This cost is separate from the table's
floating-point solve time.

On the `96 × 96` grid, the resident kernel and Fourier arrays occupy
111,360 bytes. One `256 × 256` defect matrix occupies 524,288 bytes, and
the sparse LU factors use about 6.78 MB for the 256-defect case. These are
array and factor sizes. Peak process memory also includes common grid arrays,
temporary lookups and solver workspaces.

## Failure cases and open comparisons

- Isolating one vertex of an ungrounded grid by deleting its four bonds can
  make the reduced matrix singular. The exact fixture injects a unit of
  current into the resulting isolated component, so even globally balanced
  input fails the componentwise balance condition.
- With a ground shunt of `2⁻⁵⁸` on a `4 × 4` grid and balanced input,
  storing the constant mode directly in a binary64 Green table loses the
  bond-scale information. The four computed outputs are all zero and the
  largest error against exact rational voltages is 0.39118. Keeping the
  constant mode separate reduces the error to `5.55e−17`.
- On the smallest grid, 256 edits make the selected solve about 6.97 times
  slower than fresh SuperLU. A high-rank update loses the computational
  benefit even when the reference remains periodic.

The comparison is against fresh SuperLU on a homogeneous torus. Reused
sparse Cholesky, preconditioned solvers, heterogeneous grids and tight
certification under very weak grounding remain open comparisons. Wider
application of the certificate requires a reusable bound on the Green
columns of the chosen reference.

## Reproduce

The fixture and certificate use Python's standard library. The benchmark
was run with NumPy 2.2.6 and SciPy 1.16.1 in Python 3.12. Its raw outputs
include the seed, setup and solve timings, residuals and rational error
bounds. The independent PathSolve corridor checker reproduced the existing
96-case fixture byte for byte. [PathSolve fixture](../../path-solve/corridor-verification.json)

```bash
topic=research/verification-representations/fourier
python -B "$topic/verify_exact.py" | diff -u "$topic/exact-fixtures.json" -
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 \
  python -B "$topic/benchmark_periodic_defects.py"
lake build GroundedResidual
```

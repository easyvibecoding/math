# Neural activation certificates

English · [繁體中文](README.zh-TW.md)

Threshold verification for a shared-logit attention head reduces to the square $(e^t-1)^2$. Two synthetic networks show how this local relation can remain compact through repeated composition. The mathematical note also gives exact sigmoid and softmax comparisons, the obstruction to a finite semialgebraic sigmoid graph, and rational enclosures for general softmax on bounded logit domains. [Derivations](exact.md) · [Lean 4](ActivationCertificates.lean) · [Measured results](results.json)

The [coupled attention follow-up](coupled-attention/README.md) uses connected graph logits and input-dependent QK with shared Taylor bounds.

The [local text classification checker](sentiment-stability/README.md) applies finite coverage and input equivalence to a trained Tiny BERT sentiment model.

## Benchmark queries

Both families use $u=e^t\in[1/2,2]$. The readout multiplies $n$ positive factors and must stay at or above the product of the local thresholds. The script uses $n=3,6,9$ for both families.

| Family | Structure | Factor and local threshold |
|---|---|---|
| Shared attention heads | $n$ parallel heads with identical three-way logits $(t,0,-t)$, values $(1,0,1)$, and a product readout. All heads share one real parameter. | $(1+u^2)/(1+u+u^2)$, threshold $2/3$ |
| Independent sigmoid cascade | $n$ consecutive agreement gates. Each stage uses independent draws from a two-class gate and its own scalar logit $t_i$. Passing a stage requires agreement of the draws. | $\sigma(t_i)^2+(1-\sigma(t_i))^2=(1+u_i^2)/(1+u_i)^2$, threshold $1/2$ |

Subtracting the respective threshold and clearing its positive denominator produces $(u-1)^2$ in each case. In the sigmoid cascade the denominator for this margin is $2(1+u)^2$. Equality holds with every $u_i=1$. The scope is synthetic networks with these positive product readouts.

## Methods and costs

- **Direct expansion** forms the exact collected threshold polynomial. It uses repeated convolution for the shared attention model and an explicit dense coefficient tensor for independent sigmoid stages. Each factor is invariant under $u\mapsto1/u$, so testing the appropriate power polynomial on $[1,2]$ in every variable covers the original domain. The script checks nonnegative integer-scaled Bernstein coefficients on that folded box.
- **Interval propagation** uses rational endpoints. For attention, it first encloses $S=u+1/u$ and then applies $S/(S+1)$ by monotonicity. For the sigmoid cascade, it encloses each sigmoid and complement before taking the sum of the two squares. It propagates products of these positive intervals. All six output intervals straddle the required threshold.
- **Partitioned exact certificate** checks the local margin on $[1/2,1]$ and $[1,2]$ using degree-two Bernstein coefficients and combines the lower bounds by multiplying positive factors. The shared attention proof stores the two cells once and lists the $n$ uses. Each independent sigmoid input gets its own pair of cells. The proof composes the local covers without materializing their Cartesian product.

For a degree-$d$ polynomial the Bernstein coefficient of index $i$ contributed by $u^k$ on $[a,b]$ is

$$
\sum_{j=0}^{\min(i,k)}
\frac{\binom{k}{j}\binom{i}{j}}{\binom{d}{j}}\,a^{k-j}(b-a)^j .
$$

This follows by substituting $u=a+(b-a)s$ and expressing each $s^j$ in the degree-$d$ Bernstein basis. The basis is nonnegative on $s\in[0,1]$. The direct multivariate checker applies the transformation on each axis of the tensor.

Each cell below gives **states / median wall milliseconds / peak traced Python bytes / certificate bytes**. Time includes certificate generation and JSON encoding, with six rotated samples per method after one warmup. Peak is from a separate run under Python's tracemalloc. A certificate's size is its compact JSON encoding. Direct counts power and Bernstein coefficient slots, intervals count pairs of bounds, and the partition counts local Bernstein coefficients plus factor references. The interval artifacts record valid enclosures and an unresolved decision.

| Family | Size | Direct expansion · proved | Interval propagation · unresolved | Partition · proved |
|---|---:|---:|---:|---:|
| Shared attention | 3 | 14 / 0.413 / 4,376 / 275 | 5 / 0.017 / 2,330 / 277 | 9 / 0.106 / 2,036 / 421 |
| Shared attention | 6 | 26 / 2.088 / 15,928 / 415 | 8 / 0.022 / 2,972 / 347 | 12 / 0.102 / 2,062 / 429 |
| Shared attention | 9 | 38 / 5.796 / 42,104 / 650 | 11 / 0.023 / 3,862 / 432 | 15 / 0.092 / 2,281 / 438 |
| Independent sigmoid | 3 | 54 / 0.084 / 2,008 / 395 | 12 / 0.029 / 4,011 / 391 | 21 / 0.261 / 3,392 / 803 |
| Independent sigmoid | 6 | 1,458 / 2.020 / 55,162 / 7,564 | 24 / 0.057 / 7,821 / 611 | 42 / 0.503 / 5,353 / 1,377 |
| Independent sigmoid | 9 | 39,366 / 81.845 / 1,885,346 / 274,332 | 36 / 0.318 / 12,645 / 861 | 63 / 0.805 / 7,796 / 1,951 |

The compact certificate has overhead on the smallest sigmoid case, where direct expansion ran faster and used fewer bytes. The measured timings depend on the implementation and host. [Results and environment](results.json)

## Growth and failure cases

For shared attention, the collected polynomial has degree at most $2n$ in one variable, so its proof uses at most $2n+1$ power coefficient slots. The independent sigmoid query after clearing denominators is

$$
2^n\prod_{i=1}^{n}(1+u_i^2)
-\prod_{i=1}^{n}(1+2u_i+u_i^2).
$$

For each exponent vector in $\{0,1,2\}^n$, let $s$ count its ones. The coefficient is $2^n-1$ when $s=0$, and $-2^s$ when $s>0$. For $n\ge1$ every coefficient is nonzero. This proves the $3^n$ growth of the fully expanded representation. The partition stores six local coefficients per independent input and $n$ factor references. At $n=16$ the expanded polynomial has $43{,}046{,}721$ nonzero terms. The direct method hit its configured 200,000-slot cutoff before allocation. A packed four-byte-per-coefficient array alone would occupy 172,186,884 bytes. The partitioned run proved the $n=16$ query with 112 states, a 3,303-byte certificate, and a 13,028-byte traced peak.

Interval failure also occurs for one tied attention head. On $t\in[0,\log 2]$, relaxing the logits independently admits scores $(1,1,1/2)$, which yield $3/5$. The true minimum is $2/3$. Every nontrivial interval touching the equality point has an analogous loss of dependence. [Proof of the local failure](exact.md#a-zero-margin-regression-case)

The general softmax example checks the third probability for logits $(-7/10,1/5,13/10)$ using rational Taylor bounds with degree 12. Its enclosure has width about $3.1744\times10^{-10}$ and lies strictly above $2/3$. Over the entire independent box of radius $1/100$ around the same logits, the exact rational lower endpoint is about $0.67674348$ and still exceeds $2/3$. For $|z_i|\le2$, the degree-12 exponential envelope has lower endpoint at least $18243225/134800213$ and width at most $4/2606175$ at each point. The JSON gives the exact rationals, a pointwise softmax width bound, and a separately computed decimal cross-check. [Envelope proof and domain assumptions](exact.md#rational-envelopes-for-general-finite-logits) · [Rational endpoints](results.json)

## Reproduce

Run from the repository root with Python 3.10 or newer and the pinned Lean toolchain on the executable search path.

~~~bash
python3 -B research/verification-representations/neural/verify.py --repeats 6 \
  --certificates /tmp/math-neural-certificates
lake env lean -DwarningAsError=true \
  research/verification-representations/neural/ActivationCertificates.lean
~~~

The Python script prints the metrics and exact checks as JSON. The optional directory receives the serialized certificates, including the unresolved interval artifacts. The recorded host uses macOS 27.2.1 arm64 and Python 3.15.2. The Lean file checks seven claims covering the ReLU equivalence, softmax ordering, sigmoid threshold, binary softmax identity, the two local margin formulas, and the positive product step. The analytic arguments for integer slopes, semialgebraic obstructions and envelope remainders are in the derivations. [Lean source](ActivationCertificates.lean) · [Derivations](exact.md)

The previous neural-circuit verifiers were replayed and matched their expected JSON.

~~~bash
python3 -B research/neural-circuits/verify_neural_interventions.py \
  | diff -u research/neural-circuits/verification.json -
python3 -B research/neural-circuits/verify_shared_interventions.py \
  | diff -u research/neural-circuits/shared-verification.json -
python3 -B research/neural-circuits/verify_silent_queries.py \
  | diff -u research/neural-circuits/silent-query-verification.json -
~~~

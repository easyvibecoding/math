# Verifying coupled attention with graph and Taylor certificates

English · [繁體中文](README.zh-TW.md) · [Paper PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](CoupledAttention.lean) · [Raw results](results.json) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24736111)

At the half threshold, nonnegative edge weights turn a fixed-value graph attention head into an exact PSD test. A supplied positive scale turns that test into a certificate checked in one pass over the vertices and edges. For a seeded set of small quadratic QK heads, a shared Taylor enclosure closed 34 of 36 queries within 31 visits per query. Independent intervals closed 31.

## Three experiments

1. **Exact checks.** Shared affine logits yield two squares. In the input-dependent QK fixture the three foreground logits sum to zero and give a global lower bound of $3/4$. One key edit gives an exact counterexample at $(1/16,0)$ to that threshold, while preserving a box lower bound of $95/127>187/250$. Independent intervals leave all four queries unknown on the same box.
2. **Coupled graphs.** Three sizes each of chains, square grids, and complete graphs use both degree diagonals and nonconstant positive scales. A heavier edge at a fixed diagonal gives a rational quadratic-form witness for each of nine edited cases. On the dense scaled case with 64 variables, the local certificate built and checked in 3.053 and 3.035 ms, with 428 bytes of certificate data. The natural-order rational sparse $LDL^\top$ transcript took 140.762 and 145.712 ms, with 274,607 bytes. These timings include encoding and decoding and assume the local checker receives the scaling vector. The graph input has 2,016 edges and consumes 27,696 bytes before either method constructs a certificate.
3. **Seeded QK heads.** The same 36 queries use fixed values, rational affine Q and K maps, the box $[-1,1]^2$, and the same directed exponential enclosures. At 127 visits per query both methods obtain 10 proofs and 26 witnesses. The shared Taylor intersection uses 255 visits in total versus 431. Total median construction time summed across queries is 277 ms versus 260 ms. At the lower budget, the two methods preserve their unresolved cases separately.

## Where the methods apply

| Method | Boundary |
|---|---|
| Exact algebra | Requires a shared identity or a mean relation. The edited QK fixture shows how a small perturbation can change the exact threshold. |
| Graph PSD and positive scaling | Global equivalence requires the nonnegative-edge architecture. PSD is sufficient on bounded boxes, where further cases can hold. The paper gives a two-vertex separation. |
| Independent intervals | Offers cheap rigorous enclosures. A box crossing the threshold gives an unknown result. |
| Shared Taylor | Uses bounded quadratic logits and fixed values. It costs more per box and can prove more queries at the same visit budget. |

Lean checks the affine identity, the exact QK bounds and counterexample, the graph equivalence at $1/2$, and the scaled edge certificate. The Python checker makes decisions with exact rational interval endpoints and a common directed grid of scale $2^{-40}$ for exponential evaluation. The separate decimal spot checks and wall times are recorded as empirical data. The [minimum follow-up](minimum/README.md) certifies quadratic growth for seed 18 and measures the cost of verifying thresholds close to its minimum.

## Reproduce

Run from the repository root with Python 3.10 or newer and Lean 4.19.0. The scripts use the Python standard library and the same Taylor-tail rule as the [earlier activation study](../README.md).

~~~bash
topic=research/verification-representations/neural/coupled-attention
python3 -B "$topic/bench.py" --repeats 6 --check "$topic/results.json" > /tmp/coupled-attention.json
python3 -B "$topic/bench.py" --budget 31 --repeats 1 > /tmp/coupled-attention-budget31.json
lake build CoupledAttention
lake env lean -DwarningAsError=true research/ProofAudit.lean
~~~

Use `--certificates /tmp/coupled-attention-certs` to retain the individual JSON certificates. `--check` compares deterministic fields and leaves timing and host metadata out of the equality test. The recorded run uses macOS 27.2.1 arm64 and Python 3.12.8. It records construction and checking times, separate traced peaks, input and certificate sizes, all exact QK weights, and every witness or unresolved frontier.

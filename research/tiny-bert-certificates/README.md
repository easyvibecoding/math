# A replayable local certificate for a trained Tiny BERT

English · [繁體中文](README.zh-TW.md)

A fixed public sentiment model, both Transformer blocks and the classifier included, has a strict logit-margin certificate along a one-dimensional continuous embedding perturbation. For `Excellent movie.`, a single shared-variable envelope proves the positive margin exceeds 3.152 on \(|t|\leq 2^{-20}\). Eight closed subintervals extend this certificate to \(|t|\leq 2^{-17}\) with the same rounded-down margin. For the fixed control `I hated it.`, a single enclosure proves the negative margin exceeds 2.573 on \(|t|\leq 2^{-24}\).

## The exact-real claim

The model is `Facececersek/bedrock-sentiment-tiny` at commit `16175109a6e476cee0c388d2aac37429ecf964dd`. Safetensors binary32 values are interpreted as exact dyadic coefficients. Inputs are the listed token IDs, with absolute position IDs `0,…,n−1`, type ID zero, an all-ones attention mask, and eval-mode dropout. The embedding perturbation is applied before embedding LayerNorm, followed by all four block LayerNorms, two attention and GeLU feed-forward blocks, the `[CLS]` tanh pooler, and the classifier. Population variance uses the rational \(\epsilon=10^{-12}\). The attention head dimension is 64, so the score scale \(1/8\) is exact. The output obligation is the designated class logit minus the other logit, strictly positive for every point in the stated interval. [Fixed checkpoint](https://huggingface.co/Facececersek/bedrock-sentiment-tiny/commit/16175109a6e476cee0c388d2aac37429ecf964dd)

For zero-based positions 1 and 2, the `centered` profile adds \((t,-t)\) to embedding coordinates 0 and 1 of position 1 and \((-t,t)\) to the corresponding coordinates of position 2. The `shifted` profile also adds \(8t\) to all components of position 1 and \(-8t\) to all components of position 2. These additional shifts vanish under the exact embedding LayerNorm. Lean proves the centering identity, the LayerNorm invariance under adding a constant to a perturbation direction, and the scalar margin inference. The model arithmetic is checked by the Python replay. Three standard Lean axioms appear in the checked dependency list. [Lean statement](SharedPerturbation.lean) · [Axiom readback](lean-axioms.txt)

## Comparison on the same continuous domain

The one-cell methods start with the same weights, parameters, direction and margin. The `box` method gives the direction's coordinate intervals to the rest of the model. The `vertex` method also obtains the exact per-output weighted-average optimum over each outward-rounded independent score/value box before rounding the result to the grid. Its attention primitive uses the sorted threshold vertices. The `taylor` method transports one common first-order parameter through every operation, with an outward-rounded remainder. All comparisons use the fixed forward implementation here. Vertex-CROWN and conic solvers are additional published methods outside this experiment. [Vertex-Softmax, Theorems 3.1 and 3.2](https://arxiv.org/html/2605.10974v1#S3) · [Conic certification](https://arxiv.org/html/2611.00585v1)

| Case, `centered` | Radius | Coordinate box | Score-box vertex | Shared Taylor |
| --- | ---: | --- | --- | --- |
| Excellent movie. | \(0\) | \(>3.901\) | \(>3.901\) | \(>3.901\) |
| Excellent movie. | \(2^{-28}\) | Unknown, finite enclosure | Unknown, finite enclosure | \(>3.901\) |
| Excellent movie. | \(2^{-20}\) | Unknown, range cap | Unknown, range cap | \(>3.152\) |
| Excellent movie. | \(2^{-19}\) | Unknown, range cap | Unknown, range cap | Unknown, finite enclosure |
| I hated it. | \(2^{-28}\) | Unknown, finite enclosure | Unknown, finite enclosure | \(>2.576\) |
| I hated it. | \(2^{-24}\) | Unknown, magnitude cap | Unknown, magnitude cap | \(>2.573\) |
| I hated it. | \(2^{-20}\) | Unknown, range cap | Unknown, range cap | Unknown, finite enclosure |

All 14 paired Taylor rows have identical endpoints or the same reason for abstaining under the two profiles. The one-cell radius is specific to this checker and the tested points on the radius grid. A two-sided positive bound over each of eight rational cells covers the complete positive-case interval with radius \(2^{-17}\). The lower endpoint across the eight cells is `227155374235886180 / 72057594037927936`. A finite enclosure crossing zero or a resource cap earns the status `unknown`. [84-row certificate](certificate.json) · [Eight-cell certificate](split-certificate.json)

## Why the enclosures are sound

The grid has step \(2^{-56}\). Interval arithmetic rounds outward at each grid step. A NumPy integer matrix product is used when the product of the length and both operand maxima is below the checked bound for machine integers. Larger intermediate products use Python integers. For the bilinear and scalar nonlinear rules, every coordinate has coefficients \(c,a\) in rational intervals and remainder bounded by \(r\), so its value has form \(c+a u+e\) with \(|u|\leq1\) and \(|e|\leq r\). Products keep both the constant and signed linear terms. Their error terms are bounded with absolute products of the leftover factors. For a twice differentiable scalar primitive, the first-order rule uses \(f(c)\) and \(f'(c)a\), then adds a remainder at most

\[
  \sup|f'(c)|\,r+\tfrac12\sup_{x\in c+[-|a|-r,\,|a|+r]}|f''(x)|\,(|a|+r)^2.
\]

In attention, a dyadic pivot \(p\) can be subtracted from every value in a row before the common division. The exact computation uses

\[
    p+\frac{\sum_j e^{s_j}(v_j-p)}{\sum_j e^{s_j}}.
\]

Re-centering the numerator shrinks the variation of the contributions and gives one shared denominator per output component. Calls to `Decimal.exp` and `Decimal.sqrt` use correctly rounded Decimal results with adjacent outward neighbors. Square-root bounds on the rational grid itself use integer square roots. The normal CDF in the original GeLU is enclosed by directed Decimal arithmetic and its integrated alternating exponential series up to the first term below the stopping tolerance past the decreasing-term cutoff. At \(|x|\ge10\), it uses the Gaussian tail bound \(1-\Phi(x)\leq\phi(x)/x\) for positive \(x\), reflected for negative \(x\). The normalizing constant uses Machin's formula and two rational arctangent bounds. For GeLU curvature, \(f''(x)=(2-x^2)\phi(x)\) gives \(|f''(x)|<1\). [Exact arithmetic code](exact_bounds.py) · [Decimal reference](https://docs.python.org/3/library/decimal.html)

At a vertex of the score box, an attention value is a weighted mean. Its minimum over a box of independently bounded values uses each value's lower endpoint, because the weights are nonnegative. If a value coefficient is below the current mean, increasing its weight cannot increase the mean. The derivative in the weight has the sign of the value coefficient minus the current mean, so an optimum occurs among the threshold vertices defined after sorting the value coefficients. The verifier computes all these ratios with exact integers before the final outward step.

All checkpoint file digests and the architecture contract are checked before replay. A separate control enumerates the complete \(2^4\) corners in an example to test the threshold routine, checks 125 rational affine-product cases and a big-integer fallback case, and changes one claimed lower-endpoint unit to test rejection. The frozen PyTorch runtime read back the same two token sequences and the baseline logits were inside the point intervals. Its samples are auxiliary. The certified target is the exact-real checkpoint function, along the specified single shared embedding direction. Independent coordinates, text substitutions and implementation-level rounding need different or additional claims. [Controls](controls.json)

## Local cost

Three rotated-order runs in fresh Python 3.12.8 processes applied each method to the positive centered example at radius \(2^{-28}\). The Mac had eight CPUs and one-minute load averages 3.06 before and 3.17 after the check. Each method ran at one configured numerical thread.

| Method | Median evaluation seconds | Median absolute deviation | Peak process RSS range |
| --- | ---: | ---: | ---: |
| Coordinate box | 1.715 | 0.007 | 73.0–74.5 MiB |
| Score-box vertex | 1.759 | 0.024 | 69.6–72.6 MiB |
| Shared Taylor | 2.490 | 0.042 | 75.5–78.9 MiB |

Checkpoint hash and metadata setup took roughly 0.010 seconds per trial and is separate from the table. The 84-row certificate is 27,749 bytes and the eight-cell certificate is 2,311 bytes. The full eight-cell replay took 19.7 seconds locally. These are one-machine estimates with the exact replay code. [Raw times and RSS](timings.json) · [Eight-cell replay](split-replay.json)

## Relationship to prior work

Affine arithmetic and Taylor models already give rigorous correlated first-order propagation. Shi and coauthors already certify trained Transformer classifiers. Ataei analyzes attention-head score coupling and the second-order cost of composing operation-level relaxations. Rezazadeh and Davoodi identify the optimum of the score-box interface. Naughton's public exact-real Transformer work is precedent for independently replaying trained-model enclosures without PyTorch. This pilot reports a fixed small BERT example where the shared direction remains useful from embeddings through the final logits. [Affine arithmetic](https://doi.org/10.1023/B:NUMA.0000049462.70970.b6) · [Transformer robustness verification](https://arxiv.org/abs/2002.06622) · [Naughton exact-real checker](https://github.com/brian-naughton/certified-grokking)

## Reproduce

Use Python 3.12 with NumPy. Retrieve the four public files for the exact checkpoint revision and put them in a local directory together. Their SHA-256 values are validated independently by the checker. The included certificate files contain rational interval endpoints and claims. The checker computes the intervals again from the pinned checkpoint and validates exact equality of the supplied results. The split checker regenerates all cells from the rational outer domain and subdivision depth, so dropping or changing a cell is rejected.

```sh
python -B check.py /path/to/model --verify certificate.json
python -B split.py /path/to/model --verify split-certificate.json
python -B controls.py /path/to/model certificate.json
python -B benchmark.py /path/to/model > timings.json
```

For the optional floating-point control, install the pinned public repo sentiment-testing environment and pass `--repo-for-float-control /path/to/math`. From the math checkout at `64466c1e5d3bc6b9d5997f00244e57dc8492f707` run Lean 4.19.0 with Mathlib.

```sh
lake env lean -DwarningAsError=true /path/to/SharedPerturbation.lean
```

The retained model files are available from the public model provider. The artifact stores the checkpoint hashes, enclosures and test results. [Public model and license](https://huggingface.co/Facececersek/bedrock-sentiment-tiny/commit/16175109a6e476cee0c388d2aac37429ecf964dd)

# A certified quadratic minimum in a seeded attention head

English · [繁體中文](README.zh-TW.md) · [Paper PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](AttentionMinimum.lean) · [Exact results](results.json) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24736128)

Seed 18 of the coupled-attention generator has a unique interior global minimizer on $[-1,1]^2$. Its minimum is in $(0.557842260433,0.557842260435)$, and the minimizer is within Euclidean distance $10^{-8}$ of $(-0.560541950,0.310911553)$. On the whole square the output rises by at least $\|z-z_*\|_2^2/250$ above the minimum. At $(3/4,3/4)$ the same head has $F_{yy}<-1/50$.

The certificate uses rational interval derivatives in a small core, a point-and-gradient test for the minimum value, and a checked cover of the exterior. It also verifies the Taylor enclosure error $2Cr^2+\epsilon$ with $C=40$ and $\epsilon=10^{-8}$. Combining this with growth shows that rejected boxes at a fixed depth stay within a constant number of cell widths of the minimizer. This gives a logarithmic adaptive box-count upper bound above the rounding floor.

## Near-threshold experiment

Each threshold is $0.557842260433-2^{-j}$. The actual margin lies between $2^{-j}$ and $2^{-j}+2\times 10^{-12}$.

| $j$ | Adaptive box tests | Uniform leaves | Uniform outcome |
|---:|---:|---:|---|
| 4 | 9 | 8 | Verified |
| 8 | 43 | 64 | Verified |
| 12 | 89 | 256 | Verified |
| 14 | 133 | 2,048 | Verified |
| 16 | 159 | ≥8,192 | Lower bound |
| 20 | 219 | ≥131,072 | Lower bound |
| 24 | 279 | ≥2,097,152 | Lower bound |
| 26 | 299 | ≥8,388,608 | Lower bound |

Both methods use the same Taylor lower bound. The uniform checker proves the minimum resolution for the completed grids. At larger resolutions a failed cell excludes each earlier level, giving a lower bound even with a 4,096-leaf cap on full uniform checks. At $j=14$ both methods finish, with median wall times of 151 ms and 2,670 ms. The capped rows contain counts for the uniform checker and timings for its probes. The two-dimensional instance and its arithmetic precision delimit these results.

## Reproduce

~~~bash
topic=research/verification-representations/neural/coupled-attention/minimum
python3 -B "$topic/sweep.py" --repeats 4 --check "$topic/results.json" > /tmp/attention-minimum-replay.json
lake build AttentionMinimum
lake env lean -DwarningAsError=true research/ProofAudit.lean
~~~

The Python code uses standard-library fractions and the preceding attention verifier. The replay checks the numerical premises, cover leaves, and strict failed cells. Lean checks the calculus identities, Taylor and gradient lower bounds, Hessian row criterion, growth implication and subdivision inequalities. The recorded timing run used macOS 27.2.1 arm64 and Python 3.12.8. See the paper for the relation to classical interval branch-and-bound. [Du and Kearfott](https://interval.louisiana.edu/preprints/multcluster.pdf)

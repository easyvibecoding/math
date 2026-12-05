# Quantitative Dobrushin Bounds for the Craig Free Interpolation

English · [繁體中文](README.zh-TW.md) · [Paper PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](CraigDobrushin.lean) · [Arithmetic replay](verify_constants.py) · [Zenodo version DOI](https://doi.org/10.5281/zenodo.24855446)

The [onsite quartic follow-up](onsite/README.md) gives larger certified thresholds and exponential clustering for one density pair at each cell. The [geometric stability follow-up](geometry/README.md) extends the analysis to admissible gauge backgrounds and Berry curvature.

The free Wilson interpolation defines a nearest-neighbor Majorana Hamiltonian on the parent lattice. A sitewise unitary turns its pure-imaginary Hermitian coefficient into $H_s\oplus(-\bar H_s)$. The certified one-particle gap $g=0.4504$ and the spatial hopping bounds both carry over. [Craig, (179)–(180)](https://arxiv.org/html/2610.09093v1#A2) · [Free-gap certificate](../craig/free_gap.md)

We supply explicit constants for Theorem 4.9 of Becker, Singh, and Teufel. Take even self-adjoint $V$ with onsite and nearest-neighbor terms and set $u=|\lambda|\sup_x\sum_{Z\ni x}\|V(Z)\|$. Under the conditions below, the KMS state is unique at every positive temperature, and the unique ground state has a many-body GNS gap of at least $0.4$. For a defect supported in $S$, the shift in any local observable $O$ supported in $Y$ is at most $C_{\rm loc}\|O\|\sum_{y\in Y}e^{-b\sqrt{d(y,S)}}$. The defect is even and self-adjoint and has finite first support moment. [Quantum Dobrushin comparison, Hypothesis 4.6 and Corollary 4.11](https://arxiv.org/html/2611.27873v2)

| Mode count per site | Upper bound on $u$ | $b$ | $C_{\rm loc}$ |
| ---: | ---: | ---: | ---: |
| 324, one color copy | $2^{-1460}$ | $1/128000$ | $2^{380}$ |
| 4,860, full color | $2^{-1580}$ | $1/448000$ | $2^{400}$ |

The sufficient constants are conservative. At $s=1$ the quartic onsite interaction $\lambda n_1 n_2$ on two flat positive modes has the exact ground-state gap $\min(1,2+\lambda)$ for $\lambda>-2$. Section 4 gives a separate temperature-uniform two-point bound for quadratic defects of operator norm $q\le0.2252$, with exponential rate $\log(1+g/16)\approx0.02776$.

From the repository root, run the following checks:

~~~sh
python3 -B research/verification-representations/dobrushin/verify_constants.py
lake build CraigDobrushin
lake env lean -DwarningAsError=true research/ProofAudit.lean
~~~

Lean verifies the finite Majorana matrix identities and selected scalar bounds. The manuscript proves the infinite-volume comparison using the cited comparison and propagation theorems. Python checks the constant ledger and the Fock-space normalization for a two-mode complex hopping matrix.

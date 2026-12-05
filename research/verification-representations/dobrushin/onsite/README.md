# Exponential Clustering with One Onsite Quartic per Cell

English · [繁體中文](README.zh-TW.md) · [Paper PDF](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](OnsiteQuartic.lean) · [Zenodo version DOI](https://doi.org/10.5281/zenodo.24855436)

Assign two distinct complex orbitals $a,b$ in each parent cell of Craig's free interpolation, and add $\lambda_x n_{x,a}n_{x,b}$. The bounds below hold for the whole interval $s\in[0,1]$, at every positive temperature, and with either 324 or 4,860 complex orbitals per cell. They apply to finite periodic tori and their thermodynamic Gibbs limits.

| Maximum onsite coupling | Equal-time bound for two local densities at distance $D$ |
|---:|---:|
| $2\times10^{-5}$ | $148e^{-D/200}$ |
| $1.5\times10^{-5}$ | $67e^{-D/100}$ |
| $10^{-5}$ | $118e^{-D/50}$ |

Imaginary-time separation gives the additional factor $e^{-d_\beta(t)/100}$. For constant coupling the limit is unique among translation-invariant KMS states. In the middle row, the change of a density expectation at $x$ under a change of weak onsite coupling profile is bounded by $60000\sum_z|\lambda'_z-\lambda_z|e^{-d(x,z)/100}$, when both profiles obey the same coupling threshold. The finite-torus many-body ground-state gap is at least $1/100$ throughout these profiles.

The proof bounds the imaginary-time propagator in a weighted $L^2$ norm and only sums the two interacting orbitals at each integrated vertex. For the remaining determinant and the anchored expansion it uses the fermionic tree identity of De Roeck and Salmhofer. The constant-coupling uniqueness proof uses pressure differentiability and the Araki–Moriya variational principle. The scope of the larger thresholds is one pair per cell and, for the defect bound, two weak coupling profiles. [Free input](../../craig/free_gap.md) · [Tree–determinant formula](https://arxiv.org/html/1712.00977v2) · [Variational principle](https://arxiv.org/abs/math-ph/0211016)

From the repository root:

~~~sh
python3 -B research/verification-representations/dobrushin/onsite/verify_profiles.py
lake build OnsiteQuartic
lake env lean -DwarningAsError=true research/ProofAudit.lean
~~~

The Python replay checks exact constants and the small-order Prüfer counts. Lean checks the scalar profiles and a binomial bound. The analytic propagator, tree expansion, and thermodynamic arguments are in the manuscript.

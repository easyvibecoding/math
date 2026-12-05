# Locality and Geometric Stability of Weakly Interacting Craig Interpolations in Admissible Gauge Backgrounds

English · [繁體中文](README.zh-TW.md) · [Research paper PDF](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24855423) · [LaTeX](paper.tex) · [Lean 4](CraigGeometry.lean)

Normalized total-color densities turn the onsite interaction into an $SU(5)$ singlet. On globally admissible, possibly nonflat backgrounds, one certified row has $\sup_x|\lambda_x|\le 10^{-5}$, density covariance bounded by $124e^{-D/400-d_\beta(t)/200}$, and a finite-torus many-body gap at least $1/200$. The resulting spacetime estimate controls the Berry curvature of local gauge variations. All distances in this estimate are in parent steps at the chosen comparison. [Craig, Proposition 6.1 and Appendix B.3](https://arxiv.org/html/2610.09093v1#A2.SS3)

| Direction | Result |
|---|---|
| [1. Nonflat gauge backgrounds](gauge.md) | Gauge-invariant color-density interaction, explicit uniform bounds, and a compatible coarse–fine interaction hierarchy. |
| [2. Ground-line geometry](berry.md) | Exponential Berry locality and localized coupling sensitivity. A gapped homotopy preserves Chern numbers and can change curvature and loop holonomies. |
| [3. Interacting refinement current](measure-flow.md) | Exact coupling–refinement identity with endpoint and exact-form terms, plus an equivariant comparison of the interacting and free ground lines. |
| [4. Across refinement scales](scales.md) | For the compatible centered chiral-density model at a fixed coupling magnitude up to $2.5\times10^{-7}$, the bare comparison current is $O(h^4(1+\log(1/h))^8)$ and the fine curvature is $O(h^2(1+\log(1/h))^7)$. The current is absolutely summable in $C^0$ at fixed original volume. |
| [5. Active interaction channels](channels.md) | A nonlinear type-dependent tree certificate, an obstruction to testing only the linearization at the empty tree, and a coupling of $1/10$ certified within $10^{-5}$ of the identity-link coarse endpoint. |
| [6. Gap closure and strong coupling](phases.md) | Exact flat-endpoint crossings at $-30$ and $7.5$ under the two specified normalizations. Finite-torus crossings persist on an interval of interpolation values. |

The scale bound uses conjugate-color cancellation in the connected expansion, including at overlapping original-link supports. The summed current gives a unit $C^1$ gauge-equivariant section of the auxiliary relative ground line. A gapped two-mode cell example has a comparison current that grows as $h^{-4}$ when the color cancellation is absent. An interacting Weyl Grassmann measure, a continuum renormalization fixed point, and differentiated scale estimates require additional arguments.

From the repository root, run:

~~~sh
python3 -B research/verification-representations/dobrushin/geometry/gauge_verify.py
python3 -B research/verification-representations/dobrushin/geometry/berry_verify.py
python3 -B research/verification-representations/dobrushin/geometry/measure_verify.py
python3 -B research/verification-representations/dobrushin/geometry/scales_verify.py
python3 -B research/verification-representations/dobrushin/geometry/channels_verify.py
python3 -B research/verification-representations/dobrushin/geometry/phase_verify.py
lake build CraigGeometry
lake env lean -DwarningAsError=true research/ProofAudit.lean
~~~

The scripts replay scalar bounds and finite examples. Lean verifies the monotone fixed-point argument, the two-channel inequalities, the scale summability under the eventual norm bounds, and the finite and infinite Ward sums under the stated levelwise identity. The analytic proofs of the norm bounds and Ward identity are in the manuscript and technical notes.

The Python replays use the standard library. The commands use the same tools on Ubuntu 24.04, macOS, and Ubuntu on WSL 2. This draft was replayed on Apple arm64 with Python 3.12.8 and 3.15.2, Lean 4.19.0, and XeTeX from TeX Live 2026.

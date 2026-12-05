# Verifying through Smaller Representations

English · [完整繁體中文研究摘要](README.zh-TW.md) · [Research report PDF](report.pdf) · [LaTeX source](report.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24855452)

For periodic circuits, a single verified Green column gives certified selected voltages after a few bond changes. Related certificates retain the central block in Craig's free spectrum and shared inputs in neural thresholds. The rank-two phase study shows when configurations that work on individual cycles can be combined.

| Study | Outcome | Replay and evidence |
|---|---|---|
| Craig's free interpolation | Certified $0.4504<g_*<0.45272$, using two-sided inertia and a complete interval box cover. | [Inertia and certified replay](craig/free_gap.md) |
| Craig's comparison gap | At least $0.225$ when the plaquette defect is at most $1.12\times10^{-8}$, with $L=19$. This is a sufficient bound for the comparison operator, not a certificate for the measure. | [Geometry, localization and exact arithmetic](craig/comparison.md) |
| Craig’s gap as Dobrushin input | A sitewise Majorana conversion gives explicit temperature-uniform weak-coupling and defect-locality bounds. | [Dobrushin note and replay](dobrushin/README.md) |
| Weakly interacting Craig refinement | Gauge-invariant density interactions have exponential Berry locality. For the specified centered interaction the bare refinement current converges at a fixed weak coupling. | [Geometric stability and replay](dobrushin/geometry/README.md) |
| Neural activation thresholds | Exact reductions for shared-logit attention and several sigmoid or softmax comparisons, with rational envelopes for bounded general softmax. | [Exact results, six benchmarks and expansion failure](neural/README.md) |
| Rank-two PSD phases | Three terminal paths can be jointly rank three even though every individual cycle realizes in rank two. A shared terminal certificate detects that obstruction. | [Examples, algorithm and Lean](phases/README.md) |
| Periodic circuits | A translated Green-column check and a sparse residual certify selected solves. The benchmark finds both a speedup at low rank and a reversal at high rank. | [Grounded bounds, tests and raw data](fourier/README.md) |

From the repository root, `lake build VerificationBounds ActivationCertificates RankTwoTheta GroundedResidual` checks the Lean components. `lake env lean -DwarningAsError=true research/ProofAudit.lean` checks the axiom allowlist for the entire research build. The theorem prover checks specific component statements, not the C++ and Python executables, benchmark results, or every claim in the manuscript.

The [full synthesis](README.zh-TW.md) separates proved results, computer-assisted certificates, numerical observations, and open questions for each study.

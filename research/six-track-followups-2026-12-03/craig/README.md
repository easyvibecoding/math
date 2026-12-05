# A common complex coupling radius for Craig scale derivatives

English · [繁體中文](README.zh-TW.md) · [Zenodo version DOI](https://doi.org/10.5281/zenodo.24766940)

[Working note](note.pdf) · [TeX](note.tex) · [Lean 4](CouplingTube.lean) ·
[Exact evidence](evidence.json)

Under the preceding fixed-original-torus comparator and patch
assumptions, every sufficiently fine level admits the tabulated complex
radii along bounded coupling-profile directions. Every fixed coupling
derivative preserves the fine-level bounds \(O(h_n^4L_n^8)\) for the
comparison current and \(O(h_n^2L_n^7)\) for the sampled curvature, where
\(h_n=3^{-n}\) and \(L_n=1+\log(1/h_n)\). The full matched centered
chiral-density comparison sum is holomorphic on a common disk whose
radius can be smaller because of the finitely many earlier levels.
[Inherited scale estimates](../../verification-representations/dobrushin/geometry/scales.md) ·
[Mixed tree profiles](../../six-track-screening-2026-12-03/craig-scale/README.md)

| Spatial and imaginary-time rates | Real profile cap | Fine-level complex shift radius | Total tree ratio bound |
| --- | ---: | ---: | ---: |
| \(1/200\) | \(3.55\times10^{-7}\) | \(10^{-16}\) | 0.9990735752783565 |
| \(1/1000\) | \(5\times10^{-7}\) | \(10^{-15}\) | 0.999837001982394 |

## What permits the derivative

Absorb the real centered quadratic coefficient and freeze that
Hermitian reference. A complex profile shift of sup norm at most
\(r\) contributes a new quadratic insertion of incoming norm at most
\(2r/30\). The copied density has a unit row and column sum over its
81 children. Keeping the same radial-patch budget gives the total
ratio
\[
 q \le 243\alpha_4(\lambda_*+r)+\frac{\alpha_2}{5}r+q_{\mathrm{patch}}<1.
\]
The additional coefficients obey the same finite support and geometric
count as their earlier counterparts. The real color trace identities
extend by holomorphic uniqueness and the uniform finite-temperature
bounds pass to the real ground coefficients by normal families. The
fine-level radius controls Cauchy differentiation of the tail. A
positive one-particle gap gives each of the finitely many remaining
levels a local holomorphic ground-state branch by its Riesz projection.
In a finite list of normalized profile directions \(a^j\), these
arguments give mixed derivative bounds by Cauchy's formula on a
polydisk inside the applicable ball \(\sum_j|z_j|<r\).

The real comparison gap \(9/40\), radial reconstruction and fixed-volume
support estimates, patched reference gap margin, color cancellation and
weighted covariance/determinant bounds are inherited hypotheses.
Craig gives all-order *original-link* derivative estimates for the free
projector current. Here the differentiated variable is the weak
coupling profile of the auxiliary many-body line with fixed background.
Original-link derivative bounds for this interacting scale sum, a
volume-uniform locality norm, and a physical interacting measure still
need separate arguments.
[Craig, Proposition 7.1 and Appendix C.5](https://arxiv.org/html/2610.09093v1) ·
[De Roeck–Salmhofer, Theorems 2 and 6](https://arxiv.org/html/1712.00977v2)

## What a shrinking radius can miss

The series with terms \(9^{-n}\sin(27^n z)\), \(n\ge1\), converges
uniformly on the real axis. At real samples \(x_n=27^{-n}\),
the difference quotient of the sum is at least
\((17/24)3^n\). Each term has the same order of complex bound
on its own radius-\(27^{-n}\) disk. The sum is nevertheless
nondifferentiable at zero. This explains why a real scale envelope
alone does not carry coupling derivatives.

## Replay

From the math repository root with the pinned Lean 4 and mathlib:

~~~sh
topic=research/six-track-followups-2026-12-03/craig
python3 -B "$topic/check.py" --check "$topic/evidence.json"
lake env lean -DwarningAsError=true "$topic/CouplingTube.lean"
~~~

The exact Python evidence also checks the copied quadratic row
arithmetic and the counterexample's rational tail. Lean checks both
profile inequalities, real gap slack, the all-order single-disk
Cauchy estimate, and absolute summability of derivatives under the
common disk envelope. The written proof establishes the interacting
tube under the listed premises.

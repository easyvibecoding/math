# Conditional weak-coupling scale audit

English · [繁體中文](README.zh-TW.md)

The existing centered, endpoint-matched chiral interaction admits a
larger sufficient coupling in its fixed-original-torus scale argument.
At the existing spatial and imaginary-time rates \(m=\rho=1/200\),
the mixed tree budget accommodates
\(\sup_{n,x}|\lambda_{n,x}|\le3.55\times10^{-7}\).
At the weaker rates \(m=\rho=1/1000\), a separate row accommodates
\(5\times10^{-7}\). These are sufficient rows for the same
conditional \(C^0\) argument, using different analytic patch radii.
They rely on its operator and geometric hypotheses. A physical
gap-closure threshold remains a separate problem.

## Inputs and their scope

| Input | Scope used here |
| --- | --- |
| Free symbol gap | The archived symbol check uses identity links. The gauge-background calculation takes the separate common one-particle lower gap \(9/40\) for its real comparators, with a gap margin in the identity-link reference. |
| Weak interaction | The centered quartic is the specified \(SU(5)\) chiral-density polynomial with \(D=30\) orbitals in each chiral sector. The two endpoint families are the fine onsite terms and the copied coarse terms. Couplings are real and independent of the link variables. |
| Gauge hypotheses | Keep the original, globally reconstructed comparison backgrounds and the common smooth interior required by the scale proof. Keep its radial-patch estimates, exact color trace identity, and relative comparison coordinates. |
| Uniformity | The one-particle and activity constants are independent of the finite torus size and positive inverse temperature \(\beta\). The geometric scale sum is controlled at fixed original torus. |

Craig's Proposition 6.1 and Appendix B.3 supply the admissible
comparison framework. The same paper proves the stronger differentiated
locality theorem for its free projector current, including the sums over
varied original links in (40) and (244). The interacting \(C^0\) route
in the local scale note has a different target. The broader Dobrushin
thresholds use approximate Majorana annihilator families and Schur
norms. Here the threshold comes from the marked tree–determinant
expansion for a specified density family.
[Craig, Proposition 6.1 and §C.5](https://arxiv.org/html/2610.09093v1) ·
[Becker–Singh–Teufel, Hypothesis 4.6](https://arxiv.org/html/2611.27873v2) ·
[De Roeck–Salmhofer, Theorems 3 and 6](https://arxiv.org/html/1712.00977v2) ·
[Local gauge estimate](../../verification-representations/dobrushin/geometry/gauge.md) ·
[Existing scale argument](../../verification-representations/dobrushin/geometry/scales.md)

## Separate the quadratic and quartic tree costs

Use the established covariance bounds and marked-edge convention from
the scale argument. Consider a contribution with \(p\) internal
vertices and external monomials with \(k_A,k_B\) slots. Write \(b_i=1\)
at a quadratic internal vertex and \(b_i=3\) at a quartic vertex. A
vertex with fewer available slots can be bounded by this convention.
After the incoming contraction, a vertex of degree \(d_i\) has at most
\((b_i)_{d_i-1}\) choices of distinct slots.

In a Prüfer word of length \(p\), a label occurs \(d_i-1\) times. For
fixed internal types, sum over trees and divide by the expansion's
\(p!\). The two roots contribute \(k_A k_B\), leaving
\[
k_A k_B[x^p](1+x)^{k_A+k_B-2+\sum_i b_i}.
\]
To see the coefficient, divide the falling factorial of each label by
its repetition factorial from the multinomial word count. This
produces its binomial factor. The marked external edge still uses the
pointwise covariance bound. All internal incoming edges use their own
weighted integrated cost.

For \(x=1/2\), the nonnegative coefficients bound the order-\(p\)
term by \(k_Ak_B(3/2)^{k_A+k_B-2}\) times a product. Each quadratic
vertex contributes \(2(3/2)^1=3\); each quartic contributes
\(2(3/2)^3=27/4\). After summing the type choices independently over
the internal labels, the geometric ratio is
\[
q=q_4+q_2,\qquad
q_4=(27/4)\bar\alpha_4(4\lambda_*)9,\qquad
q_2=3\bar\alpha_2 w_2 .
\]
Here \(w_2\) is the weighted incoming-slot coefficient norm of the
quadratic **patch insertion** in the geometry's notation. The
color-identity centered quadratic term is already absorbed in the
Hermitian free reference. The factor 9 accounts for the fine-child
active orbitals, and the copied family is included with the original
convex weights. The argument uses the same determinant bound on the
unmatched slots. It refines the previously shared \(27/4\) factor for
these quadratic vertices.

## Exact rows

Set \(g=2249/10000\) after absorption. The one-particle shift is at
most \(2\lambda_*/D\), since the fine and copied families are controlled
separately and combined convexly. The two rows satisfy
\(9/40-2\lambda_*/D>g\).

For a tilt \(\kappa\), use the rational majorant
\[
\delta(\kappa)=4\left(\kappa+\frac{\kappa^2}{2(1-\kappa/3)}\right)
\ge4(e^\kappa-1)
\]
in the range used below. This follows from \((j+2)!\ge2\cdot3^j\).
With \(v=\kappa-m>0\), the local covariance estimates give the
following sufficient arithmetic upper bounds.
\[
\begin{aligned}
\bar\alpha_4^2&\ \ge\
\frac{27g}{4D(g-\rho-\delta(\kappa_4))^3}(v_4^{-1}+v_4)^4,\\
\bar\alpha_2&\ \ge\
\frac{2\cdot4860}{g-\rho-2\delta(\kappa_2)}
\left(\frac{2+v_2}{v_2}\right)^4 .
\end{aligned}
\]
The first uses \(\coth(v)\le v^{-1}+v\) in the active-channel \(L^2\)
bound. The second uses \(e^v\ge1+v\) in the full-orbital summed kernel.
The denominators must be positive.
[Active and full-orbital kernel estimates](../../verification-representations/dobrushin/geometry/gauge.md#uniform-one-particle-estimates) ·
[Full-orbital scale estimate](../../verification-representations/dobrushin/geometry/scales.md)

| \(m=\rho\) | \(\lambda_*\) cap | \(\kappa_4\) | \(\bar\alpha_4\) | \(\kappa_2\) | \(\bar\alpha_2\) | \(q_4\) at cap | \(q_2\) budget | \(q\) bound |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(1/200\) | \(3.55\cdot10^{-7}\) | \(41/1250\) | \(11455\) | \(227/10000\) | \(45400000000000\) | \(0.988165575\) | \(0.010\) | \(0.998165575\) |
| \(1/1000\) | \(5\cdot10^{-7}\) | \(317/10000\) | \(8158\) | \(111/5000\) | \(18200000000000\) | \(0.991197\) | \(0.005\) | \(0.996197\) |

The corresponding caps on \(w_2\) are \(1/13620000000000000\) and
\(1/10920000000000000\). This norm bound is a condition on the
complex-deformed patch terms. The admissibility tolerance is inherited
from the original comparison.
On \(|u|\le c_0/[h_n^2(R+1)]\), the old radial argument bounds it by
a uniform constant times \(c_0\) for sufficiently small \(c_0\).
One may shrink \(c_0\) to meet either cap. This keeps a disk
containing \(u=1\) for all sufficiently fine levels at
\(R=O(1+\log(1/h_n))\). The numerical value of \(c_0\) still depends
on the geometric transport estimates.

Under these hypotheses the same coefficient cancellations and
concentration of connected terms apply. The current terms retain the
\(O(h_n^4(1+\log(1/h_n))^8)\) scale bound, and the fine curvature
terms retain \(O(h_n^2(1+\log(1/h_n))^7)\). Only the constants and
the starting level for the patch argument change. The near-unit
ratios can greatly increase geometric prefactors. The table gives
no numerical bound on those full prefactors.

## Scale tail and limiting order

For \(h_n=3^{-n}\), use \(\log 3<2\) to dominate either normalized
scale envelope by \(a_n=(2n+1)^\ell/3^{pn}\). For any \(N\ge12\),
the ratios \(a_{n+1}/a_n\) decrease for \(n\ge N\). They are below
\(1/4\) at \(n=12\) for both \((p,\ell)=(4,8)\) and \((2,7)\).
Thus \(\sum_{n\ge N}a_n\le(4/3)a_N\). A bound on the physical tail
still requires the corresponding implicit constant and the first
level where its analytic estimate applies.

The connected bounds are uniform in \(\beta\). In the existing route
one first takes the zero-temperature limit on a finite torus and
at each fixed level, then sums the level estimates at fixed original
volume. A thermodynamic limit requires compatible admissible
approximants and locality control at the relevant scales.
Differentiated link uniformity, an interacting Weyl Grassmann
measure, and a continuum RG fixed point remain separate questions.

## Replay

From the repository root, with Python 3.10 or later and the pinned
Lean 4/mathlib installation:

~~~sh
topic=research/six-track-screening-2026-12-03/craig-scale
python3 -B "$topic/check.py"
lake env lean -DwarningAsError=true "$topic/CraigScaleBounds.lean"
~~~

Python uses exact rational arithmetic for the two rows and tail
ratios. It independently enumerates 62 small mixed-degree Prüfer
cases, including all quadratic and all quartic cases. Lean verifies
the two rational profiles, including their absorbed gap and strict
tree-budget inequalities. The general tree bound is proved above.

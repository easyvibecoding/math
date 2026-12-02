# Lower-gap proof for the free comparison

The proof below converts certified corner signs into a strict uniform lower bound for the free interpolation. It uses the site-sum convention of Craig's Appendix B and the \(324\times324\) symbol without the color identity factor. All coordinates used for the boxes are coarse momenta \(p\), measured in radians. [Craig, Appendix B.1–B.2 and equations (172)–(185)](https://arxiv.org/html/2610.09093v1#A2)

## Reduction to two-sided inertia at the corners

Write \(V(z)=\sum_{\mu=1}^5 z_\mu\Gamma_\mu\) with \(\Gamma_5=\gamma_5\). For a fine momentum \(k_j=(p+2\pi j)/3\) modulo \(2\pi\), let \(V(u_j)=(1-s)H(k_j)+s\gamma_5\). The index \(j=0\) denotes the block \(k_0=p/3\) on \([-\pi,\pi]^4\). Write \(u=u_0\), \(V(c)=H(p)-\gamma_5\), \(K=|c|^2\), and \(W_j=|\omega_j|^2\) for the squared inclusion amplitudes from (178). Let \(w=W_0\). The block columns of \(I\) are \(\omega_j\operatorname{Id}_4\), so the full free comparison from (179) and (181) is \(L_s+sIV(c)I^\dagger\), where \(L_s=\bigoplus_j V(u_j)\).

Fix \(q\in(0,1/2)\) and put \(\ell=1-s\). In each fine block, \(d_\mu=1-\cos k_{j,\mu}\) and
\[
\Delta_j=|u_j|^2
 =\ell^2\left(1+2\sum_{\mu<\nu}d_\mu d_\nu\right)
   +2\ell s\left(\sum_\mu d_\mu-1\right)+s^2.
\]
This expression is coordinatewise nondecreasing in the \(d_\mu\). Every \(j\ne0\) has at least one fine coordinate with \(|k_{j,\mu}|\ge\pi/3\) in its representative in \([-\pi,\pi]\). For that coordinate \(d_\mu\ge1/2\). Setting it to \(1/2\) and the others to zero gives
\[
\Delta_j\ge \ell^2-\ell s+s^2 \ge 1/4.
\]
Thus all 80 noncentral denominators \(\Delta_j-q^2\) are positive. Both shifts \(V(u_j)\mp q\operatorname{Id}\) contribute two negative and two positive eigenvalues in each of these blocks. By the Clifford relations, at the positive test value the projected noncentral resolvent is \(a\operatorname{Id}+V(b)\), where
\[
 a=q\sum_{j\ne0}\frac{W_j}{\Delta_j-q^2},\qquad
 b=\sum_{j\ne0}\frac{W_j u_j}{\Delta_j-q^2}.
\]
At the negative test value \(a\) changes sign and \(b\) stays fixed.

For \(s>0\) and \(K>0\) augment \(L_s-q\operatorname{Id}\) by adding one four-spinor block, with off-diagonal blocks \(I,I^\dagger\) and bottom-right block \(-V(c)/(sK)\). Schur congruence in the last block gives the full comparison minus \(q\operatorname{Id}\) together with a block of negative inertia two. Schur congruence in the noncentral blocks instead leaves the \(8\times8\) Hermitian matrix
\[
 E_+(q)=
 \begin{pmatrix}
    V(u)-q\operatorname{Id}&\sqrt{w}\operatorname{Id}\\
    \sqrt{w}\operatorname{Id}&-a\operatorname{Id}-V(v)
 \end{pmatrix},\qquad v=b+c/(sK).
\]
On the chosen fundamental domain each central cosine is at least \(1/2\), so the central inclusion coefficient equals \(\sqrt w\). The noncentral blocks supply 160 negative eigenvalues. The negative eigenvalue count of the full comparison minus \(q\operatorname{Id}\) is consequently \(158+n_-(E_+(q))\).

Let \(r=|u|^2-q^2\). For \(r\ne0\), the Schur complement in the first block of \(E_+(q)\) is \(-(a+wq/r)\operatorname{Id}-V(v+wu/r)\). Its squared vector norm minus squared scalar part is \(F/(rs^2K)\), where
\[
 F=r[1+2s\,b\cdot c+s^2K(|b|^2-a^2)]
   +2sw\,u\cdot c+2s^2wK(b\cdot u-aq)+s^2w^2K .
\]
To verify the identity, expand \(r\bigl(|v+wu/r|^2-(a+wq/r)^2\bigr)\) and use \(|u|^2-q^2=r\) before multiplying by \(s^2K\). The Clifford determinant formula \(\det(x\operatorname{Id}+V(y))=(x^2-|y|^2)^2\) then gives \(\det E_+(q)=(F/(s^2K))^2\). This last identity extends to \(r=0\) by continuity in \(q\). The denominators entering \(a,b\) remain positive there.

- With \(F>0\) and \(r>0\), the first block has two negative eigenvalues and the Schur complement has two negative eigenvalues. The same counts hold when \(q\) is replaced by \(-q\).
- With \(F>0\) and \(r<0\), the Schur complement is definite. If \(ar+wq>0\), then its scalar part at \(+q\) is positive, since it equals \(-(ar+wq)/r\). The negative count is four in the first block and zero in the Schur complement. At \(-q\), \(a\) and \(q\) both change sign. The first block has zero negative eigenvalues and the Schur complement has four.
- With \(F>0\) and \(r=0\), the determinant identity gives invertibility at both shifts. For nearby smaller positive test values \(q'\) one has \(r(q')>0\) and \(F(q')>0\). Invertibility at \(q\) and continuity preserve inertia from that case.

The two exceptional cases omitted from the augmentation have direct checks. For \(s=0\) the full free gap is at least one by (177). If \(K=0\), every \(p_\mu\) equals \(0\) or \(\pm\pi\) and exactly one has absolute value \(\pi\). The coarse correction vanishes and every fine block, including \(k_0\), has a \(d_\mu\ge1/2\). The full gap is then at least \(1/2\).

It follows that each node passing
\[
 F>10^{-4},\qquad r>10^{-8}\ \ \text{or}\ \ ar+wq>10^{-5}
\]
has strictly more than \(q\) for the least absolute eigenvalue. In the augmented case the shifted matrices at both \(+q\) and \(-q\) are invertible and each has 162 negative eigenvalues, so the interval \([-q,q]\) has no eigenvalues. Covering a node whose central block is singular is essential. At \(p=0,s=1/2\) the diagonal part has \(u=0\). The full central block is \(-\gamma_5\) because \(W_0=1\), so inversion of that diagonal block would discard a regular case of the full problem.

## Uniform bound inside a box

Use the fixed centered-child basis of Appendix B.1 so that \(I\) is constant. For a direction \(\mu\), the fine shift \(T_\mu(p)\) has a seam partial shift multiplied by \(e^{ip_\mu}\). Internal child steps have constant coefficients. The coarse shift in Fourier coordinates is \(e^{ip_\mu}\operatorname{Id}\). Let \(P^\pm_\mu=(1\pm\gamma_\mu)/2\). Equation (172) can be written \(\gamma_5(3\operatorname{Id}-\sum_\mu V_\mu)\), with the paired hop \(V_\mu=P^-_\mu T_\mu+P^+_\mu T_\mu^\dagger\). The two projections act on orthogonal spin subspaces and commute with the shifts. Each paired hop has norm one. Differentiation once or twice with respect to \(p_\mu\) leaves only the seam partial shifts and gives norm at most one. The lifted coarse endpoint has the same bounds because the inclusion is constant and isometric. Convexity in \(s\) therefore gives first and second partial \(p_\mu\)-derivative bounds of one for the full comparison \(A(p,s)=\widehat H_s(p)\).

Write \(P=II^\dagger\) and \(Q=\operatorname{Id}-P\). The lifted coarse endpoint is \(\gamma_5(3\operatorname{Id}-I\sum_\mu V_\mu^{\rm c}I^\dagger-2Q)\). Comparing endpoints term by term gives \(\|\partial_s A\|\le 2+4+4=10\). One also has \(\|\partial_s A\|\le8\). The matrix \(I\sum_\mu V_\mu^{\rm c}I^\dagger+2Q\) is block diagonal on \(P\oplus Q\), with norms at most four and two in its two blocks. Its norm is therefore at most four, and \(\|\sum_\mu V_\mu^{\rm f}\|\le4\).

Let the box have four coarse-momentum edge lengths \(h\) and \(s\)-edge length \(k\). Denote by \(\widetilde A\) the multilinear average of its 32 corner matrices with the usual product weights at an interior point. A one-coordinate interpolation error has norm at most \(t(h-t)/2\) for distance \(t\) from the left edge, by the one-dimensional linear interpolation remainder and the second derivative bound. The \(s\) coordinate is exactly affine. Averaging in other coordinates is norm nonincreasing, so telescoping through the four momentum coordinates gives
\[
\|A-\widetilde A\|\le4h^2/8=h^2/2.
\]

For a fixed unit spinor \(\psi\), regard the multilinear weights as independent Bernoulli choices of the box endpoints. Let \(X=A_{\rm corner}\psi\). The Hilbert-space variance identity gives \(\|\widetilde A\psi\|^2=\mathbb E\|X\|^2-\mathbb E\|X-\mathbb EX\|^2\). Revealing the five Bernoulli choices successively expresses the variance as the sum of the squared norms of five orthogonal martingale differences. Jensen's inequality bounds the contribution for a coordinate by its conditional endpoint variance averaged over the other choices. Such a variance is at most one quarter of the squared endpoint difference. The derivative bounds thus give
\[
 \mathbb E\|X-\mathbb EX\|^2
 \le (4h^2+(10k)^2)/4=h^2+25k^2.
\]
The endpoint comparison bound of eight improves this to \(h^2+16k^2\). If every corner has gap at least \(q\), then \(\mathbb E\|X\|^2\ge q^2\) for every \(\psi\). The triangle inequality and the interpolation error now give
\[
 \sigma_{\min}(A)
 \ge\sqrt{q^2-h^2-25k^2}-h^2/2 .
\]

On layer \(j=0,1,2\) of the prescribed certificate, \(h=\pi/(24\cdot2^j)\), \(k=1/(64\cdot2^j)\) and \(q\) is respectively \(0.484,0.459,0.4524\). Replacing \(\pi\) with \(22/7\) gives \(\bar h\) and leaves a strictly positive exact rational margin in
\[
q^2-(0.4502+\bar h^2/2)^2-\bar h^2-25k^2.
\]
The positive margins verify the strict bound once the box coverage and corner signs have been certified. With the derivative bound of eight, the same corners also suffice for \(0.4504\), as shown by the second column.

| Layer | Margin for \(0.4502\) with \(25k^2\) | Margin for \(0.4504\) with \(16k^2\) |
|---:|---:|---:|
| 0 | \(164961544691/311169600000000\) | \(197892180491/77792400000000\) |
| 1 | \(157631107507/622339200000000\) | \(773725787231/1244678400000000\) |
| 2 | \(989042596043/19914854400000000\) | \(26519840803/3982970880000000\) |

Coordinate reflections and permutations preserve absolute spectra. The symmetry laws in Appendix B.1 conjugate the interpolation by unitary spin and child transformations with an overall sign under an odd orientation change. Reflection therefore reduces coverage to \([0,\pi]^4\). Coordinate permutations allow keeping one box for each orbit under permutations of the four equal-length momentum intervals. Bisecting every coordinate of the failed representatives and retaining one child per permutation orbit still covers all unresolved points up to this symmetry.

The quantitative conclusion depends on an outward-rounded or exact verification of the corner inequalities and on an exhaustive subdivision. The original paper proves qualitative positivity of the free gap. The interacting comparison and the construction of the measure each use further arguments. [Craig, Appendix B.2–B.3](https://arxiv.org/html/2610.09093v1#A2)

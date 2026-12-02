# Quantitative comparison bounds for Craig B.3

For the reconstructed \(SU(5)\) links of Craig v1, the local comparison error in (197) is at most \(659232\,\varepsilon(L+1)\) for \(\varepsilon\le10^{-6}\). If the free-symbol bound (180) is \(g_*\ge0.4502\), width \(L=19\) and original plaquette defect \(\varepsilon\le1.12\times10^{-8}\) imply \(\|H_{n,s}v\|\ge0.225\|v\|\), uniformly in refinement and \(s\). The proof retains the output from every hop of a supported vector. The plaquette condition applies to the reconstruction and filling neighborhood of Appendix A.5 and B.3. On a finite torus the cover estimate transfers using (205)–(206), including the prescribed fermion signs. [Craig v1, Appendix B.3](https://arxiv.org/html/2610.09093v1#A2.SS3)

The numerical implication is conditional on the free lower certificate. By themselves, the local geometry and window identities control the interacting comparison operator. The admissibility thresholds for other parts of the measure construction have their own conditions, including endpoint gaps, coefficient extensions, and the chosen inner cutoff. [Craig v1, Appendices B.4 and C.1](https://arxiv.org/html/2610.09093v1#A2.SS4)

## Local geometry

Use the reconstruction and the original plaquette operator norm in Appendix A, at unit original spacing. The constants below depend on spatial derivatives with the original links held fixed. Define \(\alpha=108\varepsilon\) and \(\eta=109\varepsilon\).

**Short transports.** Every active vertex, together with any anchors being compared at a point, belongs to an integer box with side at most three, by (138) and (143). Choose a reference path from a fixed vertex of the box to each vertex, taking all the steps of one axis at a time. Use the \(SU(5)\) product on that path to align the auxiliary copies of \(\mathbb C^5\). In these coordinates the reference path through the anchor has matrix \(1\). Any coordinate-order path of (144) differs from it by a closed walk with three axis-monotone legs. The total number \(n_\mu\) of steps of the closed walk on axis \(\mu\) is at most six, since for three integers \(a,b,c\) with range at most three,
\[
|a-b|+|b-c|+|c-a|=2(\max(a,b,c)-\min(a,b,c)).
\]
Stable-sort the walk by axis using either one fixed axis order or its reverse. The two inversion counts add to \(\sum_{\mu<\nu}n_\mu n_\nu\le216\), so one ordering takes at most 108 swaps. Each swap stays in the box because the order of the steps within an axis is preserved. Each swap changes the unitary transport product by at most \(\varepsilon\). After sorting, the walk backtracks along each axis. Every path entering \(M_{ij}\) is therefore within \(\alpha\) of \(1\) in the aligned coordinates. This uses the identity of the full \(SU(5)\) matrices along a backtrack. [Craig v1, Appendix A.2, (138)–(145)](https://arxiv.org/html/2610.09093v1#A1.SS2)

To bound the polar and determinant steps, write \(M=\overline{U}\) for the average of the unitary path matrices. Averaging \((U-M)^*(U-M)\) gives \(1-M^*M\), and the same average centered at \(1\) shows \(0\le1-M^*M\le\alpha^2 1\). The polar unitary \(V\) satisfies \(\|V-M\|\le\alpha^2\). For any matrix \(E\) of norm at most \(\alpha\le108\times10^{-6}\), the determinant expansion gives
\[
|\det(1+E)-1-\operatorname{tr}E|\le
\sum_{k=2}^5 {5\choose k}\alpha^k \le 11\alpha^2.
\]
Each path matrix has determinant one. Applying this expansion to the paths and to their average gives \(|\det M-1|\le22\alpha^2\). Thus \(|\det V-1|\le44\alpha^2\). In the disk \(|z-1|<1/2\), \(|\arg z|\le2|z-1|\). The correcting fifth root in (144) changes \(V\) by at most \(18\alpha^2\). The resulting short transporter satisfies \(\|u_{ij}-1\|\le\alpha+19\alpha^2\le\eta\). These bounds keep every normalizer on its chosen branch.

**Copy weights.** Let \(\kappa_0=b*b*b\). On \(|t|\le1/2\) it equals \(3/4-t^2\), and for \(1/2\le|t|\le3/2\) it equals \((3/2-|t|)^2/2\). Thus \((\kappa'_0)^2/(4\kappa_0)\le1/2\) wherever positive, with zero used where \(\kappa_0=0\). For the positive, normalized smoothing kernel \(\beta\), weighted Cauchy–Schwarz gives
\[
\frac{((\beta*\kappa_0)')^2}{4(\beta*\kappa_0)}
\le\beta*\frac{(\kappa_0')^2}{4\kappa_0}.
\]
At most three shifts contribute to the bound inside the convolution for almost every argument. Summing translates, then using the tensor normalization of (140), gives \(\sum_i(\partial_\mu\phi_i)^2\le3/2\).

**Curvature.** In one aligned box write \(W=(\phi_i1_5)_i\), \(Q=WW^*\), and \(a=5/4\). Reference path products are fixed as the spatial point varies in a neighborhood. Then \(\|\partial_\mu W\|\le a\) and \(W^*\partial_\mu W=0\). In the splitting by \(Q\), its derivative is off-diagonal of norm at most \(a\). For \(K\) from (146), each block of \(E=K-Q\) is the product of two weights times a defect of norm at most \(\eta\). Applying Cauchy–Schwarz to the block sums gives \(\|E\|\le\eta\) and \(\|\partial_\mu E\|\le2a\eta\).

On the radius-\(1/2\) contour in (148), the resolvent \(R\) of \(K\) has norm at most \(2.1\), the resolvent \(R_Q\) of \(Q\) has norm at most \(2\), and \(\|R-R_Q\|\le4.2\eta\). Integrating gives \(\|\Pi-Q\|\le2.1\eta\). Subtract the integrands \(R(\partial_\mu K)R\) and \(R_Q(\partial_\mu Q)R_Q\) and include the contour factor \(1/2\). The defect-derivative term costs at most \(4.41a\eta\), and the two resolvent-difference terms cost at most \(8.61a\eta\). This gives \(\|\partial_\mu\Pi-\partial_\mu Q\|\le14a\eta\).

The curvature of the projected connection is \(\Pi[\partial_\mu\Pi,\partial_\nu\Pi]\Pi\). The same expression for \(Q\) vanishes, since in \(W\) the connection matrix \(W^*dW\) is zero. Replacement of the two outer projections costs at most \(8.4 a^2\eta\). Replacing the two derivatives costs at most \(28(2+14\eta)a^2\eta\). Their sum is bounded by \(105\eta\). The trace subtraction in (151) induces trace subtraction on curvature because the trace of a commutator vanishes. On an anti-Hermitian \(5\times5\) matrix, subtraction of the mean eigenvalue enlarges the operator norm by at most \(8/5\): each centered eigenvalue has a coefficient \(4/5\) on itself and coefficients \(-1/5\) on four others. Each curvature component of \(\nabla^0\) therefore has norm at most \(168\eta\). [Craig v1, Appendix A.2, (146)–(154)](https://arxiv.org/html/2610.09093v1#A1.SS2)

**Original-scale edge consistency.** Fix an original axis edge \(i\to j\). Its whole segment, all active vertices along it, and both anchors fit the same side-three box, so the reference paths can use \(i\) as their common vertex. Choose the reference path to \(j\) along this edge. The original matrix then equals \(1\) in the aligned coordinates. At each spatial point the \(W_i\) of (146) is within \(\eta\) of \(W\), and \(\Pi W_i\) is within \(3.1\eta\) of \(W\). The singular values of \(\Pi W_i\) differ from one by at most \(3.1\eta\), so the orthonormalized \(w_i\) of (149) is within \(6.2\eta\) of \(W\). This also holds for \(w_j\) wherever that chart is active. Thus the overlap unitary \(w_i^*w_j\) differs from identity by at most \(12.4\eta\), and its determinant differs by at most \(62\eta\). Taking the weighted average in (150) preserves this last bound. The argument estimate gives \(\|C_i-W\|\le(6.2+2(62)/5)\eta\le31\eta\) for each required corrected frame. All these comparisons hold in the same auxiliary coordinates.

Along the segment, \(T_\Pi\) generated by \([\Pi',\Pi]\) transports the projected connection, and \(T_Q\) generated by \([Q',Q]\) transports \(W(i)\) to \(W(y)\). Both generators are anti-Hermitian. The generator difference has norm at most \((28+4.2)a\eta\), hence integration over the length-one segment gives \(\|T_\Pi-T_Q\|\le41\eta\). In the continuous frame \(C_i\) along the segment put \(B(y)=C_i(y)^*T_\Pi(y,i)C_i(i)\). Then \(\|B(y)-1\|\le103\eta\), and \(\det B(y)\) stays within \(515\eta<1/2\) of one. Since \(\bigwedge^5 C_i=\sigma\), the determinant-corrected transport in this frame is \(B(y)\exp[-\frac15\operatorname{Log}\det B(y)]\). The root starts at one and is continuous on the full segment. It costs at most \(206\eta\), and conversion to \(C_j(j)\) costs at most \(62\eta\). The orientation used in (155) is the reverse transport and preserves the norm difference. This proves \(\|F_1U-U\|\le371\eta\) in (156). [Craig v1, Appendices A.3–A.4, (155)–(156) and (162)](https://arxiv.org/html/2610.09093v1#A1.SS3)

**Radial comparison.** For a width \(L\) window, every input parent has coordinate distance at most \(h(L-1)\) from the center and every output parent at most \(hL\). All coarse edges and the three-segment fine paths (195) fit within coordinate radius \(h(L+1)\). The radial identity (166) with three nonzero transverse contributions gives
\[
\|A_\mu^{\rm rad}\|\le \tfrac32 h(L+1)\,168\eta .
\]
A coarse path has one-norm length \(h\). A fine path has one-norm length at most \(4h/3+h/3+4h/3=3h\). Integrate with unitary propagators to obtain fundamental link errors bounded by \(252\eta h^2(L+1)\) and \(756\eta h^2(L+1)\), respectively. For \(n=0\), adding the original-scale consistency bound still gives coarse error at most \(623\eta (L+1)\). Unitary changes at the endpoints preserve all these defect estimates. The copied radial change commutes with \(I\), as in (194)–(197). [Craig v1, Appendices A.4 and B.3, (166), (194)–(197)](https://arxiv.org/html/2610.09093v1#A2.SS3)

## Pairing Wilson hops

From (172), the two oriented hops on axis \(\mu\) use \(P_{\mu,\pm}=(1\pm\gamma_\mu)/2\), followed by \(-\gamma_5\). The projectors act on complementary input spaces, and the output spaces obtained after \(-\gamma_5\) remain orthogonal. The shifts, their color coefficients, the within-block boundary cuts, and the inclusion \(I\) commute with spin projection. The represented color error is at most twice the fundamental error, by the antisymmetric-square tensor-product estimate and the conjugate fundamental in \(R\). For each endpoint, each paired axis therefore costs at most \(2(756\eta(L+1))\|v\|\), summing the squared norms of the spin components first. Summing the four axes and taking the convex combination of the two endpoints gives (197) with \(4\cdot2\cdot756\cdot109=659232\). The onsite mass and \(\gamma_5(1-II^*)\) cancel in the comparison error. [Craig v1, (172)–(173), (179), and (197)](https://arxiv.org/html/2610.09093v1#A2.SS3)

## Triangular windows and squared localization

Let \(A_{\mu,\pm}\) be the oriented *off-parent* hops of \(H=H_{n,s}\), let \(A_\mu=A_{\mu,+}+A_{\mu,-}\), and put \(B=\sum_\mu A_\mu\). Within-parent hops commute with the parent window. The spin-projector argument, now applied to the actual hopping coefficients rather than their errors, gives \(\|A_\mu v\|^2\le\|v\|^2\) and \(\|B\|\le4\). For the first inequality, apply contraction on each input spin sector and then sum over the parent shifts, which preserve the site sum, before using orthogonality. Fine boundary cuts and the embedded coarse hop remain contractions on that sector under convex combination.

For each output parent \(m\), view the window difference \(\chi_b(m\pm\hat\mu)-\chi_b(m)\) as a vector over window centers \(b\). It has squared norm \(d=6/(2L^2+1)\) from (200)–(201). For distinct axes the two differences have inner product
\[
c^2-2c+1=d^2/4,\qquad c=1-d/2,
\]
because the overlap of adjacent shifts in one coordinate is \(c\) and the products factor by coordinates. Same-axis opposite signs have orthogonal output spin sectors, so their window covariance contributes zero. The covariance calculation gives the identity
\[
\sum_b\|[H,\chi_b]v\|^2=
(d-d^2/4)\sum_\mu\|A_\mu v\|^2+(d^2/4)\|Bv\|^2.
\]
The resulting norm bound is \(2\sqrt{d+3d^2/4}\,\|v\|\). At \(s=1\) with free links, a constant copied coarse spinor on expanding boxes saturates the covariance bound in the interior. The fraction of sites in the boundary layer tends to zero.

For the stronger estimate, \(\sum_b\chi_b[H,\chi_b]=-(d/2)B\). This follows because \(\sum_b\chi_b(m)\chi_b(m')\) is one for the same parent and \(c\) for neighbor parents. Expanding the squared localized norms and using the commutator identity completes the square:
\[
\sum_b\|H\chi_bv\|^2
=\|Hv-(d/2)Bv\|^2+(d-d^2/4)\sum_\mu\|A_\mu v\|^2.
\]
Write \(a_L=g_0-C_{\rm loc}\varepsilon(L+1)>0\), where \(g_0\le g_*\), and \(e=\|Hv\|/\|v\|\) for a nonzero \(v\). The lower bound on each localized piece and the last identity give
\[
a_L^2\le (e+2d)^2+4d-d^2.
\]
The right side is strictly increasing for \(e\ge0\). To certify \(e\ge0.225\), compare \(a_L^2\) to its value at \(e=0.225\). This proves a stronger implication with the original windows before any change to the geometry. [Craig v1, (198)–(203)](https://arxiv.org/html/2610.09093v1#A2.SS3)

## Exact replay and scope

Run from the repository root using Python 3.9 or later.

```sh
python3 research/verification-representations/craig/comparison_verify.py
```

The script uses fractions throughout. It checks the short-walk step count, the scalar inequalities in the geometric derivation, the triangular window overlaps, and the final squared comparisons. The matrix and norm identities are derived above. The benchmark is independent of lattice volume and does not estimate the computational cost of constructing the measure.

| Local coefficient \(C_{\rm loc}\) | Window \(L\) | Plaquette defect \(\varepsilon\) | Localization proof | Comparison gap |
| ---: | ---: | ---: | --- | ---: |
| \(288000000\) | 31 | \(1.2\cdot10^{-11}\) | Improved commutator and triangle inequality | \(0.225\) |
| \(288000000\) | 19 | \(2.56\cdot10^{-11}\) | Squared identity | \(0.225\) |
| \(659232\) | 19 | \(1.12\cdot10^{-8}\) | Refined geometry and squared identity | \(0.225\) |

All rows use \(g_0=0.4502\). The first two rows follow from the refined local geometry since it supplies a smaller coefficient than the inherited \(288000000\). At the first row's fixed width, the original loss \(8\sqrt{3}/31\) in (202) exceeds \(0.4502-0.225\) even at zero comparison error. This is a failure of that particular certificate with \(L=31\). The stronger commutator and squared identities retain the same operator and the same windows. The larger allowed deviation in the third row follows from the new inequalities. It is a sufficient threshold with no optimality claim.

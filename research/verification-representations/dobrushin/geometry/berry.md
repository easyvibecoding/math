# Many-body Berry curvature of a weakly interacting Craig comparison

## Statement

Use a finite periodic Craig comparison lattice at one refinement step. Let the real-space one-body matrix be \(H_{n,s}(U)\), with its comparison parent-block graph and its certified nonzero spectral gap on the background under consideration. Use the finite CAR Fock Hamiltonian
\[
 \mathbb H_\lambda(U)=d\Gamma(H_{n,s}(U))+\sum_x\lambda_x V_x,\qquad
 V_x=(N_{x,a}/d_a)(N_{x,b}/d_b),
\]
where \(N_{x,a},N_{x,b}\) are color-total number operators on two fixed orthogonal child–spin slots of a single parent block, with respective color dimensions \(d_a,d_b\). A constant change of basis within each block can put the chosen slots among its coordinate orbitals. The choice \(d_a=d_b=1\) recovers the original one-pair theorem at identity background. For the \(SU(5)\)-covariant extension take invariant color subspaces, for example all 15 colors in each slot. In the numerical transported chart of Craig §6 these \(V_x\) have constant coefficients and are invariant under the ancestor color action.

Suppose the weighted covariance has fixed-endpoint bound \(K\), space rate \(m>0\), and imaginary-time rate \(\rho>0\). Let \(\alpha\) be the incoming \(\ell^1\) space-time covariance bound over the active mode union, with the extra factor \(1/\min(d_a,d_b)\) included for the normalized color-total interaction. The factor arises because the incoming orbital fixes its group, and the finitely many choices of its partner in the other group have total weight \(1/d_a\) or \(1/d_b\). Integrate one spatially anchored propagator for each internal vertex. Put \(b=27\alpha/4\) and \(q=b\max(\|\lambda\|_\infty,\|\lambda'\|_\infty)<1\). These are the constants of the two-root quartic estimate in the [onsite paper](../onsite/paper.tex), with the same proof for the gauge-background propagator. Keep the thermodynamic or refinement supremum of these constants if that is the regime under study.

For an observable \(A=\sum_j w_j M_j\) in a fixed normal-ordered basis, write
\[
 \mathcal B(A)=\sum_{\deg M_j=k_j>0}|w_j|\,k_j(3/2)^{k_j-1}.
\]
With \(J_X=D_\eta\mathbb H_\lambda\) and \(J_Y=D_\zeta\mathbb H_\lambda\) supported on parent sets \(X,Y\), the projector-commutator part of the real ground-line curvature obeys
\[
 \left| \mathcal F_\lambda^{\mathrm{proj}}(\eta,\zeta)\right|
 \le
 \frac{2K\,\mathcal B(J_X)\mathcal B(J_Y)}{\rho^2(1-q)}
 e^{-m d(X,Y)}. \tag{B1}
\]
In the flat numerical chart \(D_\eta=\partial_\eta\), this is the Berry curvature. When the currents are the same for both profiles, define \(S=\{x:\lambda_x\ne\lambda'_x\}\). Then
\[
 \left|\mathcal F_{\lambda'}^{\mathrm{proj}}(\eta,\zeta)
       -\mathcal F_{\lambda}^{\mathrm{proj}}(\eta,\zeta)\right|
 \le
 \frac{2Kb\,\mathcal B(J_X)\mathcal B(J_Y)}{\rho^2(1-q)^2}
 \|\lambda'-\lambda\|_\infty
 e^{-m\max\{d(X,Y),\,d(S,X\cup Y)\}}. \tag{B2}
\]
The identically equal profiles have zero difference. A sum of local current terms can be handled by summing (B1) or (B2) over pairs of terms with their respective \(\mathcal B\) norms and supports. This gives a volume-uniform bound for local sampled-link insertions. For original-link insertions the derivative has a uniform bound per hopping coefficient, while the number of affected parent blocks can increase under refinement.

## Imaginary-time representation and interaction response

Let \(\Omega\) be the normalized simple ground state, \(E_0\) its energy, \(\Pi=|\Omega\rangle\langle\Omega|\), and \(Q=1-\Pi\). The gap-continuation argument applies with the positive time rate \(\rho\) from the quartic estimate. Thus the ground level is simple and the finite-volume many-body gap is at least \(\rho\) throughout the weak profiles in question. For \(R=Q(\mathbb H_\lambda-E_0)^{-1}Q\) where the inverse is on the complementary subspace, differentiation gives \(Q D_\eta\Omega=-R J_X\Omega\). In the convention \(i\operatorname{Tr}\Pi[D_\eta\Pi,D_\zeta\Pi]\), the two alternating terms are a complex number and its conjugate. The result is
\[
 \begin{split}
 \mathcal F_\lambda^{\mathrm{proj}}(\eta,\zeta)
 &=-2\operatorname{Im}\langle\Omega,J_X R^2 J_Y\Omega\rangle\\
 &=-2\operatorname{Im}\int_0^\infty t\,
    \langle\Omega,J_X e^{-t(\mathbb H_\lambda-E_0)} QJ_Y\Omega\rangle\,dt.
 \end{split}\tag{B3}
\]
The integrand without \(t\) is the connected ground-state Euclidean correlation with the first current at imaginary time \(t\). The resolvent identity follows from \(\int_0^\infty t e^{-tE}dt=E^{-2}\) for \(E>0\). The same sign convention and the squared spectral denominator occur in [Kolodrubetz, Sels, Mehta and Polkovnikov, (217)–(220), (235)](https://arxiv.org/pdf/1602.01062#page=44).

Apply the finite-temperature tree bound at fixed \(t>0\) and let \(\beta\to\infty\) in finite volume. The gap and simple ground level identify the limit and \(d_\beta(t)\to t\). This yields \(K \mathcal B(J_X)\mathcal B(J_Y)e^{-m d(X,Y)-\rho t}/(1-q)\). Integrate in (B3) to obtain (B1).

For (B2), consider a tree with \(p\ge1\) integrated interaction vertices. The difference of the products of the \(p\) coupling coefficients is a telescoping sum of \(p\) terms, each with one marked insertion in \(S\) and bounded by \(\max(\|\lambda\|_\infty,\|\lambda'\|_\infty)^{p-1}\|\lambda-\lambda'\|_\infty\). The determinant bound and tree factor are uniform in the profiles. Every tree edge was bounded with weight \(\exp[m d+\rho d_\beta]\), including the one path edge used pointwise. The total spatial length dominates \(d(X,Y)\) by the path between the external roots. It also dominates \(d(S,X\cup Y)\) by the path from the marked insertion to the first external root it reaches. The external current may have several support points. The path to the first external root has no jump within an external monomial. Thus retain the exponential with the maximum of the two distances as well as the time weight from the root-to-root path. Summing \(p b^p \max(\|\lambda\|_\infty,\|\lambda'\|_\infty)^{p-1}\) gives \(b/(1-q)^2\). The \(p=0\) term cancels. Take the zero-temperature limit and integrate \(t e^{-\rho t}\) in (B3).

For interactions whose coefficients depend on \(U\), the two profiles can have different currents. Split their difference into the same-current comparison in (B2) and the ordinary bilinear comparison from (B1). For fixed support sets, the latter is bounded by the (B1) prefactor with \(\mathcal B(J_X)\mathcal B(J_Y)\) replaced by
\[
 \mathcal B(J_X'-J_X)\mathcal B(J_Y')
 +\mathcal B(J_X)\mathcal B(J_Y'-J_Y).
\]
The time evolution and determinant expansion in this argument use the standard connected quartic tree identity of [De Roeck and Salmhofer, Theorem 6, (42)–(46)](https://arxiv.org/html/1712.00977v2).

## Craig currents and numerical examples

For an elementary variation of a sampled link in a numerical transported chart, \(\delta U_e=\eta_e U_e\), with \(\eta_e\in\mathfrak{su}(5)\), the representation derivative has norm at most \(2\|\eta_e\|\) in \(\mathbf{10}\oplus\bar{\mathbf5}\). This follows by differentiating the tensor square on \(\mathbf{10}\) and the conjugate fundamental on \(\bar{\mathbf5}\). The Wilson term on the link is a contraction in the spin directions. For a coarse link the copying isometry preserves that norm bound. The resulting Hermitian hopping response is a sum of an oriented block and its adjoint, supported on at most the two neighboring comparison parent blocks. If \(r\) is the number of complex modes per parent block, Cauchy–Schwarz for entries gives
\[
 \mathcal B(d\Gamma(T_e))
  \le 6r^{3/2}\,\|E_e\|
  \le 12r^{3/2}\,\|\eta_e\|,
\]
where \(T_e=E_e+E_e^\dagger\) and \(E_e\) is the oriented term. This includes an internal seam with both ends in one block. The normal-order factor for a quadratic coefficient is \(2(3/2)=3\). The bound concerns one elementary term and is uniform in volume and refinement. \(\lambda_x V_x\) contributes no current in the numerical transported chart for the constant-coefficient color-total density interaction above.

For an original-link variation, use all induced derivatives of sampled links, including the endpoint-frame changes. Craig Proposition 6.1 and (169)–(170) give a fixed support enlargement in original units and bounded derivatives at every fixed order. The numerical copying matrix is constant in this chart by (65)–(66). Each induced hopping current has the finite support described above. One fixed original link can influence a number of parent blocks of order \(h_n^{-4}\). Equations (B1)–(B2), applied termwise, therefore control fixed separated original-link sets with an original-distance estimate of the form
\[
 O(h_n^{-8})e^{-m (D_0-2R_0)/h_n}
\]
when their original separation \(D_0>2R_0\) exceeds the sum of the reconstruction support radii, after absorbing fixed lattice offsets into the constant. At fixed positive separation the bound is \(O(h_n^k)\) for every \(k\). The estimate for nearby or overlapping original supports still needs a separate short-range cancellation. [Craig §6.2–6.3, Proposition 6.1, Appendix A.5, and the representation estimate in Appendix B.3](https://arxiv.org/html/2610.09093v1)

For the already certified uncolored middle row at identity background, \(\alpha=8200,\ K=5/4,\ m=\rho=1/100,\ \|\lambda\|_\infty\le3/200000\). The prefactor in (B1) before the two \(\mathcal B\) norms is \(100000000/679<147276\).

For the [nonflat middle row](gauge.md) with \(g=9/40\), \(m=\rho=1/200\), \(\kappa=1/30\), the effective incoming constant for all 15 colors is \(\alpha\le16300\) and \(K\le5/4\). At \(\|\lambda\|_\infty,\|\lambda'\|_\infty\le8\times10^{-6}\), the geometric ratio is \(q=4401/5000\). This gives (B1) prefactor below \(834725\) and (B2) prefactor below \(7.67\times10^{11}\), before the local \(\mathcal B\) norms. The exact arithmetic is in [berry_verify.py](berry_verify.py). The underlying gap input is the [finite-volume admissible comparison bound](../../craig/comparison.md). The result concerns the second-quantized auxiliary Hamiltonian on that background.

## Sign, gauge frames, and Chern numbers

At \(\lambda=0\), the ground line of \(d\Gamma(H_{n,s}(U))\) is the determinant of the **negative** one-body band. Its curvature is \(i\operatorname{Tr}P_-[dP_-,dP_-]\) by the induced exterior-power connection. Since \(P_-=1-P_+\), cyclicity gives the negative of \(i\operatorname{Tr}P_+[dP_+,dP_+]\). Craig uses the positive band of \(H_{n,s}\) in (70) even though the associated chiral projection is named \(\widehat P_-\). To match his sign use \(d\Gamma(-H_{n,s})+\sum_x\lambda_xV_x\), or take the dual ground line. The static and spacetime upper bounds here apply unchanged in either choice, since sign reversal preserves the free gap and the weighted hop estimates. [Craig §3.1, §6.3, (70), and §8.3](https://arxiv.org/html/2610.09093v1)

In the numerical transported chart a **fixed** original-lattice gauge transformation acts by a fixed matrix at each ancestor block. Its induced Fock unitary conjugates currents and spectral projections, and the traced curvature is equivariant as a form on field space. In a parameter-dependent frame, ordinary differentiation alone adds the frame term \(i\langle\Omega,V^\dagger dV\,\Omega\rangle\) to the Berry connection under \(\Omega\mapsto V\Omega\). If a background unitary connection \(\nabla=d+A\) is supplied, the full induced ground-line curvature is
\[
 i\operatorname{Tr}(\Pi F_{\nabla})+
 i\operatorname{Tr}\Pi[D_\eta\Pi,D_\zeta\Pi].
\]
Here \(D_\eta\) is the induced covariant derivative on operators, and \(F_\nabla\) is evaluated on \(\eta,\zeta\). Formula (B3) controls the second term with \(J_\eta=D_\eta\mathbb H\). The first term is a separate expectation. In a moving coordinate representation of a flat connection the first term vanishes. A physically chosen mixed connection can contribute this term. Craig’s cylinder formulas (105)–(111) include the relative determinant correction, so the flat-chart estimate alone gives no bound on the whole relative cylinder transport. [Craig §8.1, §9 and (158)](https://arxiv.org/html/2610.09093v1)

The curvature need not be horizontal on the space of gauge fields. For a fixed gauge generator \(G\) on Fock space, an infinitesimal gauge direction has \(D_\omega\Pi=[G,\Pi]\) in the corresponding equivariant flat chart. The identity
\[
 \mathcal F(\eta,\omega)
 = i\operatorname{Tr}\Pi[D_\eta\Pi,[G,\Pi]]
 = i\operatorname{Tr}(G D_\eta\Pi)
 = i\partial_\eta\langle G\rangle
\]
follows from the off-diagonal form of a projector derivative. This is the interacting analogue of the projector algebra behind Craig (93). The local charge expectation on the right is now an interacting observable. [Craig §8.2, (92)–(94)](https://arxiv.org/html/2610.09093v1)

On a smooth compact parameter two-cycle in the gap domain the occupied ground line is a smooth family along the coupling homotopy. Set \(\Xi_\lambda(\eta)=\mathcal F(\partial_\lambda,\eta)\) for a homogeneous coupling \(\lambda\). In a flat chart, \(d\mathcal F=0\) on the joint space of couplings and link fields gives
\[
 \partial_\lambda\mathcal F_\lambda=d_U\Xi_\lambda,\qquad
 \mathcal F_\lambda-\mathcal F_0
   =d_U\int_0^\lambda\Xi_t\,dt .
\]
This proves preservation of the first Chern integral. The construction also preserves the equivariant line-bundle class because Kato transport in the coupling direction commutes with the fixed gauge action. For a local \(\eta\), the mixed insertion \(\partial_\lambda\mathbb H=\sum_x V_x\) is estimated termwise by (B1):
\[
 |\Xi_\lambda(\eta)|\le
 \frac{2K}{\rho^2(1-q)}\mathcal B(J_\eta)\frac{27}{2}
 \sum_x e^{-m d(x,\operatorname{supp}J_\eta)} .
\]
The sum is spatially finite uniformly in volume for a fixed local current support. The pointwise curvature and holonomy may still vary. This result uses the fixed parent-cell metric and finite-refinement line bundles. It does not provide the contact-scale powers or identify the interacting line with a Grassmann integral measure. Related interacting Hall results already studied curvature and its topological stability on flux tori. The quantitative input here is the Craig comparison, its admissible gap, and the explicit local current estimates. [Hastings–Michalakis](https://arxiv.org/abs/1306.1258) · [Bachmann–Bols–De Roeck–Fraas](https://arxiv.org/abs/1707.06491) · [Giuliani–Mastropietro–Porta](https://arxiv.org/abs/1511.04047)

## Local counterexample to pointwise curvature invariance

One cell with three color-singlet orbitals already shows why the fixed Chern class is weaker than equality of local curvature. On orbitals \(a,c\) take
\[
 H(x,y)=\begin{pmatrix}3&x-iy\\x+iy&-3\end{pmatrix}
\]
and give a spectator orbital \(b\) energy \(-2\). Add \(\lambda n_a n_b\) with \(|\lambda|<1\). At \(x=y=0\) the simple ground fills \(c,b\). Direct Fock energies give a gap of at least \(2\). The currents for \(x,y\) are the two Pauli off-diagonal directions and excite only the particle-hole move \(c\to a\), with energy \(6+\lambda\). In the convention (B3),
\[
 \mathcal F_\lambda(x,y)\big|_{(0,0)}=\frac{2}{(6+\lambda)^2}.
\]
Thus a genuine quartic perturbation modifies local curvature while the gap stays open. The model tests the sign and the insufficiency of a gap-only argument for pointwise cancellation. It is a finite auxiliary example, so its result imposes no nonvanishing claim about Craig’s specific family.

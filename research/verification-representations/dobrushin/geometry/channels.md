# A type-dependent certificate for the onsite expansion

This note treats direction 5. It gives an explicit type-dependent majorant for the fermionic tree expansion and two ways to replay strict improvement. The first is a two-orbital example. The second uses the flat site complement of the actual Craig free endpoint.

## The rooted tree majorant

Let a field type specify its creation or annihilation sign and its orbital label. The type set is finite. For types \(a,b\), take \(C_{ab}\) to bound a one-period, spacetime-weighted sum of the absolute free contraction over the site and time of type \(b\), uniformly in the fixed type-\(a\) endpoint. Take the maximum of row and column versions when forming the bound. Set \(C_{ab}=0\) for equal signs. Take \(K_{ab}\) to be the corresponding spacetime-weighted pointwise bound with both endpoints specified. The weight is \(e^{m d(x,y)+\rho d_\beta(t-t')}\), with periodic spatial or infinite-lattice distance and circular time distance as appropriate.

Expand the onsite interaction in fixed normal-ordered monomials. Monomial \(j\) has labeled slots with types \(t_{j,1},\ldots,t_{j,k_j}\); let \(w_j\ge0\) bound its absolute coefficient at every site. Define the nonnegative polynomial

\[
\Phi_a(F)=\sum_jw_j\sum_{\ell=1}^{k_j}
C_{a,t_{j,\ell}}\prod_{r\ne\ell}F_{t_{j,r}} .
\]

An empty slot costs 1. To attach a subtree to a slot of type \(a\), choose the next vertex and its incoming slot \(\ell\), integrate that edge, and reserve the other slots for its outgoing subtrees. This gives \(F=\mathbf1+\Phi(F)\). More precisely, \(F\) is the monotone sum of rooted trees of bounded depth as the depth tends to infinity. In De Roeck–Salmhofer's tree–determinant identity, assigning incident labeled edges to distinct CAR slots cancels the unused-slot factorials, and the \(1/p!\) cancels the labeling of the \(p\) internal vertices of a rooted slot tree. Ordered slots make the rooted tree rigid. The determinant of unassigned slots has modulus at most 1 using the Gram-replica construction and Schatten Hölder. The normalizations and finite-volume justification are as in the [single-pair proof](../onsite/paper.pdf). [Tree–determinant identity, Theorem 6](https://arxiv.org/html/1712.00977v2) · [Unit determinant bound](https://arxiv.org/abs/1705.11149)

**Supersolution certificate.** If \(R\ge\mathbf1\) and
\[
R>\mathbf1+\Phi(R)
\]
componentwise, the finite-depth iterates stay in \([\mathbf1,R]\) and converge to the minimal fixed point \(F\) there. Nonnegativity and the finite strict slack also bound the tree sums after increasing all \(w_j\) by a factor \(1+\delta\) for some explicit \(\delta>0\). Thus the resulting finite-volume connected expansion is absolutely convergent on the closed coefficient region in question. As usual one identifies the Taylor expansion near zero coupling with the Gibbs functional and continues along the real segment to the prescribed interaction. When the free estimates are uniform in volume and temperature, so is this conclusion. Standard nonnegative tree systems use the same supersolution mechanism. [Drmota, *Combinatorics and Asymptotics on Trees*](https://cubo.ufro.cl/index.php/cubo/article/view/1642?articlesBySimilarityPage=19)

For two fixed external insertions \(A,B\), root at \(A\), mark the vertex \(B\) and replace its incoming edge by the pointwise bound \(K_{ab}\). Its generating polynomial \(\Psi^B_a(F)\) is defined by the same slot formula, using the absolute coefficients of \(B\) and \(K\) in place of \(w_j,C\). All other internal vertices are integrated. The derivative of the optional-branch series with respect to an extra coefficient \(u\) of \(\Psi^B\) at \(u=0\), denoted \(Y\), obeys
\[
Y=\Psi^B(F)+D\Phi(F)Y .
\]
The positive tree sum is the minimal solution. It is finite because the strict slack also admits a small positive \(u\). More explicitly, a weight vector \(v>0\) such that \(D\Phi(R)v\le qv\), \(q<1\), proves \(Y\le \|\Psi^B(R)/v\|_\infty v/(1-q)\). Summing over the external slots of \(A\) gives a bound by the weighted root derivative
\[
e^{-m d(X,Y)-\rho d_\beta(t)}
\sum_{A\text{ monomials }j}|a_j|
\sum_\ell Y_{t_{j,\ell}}\prod_{r\ne\ell}F_{t_{j,r}} .
\]
The exponential is obtained along the unique \(A\)-to-\(B\) path by the triangle inequalities. An integrated marked vertex can instead use \(C\). This proves the same mechanism for localized linear response.

The relevant spectral radius is the radius of the Jacobian on the **controlled branch**. In fact, if \(F\) is the minimal fixed point and \(R\) a strict barrier, the nonnegative polynomial expansion gives
\[
D\Phi(F)(R-F)\ \le\ \Phi(R)-\Phi(F)\ <\ R-F .
\]
Hence \(r(D\Phi(F))<1\) in the weighted sup norm with weights \(R-F>0\). For a check computable entirely from rational upper bounds, one can certify the stronger inequality at \(R\) rather than first computing \(F\).

## Why a spectral-radius test at the empty tree fails

Take one type, \(\Phi(F)=F^3/5\). The linearization at \(F=1\) is \(3/5<1\), while there is no solution \(F\ge1\) to \(F=1+F^3/5\). Indeed \((F-1)/F^3\le4/27<1/5\). The first bound follows from
\[
4F^3-27F+27=(F-3/2)^2(4F+12)\ge0 .
\]
Thus a candidate test \(r(M_\lambda)<1\) requires control of the branched subtrees used to define \(M_\lambda\). The linearization at the empty tree alone gives a false sufficiency test for convergence of this positive majorant.

## A strict two-orbital improvement

Consider a free onsite model with orbital energies \(11/10\) and \(10001/10\). At time rate \(\rho=1/10\), the only nonzero contractions are within a given orbital, and their one-period integrals are at most \(1\) and \(1/1000\). This follows by bounding the positive-energy kernel by \(e^{-Et}\) and the circular time weight by \(e^{\rho t}\). For \(\lambda=3/4\) and \(V=n_a n_b\), use one branch variable per orbital, identifying the two signs in the majorant. Then
\[
\Phi_a(x,y)=\tfrac34xy^2,\qquad
\Phi_b(x,y)=\tfrac{3}{4000}yx^2 .
\]
The rational barrier \((5,103/100)\) is strict, and the weights \((1,1/50)\) give a Jacobian weighted row maximum below \(24/25\) at the barrier. By contrast, the largest-row scalar certificate \(t<4/27\) uses \(t=3/4\). The comparison is between two sufficient tree estimates. The onsite example is solvable directly, so it also distinguishes convergence of an absolute majorant from a true phase boundary.

## Active-channel behavior near the Craig coarse endpoint

Here \(U=I\). Choose two orthogonal site modes \(a,b\) in the \(+1\) eigenspace of \(\gamma_5\) in the flat complement of the coarse copy. At \(s=1\), each is an onsite eigenmode of \(H_1\) of energy 1, so its active propagator has one nonzero site and orbital. For the entire interval \(1-10^{-5}\le s\le1\) this fact gives the following uniform certificate for the chosen onsite interaction \(V_x=n_{x,a}n_{x,b}\):
\[
\lambda_*\le\tfrac1{10},\qquad
|\langle n_{x,i}(t);n_{y,j}\rangle|\le
91e^{-d(x,y)/100-d_\beta(t)/100}\quad(i,j\in\{a,b\}).
\]
This applies to finite tori with side at least 3 and their periodic thermodynamic limits. The other modes, including the remaining color copies if present, enter only through the one-particle operator norm.

For replay, let \(\epsilon=1-s,\ \rho=m=1/100,\ \kappa=3/40\), and let \(W=e^{\kappa f}\) for a site-distance function. The endpoint norm bound gives \(\|H_s-H_1\|\le14\epsilon\). Wilson hop pairing gives \(\|WH_sW^{-1}-H_s\|\le4(e^\kappa-1)\le12/37\); hence \(\|WH_sW^{-1}-H_1\|<13/40\). Because \(H_1\) has gap 1, the weighted convolution inverse used in the [onsite proof](../onsite/paper.pdf) has
\[
\|G_{WH_sW^{-1}}\|_{1,\rho}
\le \frac{2}{1-\rho-2(13/40)}=\frac{100}{17}.
\]
The conjugated difference \(W(H_s-H_1)W^{-1}\) has norm at most \(\epsilon[14+8(e^\kappa-1)]<15\epsilon\). The corresponding propagator difference is a convolution of the new full kernel, this difference operator, and the endpoint kernel. For a column in one of the two active modes the final factor is the scalar energy-1 propagator with integral at most \(100/99\). Spatial Cauchy–Schwarz bounds the active type sum of the difference by
\[
\sqrt2\,\coth(\kappa-m)^2
\frac{100}{17}\,15\epsilon\frac{100}{99}.
\]
Here \(\coth(\kappa-m)^2<240\). After adding the endpoint term, the active one-period sum is less than \(33/25\), uniformly for \(\epsilon\le10^{-5}\). Fixed-endpoint bounds need only the tilt \(m\). The analogous convolution sup has \(K\le(99/100)/(99/100-2(4/99+14/10^5))<11/10\). Thus the scalar consequence of the slot bound has geometric ratio \((27/4)(33/25)(1/10)=891/1000\), and \(9(11/10)/(1-891/1000)<91\). The same one-period and pointwise distinction applies throughout. Exponential time decay also gives the finite-torus excitation gap \(1/100\) by the continuation argument of the earlier note.

To justify the excitation-gap statement, arbitrary external monomials are allowed with a larger prefactor. An arbitrary input slot has integrated active column sum at most \(\sqrt2\,\coth(\kappa-m)^2(100/17)<2017\). In the two-root forest only edges incident to an external root can use this larger constant. There are at most \(k_A+k_B\) such edges, so multiplying the prefactor by \(2017^{k_A+k_B}\) retains the same series ratio and imaginary-time rate. This suffices for the finite-volume matrix-unit argument. For the periodic limit of the active covariance, a one-root expansion for arbitrary local monomials likewise uses the larger factor only at its root's edges.

This endpoint estimate uses the active projected propagation. Away from the endpoint a certification of the type matrix as a function of \(s\) remains to be done.

## Replay

~~~sh
python3 -B research/verification-representations/dobrushin/geometry/channels_verify.py
lake build CraigGeometry
~~~

Lean checks the monotone barrier and finite scalar certificates. The CAR expansion and operator estimates are argued above.

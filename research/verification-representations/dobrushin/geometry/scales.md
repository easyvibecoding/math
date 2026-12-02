# Across-scale summability for weakly interacting Craig comparisons

This note treats a fixed original four-dimensional torus, repeated ternary subdivision \(h_n=3^{-n}\), and the auxiliary many-body ground-state line. A uniformly small coupling is allowed at every level. The proof gives sufficient scale estimates for a specified interaction. The estimates use one common one-particle gap and a uniform bound in the normal-ordered coefficient norm.

## 1. Where the free powers of the spacing come from

Craig's Proposition 6.1 gives the gap, the range of the comparison operator in parent-cell units, and the inherited gauge transformations. The evaluated induced link generators are \(O(1)\), with no guaranteed extra factor of \(h\). In particular, a transport on a short link can connect frames inherited from distinct original sites. The spatial radial frame on a patch is a separate step. There its potential at displacement \(w\) satisfies \(A^{\rm rad}=O(|w|)\), and a typical coefficient path of length \(O(h)\) at a distance \(O(hR)\) supplies one factor \(O(h^2R)\) per background insertion. [Craig, Proposition 6.1, (169)–(170), (231)–(235)](https://arxiv.org/html/2610.09093v1)

For \(R_{\rm col}=\mathbf{10}\oplus\bar{\mathbf5}\), the coupled spin conjugation reverses the real Berry response when \(R_{\rm col}\) is replaced by \(R_{\rm col}^*\). The two representations have equal ordered generator traces through degree four. One prescribed gauge-current insertion leaves four background insertions needed for the mixed current, and two prescribed insertions leave three needed for the curvature. Summing the free per-anchor powers \(h^8,h^6\) over \(O(h^{-4})\) anchors leaves \(h^4,h^2\). The 81 children belong inside the parent-block dimension, so they do not produce another \(h^{-4}\). [Craig, §7.2–7.4, (78)–(84), (238)–(239)](https://arxiv.org/html/2610.09093v1)

## 2. Explicit compatible interaction and smallness

Use the sign \(-d\Gamma(H_{n,s})\) to fill Craig's **positive** Wilson subspace. The free Berry line is then the wedge of that subspace. Let \(D=30\), the number of orbitals in one chiral-spin sector including the full 15-dimensional color representation. At each ordinary level, take

\[
W_x=(2N_{x,+}/D-1)(2N_{x,-}/D-1),
\quad V_n=\sum_{x\in\Lambda_n}\lambda_{n,x}W_x.
\]

Here \(N_{x,\pm}\) sum the densities over the two spin components in the indicated \(\gamma_5\) sector and over **all** color components. The real \(\lambda_{n,x}\) do not depend on \(U\). In the inherited coordinates at comparison \(n\), use

\[
\mathbb H_{n,s}(U)
 =-d\Gamma(H_{n,s}(U))+(1-s)V_{n+1}+s\,\iota_n(V_n).
\]

The map \(\iota_n\) substitutes \(c^\dagger(f)\mapsto c^\dagger(I_nf)\) and its adjoint in the polynomial. It is an injective CAR algebra map. Here \(I_n\) is the constant normalized copy of one parent to its 81 children, with coefficients \(1/9\). In particular \(s=1\) factors into the interacting coarse sector and the noninteracting \(-\gamma_5\) complement, so the ground line adds the same filled positive-chirality complement as the free comparison. Its relative determinant factor can be removed as in the free construction. [Craig, Figure 7, (69), Appendix B.5](https://arxiv.org/html/2610.09093v1)

There are two different antiunitaries:

- Craig's conjugate-representation relation in (69) uses the **number-preserving** antiunitary spin lift to Fock space. It preserves both \(N_{x,\pm}\), since the spin antiunitary commutes with \(\gamma_5\). Both centered and uncentered densities therefore respect this relation.
- When a spatial reflection changes the sign of \(H\), one can combine the reflected spin action with Fock particle–hole conjugation. Particle–hole maps \(N_\pm\) to \(D-N_\pm\), and centered factors change sign together. The product is unchanged under the combined transformation, with the coupling profile pulled back by the reflection. This is the reason to center when both symmetries are desired. The color-cancellation proof below only needs the first antiunitary.

For a number-preserving degree-at-most-four perturbation, define the weighted incoming-slot norm \(w_m\) by taking the supremum over one prescribed field label and type (creation/annihilation), and summing the absolute values of all nonconstant normal-ordered coefficients with such a slot, weighted by \(e^{m\,\mathrm{diam}(M)}\) for the parent-cell support of the monomial \(M\). Scalars have no effect. The sum includes slot multiplicity if a presentation permits repeated labels. For this \(V_n\) and its embedded version, the parent-cell diameter is zero. With a fixed incoming field, \(N_+N_-\) contributes at most \(D\) terms in the fine case and \(81D\) in the copied case. Indeed the latter has three free child indices with absolute coefficient \(81^{-2}\). The linear centered correction contributes at most \(2/D\). Thus the interpolation perturbation has \(w_m\le 11\lambda_*\) for \(\lambda_*=\sup_{n,x}|\lambda_{n,x}|\).

Fix a common gap \(0<g\le1\) for the actual one-particle comparators and, with margin, the free comparators. Proposition 6.1 supplies such a gap on a sufficiently small admissibility domain. Choose \(\kappa=g/100,\ m=\kappa/8,\ \rho=g/4\), and \(\delta=4(e^\kappa-1)\). Per-axis pairing of the two Wilson seam hops gives \(\|e^{\pm\kappa f}K e^{\mp\kappa f}-K\|\le\delta\) for any 1-Lipschitz \(f\) in parent units and \(K=-H_{n,s}\). One can instead use the sum over all eight orientations if \(\kappa\) is halved. Let \(r\le4860\) be the number of complex orbitals at a parent and take

\[
\alpha_*=\frac{2r}{g-\rho-2\delta}
\left(\frac{1+e^{-(\kappa-m)}}{1-e^{-(\kappa-m)}}\right)^4,\qquad
K_*=\frac{g-\rho}{g-\rho-2\delta}.
\]

These constants bound the one-period integrated weighted row/column sum over **all** target orbitals and the weighted point value, respectively. To see this, the ordinary antiperiodic covariance \(G_K(t)\) has norm at most \(e^{-g d_\beta(t,0)}\), where \(d_\beta\) is the circle distance. For bounded real \(f\), the inverse identity \(G_{K+E}=G_K-G_K*(EG_{K+E})\) and weighted Young bounds give weighted time \(L^1\) norm \(2/(g-\rho-2\delta)\) and weighted time sup norm \(K_*\) after spatial conjugation. Use distance to the fixed cell for \(f\) and sum the remaining scalar exponential over a nearest lift of the torus. The constants above use the coarse fineness, not the number of cells. A sufficient common choice is

\[
(27/4)\alpha_*\,11\lambda_*\le 1/4.
\tag{S1}
\]

The bound is deliberately dimension-uniform. The previous onsite study gave sharper constants for two active orbitals. [Onsite quartic expansion](../onsite/paper.tex) · [De Roeck–Salmhofer, Theorem 6 and (42)–(46)](https://arxiv.org/html/1712.00977v2)

If the available common gap is \(g=0.225\), (S1) holds for \(\lambda_*\le10^{-20}\) even with all 4,860 modes. The arithmetic in [scales_verify.py](scales_verify.py) replaces \(e^\kappa-1\) by \(\kappa/(1-\kappa)\) and \(e^{-(\kappa-m)}\) by \(1/(1+\kappa-m)\) to bound \(\alpha_*\) from above with exact fractions. The uniform gap must hold on the input domain, and the unperturbed patched comparator must have slack above this lower bound.

**Sharper certificate for the matched chiral-density family.** Absorb the centered quadratic pieces of \(W_x\) into the real one-particle operator. Their interpolated norm is at most \(2\lambda_*/30\), using orthogonality within each of the fine and copied families. They are onsite and color identity, so they leave the weighted hopping difference and the color of the zero-background covariance unchanged. For \(\lambda_*\le 2.5\times10^{-7}\) the resulting actual gap is at least \(0.2249\). The same bound holds for the identity-link base and the real radial patch once \(h(R+1)\) is small, since the unperturbed identity-link gap has a fixed margin.

Use the centered row of the [gauge estimate](gauge.md) with \(m=\rho=1/200\) and the matching factor 9. From any prescribed unit source slot in one parent the normalized quartic incoming sum is bounded with \(\bar\alpha=11600\). The ratio for the remaining quartic interaction is
\[
q_4\le (27/4)\,11600\,(4\lambda_*)\,9\le 7047/10000.
\]
For covariance comparisons and complex quadratic gauge insertions a full-orbital row bound is still finite at these \(m,\rho\), using \(\kappa=1/50\) and the corresponding formula above with \(g=0.2249\). At the analytic patch use the identity-link covariance with the real centered quadratic term already absorbed. The additional complex quadratic vertices use the full-orbital bound, include the diameter weight, and can be assigned ratio \(q_2\le1/8\) by taking \(c_0\) sufficiently small. For each rooted internal vertex, its chosen incoming slot is summed with the bound appropriate to its family independently of the parent slot. Thus the mixed tree sum is controlled by \(q_4+q_2\le8297/10000<1\). This is also valid for the copied orbitals, since each is a unit vector within one parent cell. Covariance differences on their slots obey the same interior operator estimates as the single-orbital slots. The radial, color and summation arguments below therefore give the same scale powers on this larger interval.

## 3. Three estimates used in the scale argument

**Trees with a general local vertex.** For degree at most four, first specify the incoming field, and bound the remaining outgoing assignments by \((3)_{d-1}\) if the tree degree is \(d\). Summing the compatible monomials and incoming field uses \(w_m\alpha_*\), where the weight in \(w_m\) accounts for traversing the support of an interaction vertex. For a two-insertion connected function, mark the edge leading to the second external insertion and use \(K_*\) on that edge. All \(p\) remaining incoming edges at the internal vertices are integrated. The Prüfer sum bounds the \(p\)-th term by a constant depending on the two external monomial norms, times \(K_*q^p e^{-m d(X,Y)-\rho d_\beta(t,0)}\), where \(q=(27/4)\alpha_*w_m\). The factor \(27/4\) is \((1+\tfrac12)^3/(\tfrac12)\), from the three unused slots in the coefficient bound. A quadratic internal vertex has only one slot left after specifying the incoming field and therefore fewer assignments, so the same estimate holds for mixtures of quadratic and quartic coefficients.

The determinant on unused slots is at most one. Realize the positive tree weakening matrix by unit Gram vectors and take the free one-particle Hamiltonian tensored with their space. The time-ordered CAR trace is bounded by Schatten Hölder, with each Gibbs interval using exponent \(\beta/\Delta t\). This gives one on dividing by the free partition function. The exact connected series at small coupling then extends along real coupling, and the imaginary-time estimate implies a finite-volume many-body gap at least \(\rho\) by matrix units and continuity of the ordered energy levels, as in the prior onsite proof. For uniformly \(q<1\), the ground line is thus simple. These are standard determinant and gap arguments with the above marked-edge normalization. [De Roeck–Salmhofer, (43), §4.1 and Theorem 3](https://arxiv.org/html/1712.00977v2) · [Bru–de Siqueira Pedra determinant bound](https://arxiv.org/abs/1705.11149)

**Comparison of free covariances from outside a ball.** Suppose \(K\) and \(\widetilde K\) are two gapped comparators with a common weighted covariance bound that coincide on all coefficients incident to a ball of radius \(R-2\). In the Craig comparators the common bound comes from the identical Wilson seam structure. For general finite-range comparators with common row bounds, reducing \(\kappa\) can ensure the required bound. Write their difference as \(P_{\rm out}(K-\widetilde K)P_{\rm out}\) outside this ball. Let \(P_{\rm in}\) project onto cells within \(R/3\). The inverse identity gives

\[
P_{\rm in}(G_K-G_{\widetilde K})P_{\rm in}
=-P_{\rm in}\,[G_K*((K-\widetilde K)G_{\widetilde K})]\,P_{\rm in}.
\]

Each off-diagonal leg connecting \(P_{\rm in}\) and \(P_{\rm out}\) earns \(e^{-\kappa\,\mathrm{dist}(\mathrm{in},\mathrm{out})}\) by conjugation using the signed distance to the inner set. Weighted Young bounds show that the restricted covariance difference is at most a constant times \(e^{-2\kappa(2R/3-O(1))}\) in both weighted time sup norm and \(L^1\). Multiplying by the interior weight \(e^{2mR/3}\) and summing the \(O(R^4)\) interior cells yields \(O(R^4 e^{-cR})\) in the integrated row norm, and no larger bound for the point value.

For currents supported within \(R/8+O(1)\) of the center and identical in the two families, compare their connected expansions. An internal parent outside \(R/4\) costs \(e^{-cR}\) by reserving the spatial weight on a path to its rooted external observable. The sum over possible tagged vertices costs at most a factor \(p\). When all vertices are interior, interpolate the covariances by \(G_t=tG_K+(1-t)G_{\widetilde K}\). The determinant bound one persists: use \(K\oplus\widetilde K\) and the field vectors \(\sqrt t e_i\oplus\sqrt{1-t}e_i\), also tensoring with the tree weakening vectors. Differentiating in \(t\) marks one tree edge or a matrix entry in the determinant. A marked edge uses the restricted covariance difference instead of its usual integrated or point norm. A marked entry uses its point bound and a minor of modulus at most one. There are \(O((p+1)^2)\) marks, which sum against \(q^p\). The two connected functions therefore differ by \(O(R^4e^{-c'R}) e^{-\rho d_\beta(t,0)}\), uniformly in \(\beta\), with the same perturbation coefficients in both families.

**Insertion count for the patched analytic family.** Center a radial chart at the first external current. Keep all coefficient paths between parents in a ball of \(R\) cells and deform them with \(uA^{\rm rad}\). Set all remaining coefficient transports to identity, pairing each forward path with its inverse on the reversed hop. Retain the prescribed fermion seam signs in both families. For large \(n\), \(hR\ll1\), and the chosen paths fit inside a single lifted radial patch. On \(|u|\le c_0/(h^2(R+1))\) the rowwise coefficient change has weighted incoming-slot norm \(O(|u|h^2(R+1))\), by the series for path-ordered transport. The constants come from fixed block dimension and fixed-length paths in parent units. For complex \(u\) use the analytic inverse transport on the reversed hop. At \(u=0\) the one-particle covariance comes from the identity-link operator in the same volume, with the real centered quadratic term included when using the sharper certificate. Treat the quadratic perturbation in the mixed tree expansion. The common-row certificate allows total ratio at most \(1/2\) by (S1). The active-orbital certificate has total ratio at most \(8297/10000\). Both use an expansion around a Hermitian reference.

For a prescribed gauge variation, compute the induced positive-link generator at the actual background first, then transform it as a numerical Lie algebra matrix to the radial frame. Hold it fixed in the \(u\) deformation and write the reverse-link derivative by differentiating the inverse. This is precisely the pointwise basis-change convention in Craig's (232)–(235). It gives an analytic external current, agrees with the actual current at \(u=1\) in the interior, and provides exactly one explicit represented generator. A derivative in \(s\), or an insertion of the interaction to differentiate in \(\lambda\), has no explicit generator. In the sharper certificate these external derivatives include the derivative of the absorbed quadratic term, whose color matrix is still the identity. The interaction polynomial is unchanged in the radial frames by color invariance and \(\iota_n\) being constant in copied coordinates.

For the finite-temperature proxy to the Berry form use

\[
\mathcal F_\beta(A,B)
=i\int_0^{\beta/2} t\big(\langle A(t);B\rangle_\beta-\langle B(t);A\rangle_\beta\big)\,dt.
\tag{S2}
\]

This antisymmetrization is holomorphic on the \(u\) disk using the tree series, which converges there absolutely and gives a \(\beta\)-uniform bound from \(\int_0^\infty t e^{-\rho t}\,dt=\rho^{-2}\). For real \(u\) and Hermitian currents the two correlations are conjugates by cyclicity. The number-preserving antiunitary from (69) reverses (S2) upon replacing the representation by its conjugate, since it conjugates the traces and the displayed factor \(i\) is kept fixed. At \(\beta\to\infty\), (S2) tends to the many-body Berry two-form, with sign \(i\,\operatorname{Tr}P[\partial P,\partial P]\).

At Taylor order \(k\) in \(u\), a coefficient has exactly \(k\) background generator insertions. Each represented generator comes from differentiating a path-ordered transport, and a prescribed gauge current supplies one more. Quadratic centered pieces and quartic pieces use only color-identity bilinears, including in the copied embedding. At \(u=0\) every free propagator is spin-position propagation tensored with the color identity. In each Wick contraction of such a Taylor coefficient, following the oriented color index from an annihilation to its paired creation and through the bilinear at each vertex closes a collection of cycles. Each color factor is consequently a product of ordered generator traces and empty traces. Tree decorations and the weakening matrices are color-independent. Expand the unused-slot determinant here only at a fixed perturbation order, where it is a finite algebraic expansion. When the total number of explicit generators is at most four, each trace in the product agrees for \(R_{\rm col}\) and \(R_{\rm col}^*\) by Craig's (80). Absolute uniform convergence on the disk allows coefficient extraction term by term. The low Taylor coefficients agree for the conjugate representations and also have opposite signs by (S2), so they vanish exactly. One gauge insertion therefore gives vanishing through order three, and two give vanishing through order two.

Cauchy's coefficient estimate at \(u=1\) now bounds the patched mixed response by \(O(h^8(R+1)^4)\) and the patched gauge curvature by \(O(h^6(R+1)^3)\). The estimates are stable as \(\beta\to\infty\) at the actual and real patched ground lines. For sufficiently large \(n\) the real patched one-particle matrix has the required common gap by a small operator-norm perturbation of the free matrix, which can be ensured by the choice of \(g\) with margin. This separate real gap is the input to the previous comparison of the two covariances. [Craig, §7.2–7.3, Appendix C.4](https://arxiv.org/html/2610.09093v1)

## 4. Result for a fixed original torus and remaining scope

Fix original variation directions with bounded link-generator norms. Decompose the full currents into bounded local parent terms. In the double sum of their mixed Berry coefficients, distances \(>R/8\) from the first anchor contribute \(O(e^{-cR})\) per anchor by the weighted connected estimate and the summable lattice exponential. The \(O(R^4)\) remaining partners use the patched estimate and the comparison error of §3. With \(R=\lceil A\log(1/h)\rceil\) and \(A\) sufficiently large, the exponentially small errors can be absorbed in \(h^{10}\) times powers of \(R+1\). The count of first anchors on the fixed original torus is \(O(h^{-4})\). Consequently, uniformly at fixed volume and on the admissibility domain with common constants,

\[
|B_{n,\lambda}(\eta)|=O\big(h_n^4(1+\log(1/h_n))^8\big),\qquad
|\mathcal F_{h_n,\lambda}(\eta,\zeta)|
=O\big(h_n^2(1+\log(1/h_n))^7\big).
\tag{S3}
\]

The ordinary fine-scale curvature case uses the same proof with four spin components per cell and no \(s\) variable. The finitely many early levels have finite bounds from their known gap. Both tails in (S3) are summable with \(h_n=3^{-n}\). This argument establishes a uniform **\(C^0\)** scale estimate on the fixed original torus. An original-link differentiated version would require control of the differentiated covariance, cofactor and patch estimates. A volume-uniform locality norm with Craig's smooth extension to arbitrary links is a separate target.

The same first estimate in (S3) applies on an ordinary fine level to the mixed response with one original variation and one derivative in a uniform rescaling \(tV_n,\ 0\le t\le1\). The \(t\)-insertion is a color identity polynomial. Integrating over the coupling cylinder above any fixed closed original-link loop thus bounds the logarithmic **phase difference** (using the transgression integral, before reducing modulo \(2\pi\)) between the interacting and free fine holonomies by \(O(h_n^4(1+\log(1/h_n))^8)\). This cylinder follows the given loop and does not require a contraction of it. Craig's free fine phase tends to one. With the exact finite-level comparison and cancellation of the flat complement in the relative line, this also supplies the disappearing fine boundary term for the auxiliary interacting ground-state-line holonomy. Construction of an interacting Grassmann integral or identification of its anomaly requires its own definition and compatibility proof. [Craig, (75), §9.4](https://arxiv.org/html/2610.09093v1)

The gauge moment has the corresponding one-root estimate. For a copied bounded site gauge parameter \(\omega\), take the insertion \(i\,d\Gamma(R_{\rm col}(\omega))\) at a fine cell. It supplies one explicit generator and is odd under conjugate representations by antiunitarity. The anchored connected coefficient with one external monomial of degree \(k\) has at order \(p\ge1\) coefficient bound proportional to \((k/p)\binom{3p+k-1}{p-1}\); every edge is now integrated. At \(p=0\) its value is a one-monomial determinant and the same pointwise covariance comparison applies. The patch comparison and low Taylor coefficient argument use exactly the same weights. With no second-anchor sum, the total fine moment is \(O(h_n^4(1+\log(1/h_n))^4)\). The filled flat reference moment vanishes at each cell because \(R_{\rm col}(\omega)\) is traceless. This is the fine-scale vanishing moment for the auxiliary ground-state line.

The bare sum \(B=\sum_n B_{n,\lambda}\) satisfies the Ward identity
\(B(v_\omega)=\mu_0(\omega)\). At finite cutoff the sum on a gauge
direction equals \(\mu_0(\omega)-\mu_N(\omega)\), and the fine moment
estimate removes the last term. On the original relative ground line
the Berry connection \(\nabla\) has loop holonomy
\(\exp(i\oint B)\). Thus \(\nabla+iB\) has trivial holonomy. On each
connected component choose a unit vector at a basepoint and transport it
with \(\nabla+iB\). The resulting section is \(C^1\): in a smooth
unit frame with Berry one-form \(a\) its coefficient satisfies
\(df=i(a-B)f\), with continuous right-hand side. Along a gauge orbit
the Berry derivative of the gauge-translated vector is
\(-i\mu_0(\omega)\) times the vector. The Ward identity cancels this
derivative in \(\nabla+iB\), and connectedness of the finite lattice
gauge group gives equivariance, including for stabilizers.

### Absolute summability even without the color argument

For comparison families using the same uniform cluster radius but lacking the two antiunitary/color properties, a simpler unconditional estimate within perturbation theory is
\[
|B_{n,\lambda}(\eta)-B_{n,0}(\eta)|
\le C h_n^{-4}(\|\lambda_n\|_\infty+\|\lambda_{n+1}\|_\infty).
\]
For common quadratic external currents, subtract the order-zero connected tree series, leaving \(q/(1-q)\). An interaction-dependent external current of local norm \(O(\|\lambda_n\|_\infty+\|\lambda_{n+1}\|_\infty)\) is handled by multilinearity. The sum over partners is bounded by the lattice exponential, before the first-anchor count. Thus \(\|\lambda_n\|_\infty=O(h_n^{4+\delta})\) for any \(\delta>0\), or directly \(\sum_n h_n^{-4}\|\lambda_n\|_\infty<\infty\), suffices to sum the correction. This route uses the free \(B_n\) result and does not recover the constant-coupling result of the color argument.

### Exact obstruction to using the gap alone

Use two complex modes per independent cell with one-particle Hamiltonian
\[
H(s,\theta)=-\boldsymbol n(s,\theta)\cdot\boldsymbol\sigma.
\]
For the first half of \(s\), let \(\boldsymbol n=(\sin f(s)\cos\theta,\sin f(s)\sin\theta,\cos f(s))\) with \(f\) a smooth monotone ramp from \(0\) to \(\pi\) flat at the ends. For the second half return from south to north at longitude zero, again with a flat ramp. Endpoints are the same constant Hamiltonian. The positive convention \(i\operatorname{Tr}P[\partial_sP,\partial_\theta P]\) on the ground line of \(d\Gamma(H)\) gives \(-\tfrac12 f'(s)\sin f(s)\) in the first half and zero in the second, so its integral is \(-1\). Adding \(\lambda n_1n_2\) gives Fock energies \(0,-1,1,\lambda\). For \(\lambda>-1\), the ground still occupies the same one-particle eigenvector and the gap is \(\min(1,1+\lambda)>0\). On distinct cells the connected correlations vanish. If a single original parameter \(\theta\) acts on all \(h^{-4}\) refined cells in one original cell, the same one-form component grows as \(-h^{-4}\). The example obeys strict locality, a uniform gap, compatible endpoint Hamiltonians in each active sector, and a genuine quartic interaction. Its growth isolates the role of the color cancellation or a sufficiently decreasing coupling profile.

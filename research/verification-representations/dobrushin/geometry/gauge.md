# Gauge-invariant quartic interactions in admissible Craig backgrounds

We use Craig's dimensionless Hermitian Wilson interpolation \(H_{n,s}(U)\) in the complete \(SU(5)\) representation \(R=\mathbf{10}\oplus\overline{\mathbf5}\), set \(d_R=15\), and group the 81 fine children of each coarse parent. Distances are shortest-path \(\ell_1\) distances between parent cells at this one refinement step. Take a finite four-dimensional torus with all original periods at least three and Craig's prescribed fermion boundary signs. Write

$$
\varepsilon=\sup_{p\ {\rm original}}\|1-U(p)\|,\qquad
\varepsilon\le1.12\times10^{-8}.
$$

Use the globally reconstructed comparison operators and the B.3 quantitative comparison certificate in this repository. The certificate gives \(H_{n,s}(U)^2\ge (9/40)^2I\) uniformly in \(U,n,s\) and volume. Its free input \(g_*\ge0.4502\) follows from the existing free-symbol enclosure. This is an outer gap threshold for the comparison operators. The original paper assigns separate conditions to its measure construction. [Craig, Proposition 6.1 and B.3](https://arxiv.org/html/2610.09093v1#A2.SS3) · [Comparison certificate](../../craig/comparison.md) · [Free enclosure](../../craig/free_gap.md)

The class includes fields with nonzero curvature. Put \(\operatorname{diag}(e^{i\theta},e^{-i\theta},1,1,1)\) on one original link and identity on all others, with \(\theta=10^{-9}\). Every incident plaquette has this matrix or its inverse as holonomy, so its defect is at most \(|\theta|\). Its nonidentity eigenvalues prevent gauge equivalence to the identity field.

## Gauge-covariant model and quantitative theorem

In Craig's transported bases the 81 children of a parent transform by the same matrix \(R(g_{o(x)})\), where \(o(x)\) is its original ancestor. Let \(a,b\) be fixed orthonormal vectors in the child-spin factor \(\mathbb C^{81}\otimes\mathbb C^4\) of each parent. For example, choose two spin directions on the central child, or use the equal-weight copy \(I_n\) of two orthogonal parent spin directions. Define number operators and a normalized interaction by

$$
N_{x,a}=\sum_{c=1}^{d_R} c^\dagger_{x,a,c}c_{x,a,c},\qquad
\nu_{x,a}=\frac{N_{x,a}}{d_R},\qquad
V_x=\nu_{x,a}\nu_{x,b},\qquad
\mathbb H_{n,s,U,\lambda}=d\Gamma(H_{n,s}(U))+\sum_x \lambda_x V_x .
$$

The number operator \(N_{x,a}\) equals \(d\Gamma(|a\rangle\langle a|\otimes I_R)\) on the parent. It is invariant under the common color rotation of the children. The two number operators commute, each has spectrum \(\{0,\ldots,d_R\}\), and \(\|V_x\|=1\). Hence \(\lambda_*=\sup_x|\lambda_x|\) is the largest norm of a parent interaction term. The Hamiltonian family transforms by the second-quantized gauge unitary. Both \(\nu_{x,a}\) and \(\nu_{x,b}\) are gauge-invariant observables. This construction retains the original-ancestor transformation law of the reconstructed connection and the intertwining relation for \(I_n\). [Craig, (63)–(68)](https://arxiv.org/html/2610.09093v1#S6.SS2)

**Theorem.** Let \(\lambda_x\) be real. At each row below and for every \(n\ge0\), \(0\le s\le1\), admissible \(U\), finite torus in the stated class, and inverse temperature \(\beta>0\), the connected imaginary-time correlation of normalized color densities satisfies

$$
\big|\langle \nu_{x,a}(t);\nu_{y,b}\rangle_\beta\big|
\le C_{\rm dd}e^{-m d(x,y)-\rho d_\beta(t)},\qquad
d_\beta(t)=\min(t,\beta-t),\quad 0\le t\le\beta .
$$

Here \(a,b\) as external density directions can be any unit vectors in a fixed parent orbital basis. The spatial rate is measured in parent cells. Every row has \(\rho=1/200\). The finite-torus many-body ground state is simple and its gap is at least \(1/200\).

| Upper bound on \(\lambda_*\) | \(m\) | \(C_{\rm dd}\) | Effective integrated bound \(\bar\alpha\) | Fixed-endpoint bound \(\bar K\) | Series ratio \(q\) at threshold |
|---:|---:|---:|---:|---:|---:|
| \(10^{-5}\) | \(1/400\) | \(124\) | \(13600\) | \(9/8\) | \(459/500\) |
| \(8\times10^{-6}\) | \(1/200\) | \(94\) | \(16300\) | \(5/4\) | \(4401/5000\) |
| \(5\times10^{-6}\) | \(1/100\) | \(72\) | \(23700\) | \(8/5\) | \(6399/8000\) |

More generally, expand a local observable \(A=\sum_j w_j M_j\) in distinct normal-ordered monomials and let \(\mathcal B(A)=\sum_{k_j>0}|w_j| k_j(3/2)^{k_j-1}\), where \(k_j\) is the number of slots. The prefactor for \(A,B\) is \(\bar K\mathcal B(A)\mathcal B(B)/(1-q)\), with \(q=(27/4)\bar\alpha\lambda_*\). For the normalization \(V_x=N_{x,a}N_{x,b}\), divide the coupling column by \(d_R^2=225\). In the middle row, two profiles in the same interval give the local response bound

$$
\left|\omega_{\lambda'}(\nu_{x,a})-\omega_\lambda(\nu_{x,a})\right|
\le 170000 \sum_z|\lambda'_z-\lambda_z|e^{-d(x,z)/200}.
$$

This last bound uses the same fixed background \(U\), varied onsite couplings, and no assumption of translation invariance. The theorem concerns the auxiliary second quantization of the Euclidean Wilson comparison operator.

## Uniform one-particle estimates

Both interpolation endpoints are nearest-neighbor in parent blocks. In direction \(\mu\), the fine endpoint off-parent hop in either orientation is a partial shift across the parent interface with unitary color coefficients and the Wilson spin projector, followed by \(-\gamma_5\). The two oriented spin sectors are orthogonal before and after the spin factor. At the extended coarse endpoint the corresponding contraction is lifted by \(I_n\). This lift commutes with spin, and the \(\gamma_5(1-I_n I_n^\dagger)\) term is onsite. For any 1-Lipschitz real scalar function \(f\) on parent sites, conjugation by \(e^{\kappa f}\) multiplies the oriented hops by weights whose difference from one has size at most \(e^\kappa-1\). Orthogonality controls the two orientations of each axis by the same number, and a sum over four axes gives

$$
\left\|e^{\kappa f}H_{n,s}(U)e^{-\kappa f}-H_{n,s}(U)\right\|
\le4(e^\kappa-1).
$$

This uses only unitarity of the represented links, including across boundaries, and the spin-blind nature of the inclusion. It applies by convexity at every \(s\). In all estimates below the spectrum and inverse are those of the full-torus one-particle operator. [Craig, (65)–(66), (172) and B.3](https://arxiv.org/html/2610.09093v1#A2.SS3)

For \(H=H_{n,s}(U)\), the antiperiodic imaginary-time Green kernel is \(G_H(t)=e^{-tH}(1+e^{-\beta H})^{-1}\) on \(0<t<\beta\). The gap \(g=9/40\) gives \(\|G_H(t)\|\le e^{-g d_\beta(t)}\), \(\|(\partial_t+H)^{-1}\|_{L^2\to L^2}\le1/g\), and the spectral identity

$$
\int_0^\beta\|G_H(t)e_i\|^2\,dt
=\left\langle e_i,\frac{\tanh(\beta|H|/2)}{2|H|}e_i\right\rangle
\le\frac{1}{2g}.
$$

Fix \(f(x)=d(x,x_i)\), and let \(\delta\) bound the spatial conjugation error \(E\). With \(v(t)=e^{z d_\beta(t)}G_{H+E}(t)e_i\), the antiperiodic equation has the same unit delta source as the free column and an additional multiplication term \((-E+z d_\beta')v\). The free inverse bound gives \(\|v\|_{L^2}\le\sqrt{g/2}/(g-\delta-z)\). Take \(R=g-\delta-\rho>0\) and \(z=\rho+R/3\); Cauchy–Schwarz in time gives the \(L^1\) column bound \(\sqrt{27g/(8R^3)}\) after retaining the weight \(e^{\rho d_\beta(t)}\). A second Cauchy–Schwarz applies to the \(2d_R\) active labels (two orbital directions times color) and the spatial sum. For \(\kappa>m\) the spatial factor is at most \(\sqrt{2d_R}\coth(\kappa-m)^2\), using the nearest lifts into \(\mathbb Z^4\). The same norm bounds rows because \(G_H(t)\) at each time is a real-valued function of a Hermitian matrix. Thus the weighted integrated sum from any orbital to all active labels is bounded by

$$
\alpha_{\rm act}\le \sqrt{2d_R}\coth(\kappa-m)^2\sqrt{\frac{27g}{8R^3}} .
$$

For a fixed pair of arbitrary orbital endpoints use the smaller tilt \(\kappa=m\). The antiperiodic inverse identity and weighted convolution inequality bound the weighted pointwise contraction by \(K\le(g-\rho)/(g-\rho-2\delta)\) when \(2\delta<g-\rho\). Indeed the unweighted spatial kernel has weighted time \(L^1\) norm at most \(2/(g-\rho)\) and weighted time sup norm at most one, and

$$
G_{H+E}=G_H-G_H*(E G_{H+E})
$$

uses the unnormalized convolution integrated over one period. The antiperiodic signs leave the absolute estimates unchanged. For exact arithmetic take \(4(e^\kappa-1)\le4[\kappa+\kappa^2/(2(1-\kappa/3))]\) from \((j+2)!\ge2\cdot3^j\). The inequality \(\coth(h)\le1/h+h\) for \(h>0\) follows by differentiating \((1+h^2)\sinh h-h\cosh h\), whose derivative is nonnegative and value at zero is zero. For the pointwise estimate use the geometric bound \(\delta\le4m/(1-m)\).

## Color sum, tree bound and gap continuation

Expand \(V_x\) as \(d_R^2\) four-slot monomials with coefficients of modulus \(d_R^{-2}\), one creator and one annihilator of each orbital-color pair. After specifying an incoming slot at a child vertex by its required creation/annihilation type and active orbital-color label, that choice identifies one of the pair's colors uniquely. There are \(d_R\) choices for the other color. Their summed coefficient is \(d_R^{-1}\). The incoming contraction sums the \(2d_R\) active labels already covered by \(\alpha_{\rm act}\). Thus leaf integration at an internal vertex costs

$$
\alpha=\alpha_{\rm act}/d_R,\qquad
\alpha^2\le\frac{27g}{4d_R R^3}\coth(\kappa-m)^4 .
$$

There are three remaining slots for outgoing edges, regardless of either color. This is the only change from the tree estimate for a single pair in the unit-link model. The constant tracks the interaction's norm-one normalization and the number of active color channels rather than the total number of one-particle modes in a parent.

Use the finite-volume tree–determinant identity with two external monomials of degrees \(k_A,k_B\). The remaining determinant is bounded by one via the Gram-vector realization of its weakening and chronological Schatten Hölder applied to the free trace. The cut on the path just before the second fixed root uses \(K\), and the other \(p\) tree edges use \(\alpha^p\) by the incoming-slot bound. Each internal vertex has \((3)_{d_v-1}\) assignments for its other edges when its graph degree is \(d_v\). The two roots contribute at most \((k_A)_{d_A}(k_B)_{d_B}\) assignments. Pr\"ufer counting and division by \(p!\) give

$$
k_Ak_B\binom{3p+k_A+k_B-2}{p}.
$$

Evaluating the nonnegative binomial expansion at \(1/2\) yields the ratio \((27/4)\alpha\lambda_*\), and the weighted path supplies the factors \(e^{-md(X,Y)-\rho d_\beta(t)}\). The proof applies to arbitrary real profiles and all admissible backgrounds in the theorem because it uses the local color sums and gap rather than translation invariance, and the trace determinant estimate holds for finite-dimensional self-adjoint free operators. For the rows above use \(\kappa=4/125,1/30,7/200\). Each normalized color density has coefficient norm \(\mathcal B=3\), and \(\mathcal B(V_x)=27/2\). The weak-profile response follows by integrating the connected correlation with \(V_z\) in imaginary time, \(\int_0^\beta e^{-\rho d_\beta(t)}\,dt\le 2/\rho\), and interpolating linearly between the two profiles. [Fermionic tree identity, De Roeck–Salmhofer, Theorem 6](https://arxiv.org/html/1712.00977v2) · [Optimal determinant bound, Bru–de Siqueira Pedra](https://arxiv.org/abs/1705.11149) · [Unit-link argument](../onsite/paper.tex)

For the many-body gap, fix the torus and vary the coupling from zero to the target profile along a line. At every point with a simple ground state, take \(\beta\to\infty\) at fixed \(t\) in the connected bound. The finite-system CAR monomials span the full operator algebra. Choosing the two external observables to be matrix units between the ground vector and an excitation of energy \(E\) gives \(e^{-tE}\le C e^{-\rho t}\) and hence \(E\ge\rho\). The filled negative free band has a unique ground state, and continuity of ordered finite-dimensional eigenvalues makes the set with gap at least \(\rho\) both open and closed along the line. This proves \(\rho=1/200\) for the whole interval. [De Roeck–Salmhofer, Theorem 3 continuation argument](https://arxiv.org/html/1712.00977v2#S2.SS7)

## Interactions with matching finite-scale endpoints

Fix two spin directions at each sampled site and define \(V^{\rm site}_{n,x}\) by their normalized color densities. For a parent \(x\) at level \(n\), let \(V^{\rm copy}_{n,x}\) denote the same interaction on the two spin directions lifted with \(I_n\), and use the comparison interaction

$$
\sum_x\left[
(1-s)\sum_{y\ {\rm child\ of}\ x}\lambda_{n+1,y} V^{\rm site}_{n+1,y}
+s\lambda_{n,x}V^{\rm copy}_{n,x}
\right].
$$

The fine-family term costs at most \(9\bar\alpha\lambda_*\) in the tree expansion. Its \(81\cdot2d_R\) active orbital labels per parent are orthonormal. One label fixes the child and one color, so the other-color factor is still \(1/d_R\). The spatial Cauchy–Schwarz factor therefore grows by only \(\sqrt{81}=9\). The copied-family cost is \(\bar\alpha\lambda_*\). Its active directions need not be orthogonal to the fine-family directions, since the contributions are summed across families after applying the bound in each family's orthonormal basis. The field version of the tree identity is multilinear in the one-particle vectors, so different vertices may use different local orthonormal bases. The convex factors \(1-s,s\) give the common upper bound \(9\bar\alpha\lambda_*\). Thus the middle row and its gap remain valid for this comparison family whenever all level couplings obey \(|\lambda_{n,x}|\le8\times10^{-6}/9\).

At \(s=0\) the interaction equals the sum of node interactions at level \(n+1\). At \(s=1\) the full Hamiltonian splits into the level-\(n\) interacting Hamiltonian on \(\operatorname{im} I_n\) and a free flat-band Hamiltonian on its orthogonal complement. This gives exact finite-scale factorization of the unique ground state in the transported coordinates. Each estimate also holds with \(H_{n,s}\) replaced by \(-H_{n,s}\). The latter convention fills Craig's positive spectral subspace at zero coupling. These endpoint identities supply finite-level compatibility for geometry calculations.

## A centered chiral density with exact reflection covariance

At the central child choose both two-dimensional \(\gamma_5\)-chirality sectors, tensored with the entire color representation. Write \(P_{x,\pm}\) for these two orthogonal projections, each of rank \(D=2d_R=30\). Define

$$
N_{x,\pm}=d\Gamma(P_{x,\pm}),\qquad
\widetilde V_x=\left(\frac{2N_{x,+}}{D}-1\right)
               \left(\frac{2N_{x,-}}{D}-1\right).
$$

This interaction is gauge invariant, real self-adjoint, and of norm one. It depends on entire chiral subspaces, so it is independent of the bases chosen inside them. Craig's signed coordinate-permutation matrix \(W_O\) preserves or exchanges the chiral sectors according to \(\det O\), and relabels the central children. Therefore \(\Gamma(W_O)\widetilde V_x\Gamma(W_O)^{-1}=\widetilde V_{Ox}\). On the finite component Fock space there is a fixed antiunitary particle–hole operator \(C\) sending each basis \(c_j\) to \(c_j^\dagger\) and conjugating coefficients. An occupation-basis complex conjugation followed by the product of all \(c_j+c_j^\dagger\), with a parity factor when the one-particle dimension is even, implements this operator. The CAR give, for Hermitian \(M\),

$$
C\,d\Gamma(M)\,C^{-1}=\operatorname{Tr}M-d\Gamma(M).
$$

In particular \(C N_{x,\pm}C^{-1}=D-N_{x,\pm}\), which flips both centered factors and preserves their product. If the torus periods, spin boundary signs and profile \(\lambda_x\) are transformed with \(O\), then Craig's (69) acts on \(\mathbb H=d\Gamma(\sigma H_{n,s})+\sum_x\lambda_x\widetilde V_x\), \(\sigma=\pm1\), by \(\Gamma(W_O)\) for \(\det O=1\) and by \(\Gamma(W_O)C\) up to an additive scalar for \(\det O=-1\). These operators are independent of \(U\) in the fixed component trivialization. Thus the latter transformation reverses the sign of ordinary ground-line Berry curvature under pullback. With copied spin subspaces \(I_nP_\pm I_n^\dagger\) the same transformation law follows from \(W_O I_n=I_n W_O\) across the two levels. [Craig, (69), (174)–(175)](https://arxiv.org/html/2610.09093v1#A2.SS1)

Craig's separate color-conjugation identity compares \(R\) with \(R^*\). The spin antiunitary \(\mathcal B\mathsf K\) in (175) preserves each chirality because \(\gamma_5=\gamma_1\gamma_2\gamma_3\gamma_4\) and \(\mathcal B\overline{\gamma_j}\mathcal B^{-1}=\gamma_j\). Its number-preserving antiunitary second quantization maps the two full-color number operators to their \(R^*\) versions, so the same conjugation identity holds for the centered many-body family. This is an algebraic relation between the two representations. In \(R=\mathbf{10}\oplus\overline{\mathbf5}\) a density product across the full color space includes mixed terms between the two summands. A cancellation of the free cubic trace alone gives no vanishing estimate for the resulting connected interacting correlations.

For a quantitative estimate, expand

$$
\widetilde V_x
=4\,\frac{N_{x,+}N_{x,-}}{D^2}-\frac{2}{D}(N_{x,+}+N_{x,-})+1 .
$$

Absorb the quadratic contribution into \(\sigma H_{n,s}\), adding a Hermitian onsite term of norm at most \(2\lambda_*/D\). For \(\lambda_*\le2.5\times10^{-6}\) the tilted one-particle argument is unchanged with lower gap \(g=2249/10000\). Use channel multiplicity \(D=30\) and effective quartic coupling \(4\lambda_*\). At \(m=\rho=1/200,\ \kappa=1/30\), exact arithmetic gives \(\alpha<11600,\ K<5/4,\ q\le783/1000\). Thus normalized color-spin densities \(N_{x,\pm}/D\) have connected bound \(52 e^{-d(x,y)/200-d_\beta(t)/200}\) and the finite-torus many-body gap remains at least \(1/200\). The matching-endpoint version with the same centered interaction on the fine and copied families obeys these bounds for \(\lambda_*\le(2.5\times10^{-6})/9\). In its absorbed one-particle term, the 81 fine-site projections are mutually orthogonal and the copied term is controlled separately, so the quadratic norm estimate remains \(2\lambda_*/D\). The quartic estimate uses the same factor \(9\) as above.

## Scope and replay

This background extension uses global admissibility to supply the full operator gap. Craig's all-output norm estimate on vectors supported in a local region is useful for local comparison arguments. A few specified links without a global admissible completion do not by themselves supply the finite-volume Green kernel used here. The exponential bound has a uniform rate in parent steps, so its rate in original coordinate units is \(m/h_n\), with \(h_n=3^{-n}\). These facts leave separate scale-counting and endpoint-compatibility requirements for a refinement current.

A locally convergent sequence of globally admissible tori, with couplings and backgrounds converging on each fixed parent ball in compatible bases at a fixed refinement step, inherits these bounds in its thermodynamic Gibbs limit. For each anchored coefficient the spatial weight suppresses vertices outside a fixed ball. On a fixed ball convergence of the free kernels follows by finite-propagation polynomial approximation of the continuous functional calculus on the common bounded spectral interval, and the uniform tree bound permits passage to the limit. This statement makes no periodic-approximability assumption about an arbitrary infinite background.

From the repository root run

~~~sh
python3 -B research/verification-representations/craig/comparison_verify.py
python3 -B research/verification-representations/dobrushin/geometry/gauge_verify.py
~~~

The second script checks the profile constants using exact fractions and replays the finite Clifford/particle–hole identities. The paper's B.3 argument supplies the operator gap. The trace and antiperiodic estimates establish the uniform quantitative many-body extension once that operator input is fixed.

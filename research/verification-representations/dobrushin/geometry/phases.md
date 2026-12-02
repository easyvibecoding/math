# Exact gap closing in the Craig flat complement

## A gauge-invariant endpoint Hamiltonian

Use Craig's parent and child coordinates at any fixed refinement stage \(n\). The included child vector is constant and the complement \(Q=1-II^\dagger\) consists of child vectors of zero sum. At \(s=1\) the one-particle operator is the orthogonal sum of the lifted coarse Wilson operator and \(\gamma_5Q\). Craig's inherited gauge action acts by the same \(R(g_x)\) on all children of parent \(x\). Hence two orthogonal child vectors of zero sum tensored with a positive \(\gamma_5\) eigenvector and a whole color multiplet give two orthogonal flat multiplets at energy \(+1\). The same construction works for negative flat multiplets. For example, choose two differences of disjoint pairs of child basis vectors, each divided by \(\sqrt 2\), and tensor each with the same fixed unit spinor. [Craig, (66), (171)–(175), (179)](https://arxiv.org/html/2610.09093v1#A2)

Write \(d\) for the dimension of the chosen color multiplet. The full \(R=\mathbf{10}\oplus\overline{\mathbf 5}\) gives \(d=15\). Either irreducible summand of dimension 10 or 5 is also allowed. Use \(N_a\) and \(N_b\) for the number operators on the two flat multiplets. These are invariant under the inherited action, since the corresponding one-particle projectors commute with \(R(g_x)\). We consider two norm-one interactions on each parent:

\[
V_{\rm u}=\frac{N_aN_b}{d^2},
\qquad
V_{\rm c}=\left(\frac{2N_a}{d}-1\right)
          \left(\frac{2N_b}{d}-1\right).
\]

The second interaction has a quartic part plus its indicated one-body and scalar terms. We keep this distinction because centering changes the exact transition. The second-quantized Hamiltonian uses the full Fock space, so comparisons below can involve different total-number sectors. In particular the common ground-energy reference corresponds to zero chemical potential for \(d\Gamma(H_{n,s})\). An unnormalized \(N_aN_b\) coupling is \(\lambda/d^2\) when \(\lambda\) denotes the norm-one convention.

The \(d=1\) uncentered occupation calculation is the usual single-site atomic limit of the attractive Hubbard interaction. Full \(SU(5)\) multiplets, the exact critical degeneracies, and the finite-torus continuation below are specific to the chosen Craig complement. Fully empty and filled multiplets are \(SU(5)\) singlets because the determinant character of each chosen representation is trivial. The other occupation multiplicities in this section count the full exterior powers of the multiplets. [Garg, Krishnamurthy and Randeria, Appendix B](https://arxiv.org/pdf/cond-mat/0503144#page=10)

The spectator operator is the restriction to all modes outside the two chosen flat multiplets. Its Fock ground fills all negative one-particle modes. Let \(g_{\rm sp}>0\) be its least one-particle absolute eigenvalue on the torus. The spectator Fock ground is simple, its gap is \(g_{\rm sp}\), and \(g_{\rm sp}\le1\) because unused flat modes remain. At identity gauge links \(g_{\rm sp}=1\), by (177). On any domain where the quantitative B.3 bound gives \(H_{n,s}^2\ge(9/40)^2\), \(g_{\rm sp}\ge9/40\). The flat modes themselves exist without small-plaquette assumptions. The spectator gap assumption is needed for statements about the total ground and low excitations. [Comparison bound](../../craig/comparison.md)

## Exact endpoint phases and gaps

Let \(k,l\in\{0,\ldots,d\}\) be the local occupations. Every pair has multiplicity \(\binom dk\binom dl\). Set \(M=|\Lambda|\) for the number of parent cells. The two active multiplets at each cell decouple from all other cells and from the spectator, so the total spectrum is obtained by independently summing their energies and the spectator excitation energies.

### Uncentered interaction

The local energy is \(E_{\rm u}(k,l)=k+l+\lambda kl/d^2\). The critical coupling is \(\lambda_{\rm u}=-2d\). Away from it the ground is unique. At the crossing the two local ground occupations are \((0,0)\) and \((d,d)\), giving \(2^M\) full ground states counted as the dimension of the ground space. The ground energy per cell from the active multiplets is \(\min(0,2d+\lambda)\) and the active ground charge per cell jumps from \(0\) to \(2d\) as \(\lambda\) decreases across \(-2d\).

| Coupling | Local ground occupations | Full gap strictly above the ground space |
|---|---|---|
| \(\lambda>-2d\) | \((0,0)\) | \(\min(g_{\rm sp},2d+\lambda)\) |
| \(\lambda=-2d\) | \((0,0),(d,d)\) | \(g_{\rm sp}\) |
| \(\lambda<-2d\) | \((d,d)\) | \(\min(g_{\rm sp},-2d-\lambda)\) |

Here the spectral difference \(E_1-E_0\) **with multiplicity** is zero at \(\lambda=-2d\). The column instead records the least strictly positive excitation above the possibly degenerate ground space.

For the proof, set \(F(k,l)=k+l-2kl/d\). If \(1\le k\le d-1\), minimizing over \(l\) gives \(\min(k,d-k)\ge1\). When \(k=0,d\), inspection of the two edge sequences gives \(F=0\) precisely at the two stated corners and gives \(F\ge1\) elsewhere. Above the crossing \(E_{\rm u}=F+(\lambda+2d)kl/d^2\), and \((1,0)\) has energy 1. Below the crossing pass to holes \(u=d-k,\ v=d-l\), and use

\[
E_{\rm u}(k,l)-(2d+\lambda)
 =A F(u,v)+(-2d-\lambda)uv/d^2,\qquad A=-1-\lambda/d>1.
\]

The least positive active excitation is then \(\min(A,-2d-\lambda)\). Including the spectator gap gives the table.

### Centered interaction

The local energy is \(E_{\rm c}(k,l)=k+l+\lambda(2k/d-1)(2l/d-1)\). The critical coupling is \(\lambda_{\rm c}=d/2\), with active ground energy per cell \(\min(\lambda,d-\lambda)\).

| Coupling | Local ground occupations | Local ground-space dimension | Full gap strictly above the ground space |
|---|---|---:|---|
| \(\lambda<d/2\) | \((0,0)\) | \(1\) | \(\min(g_{\rm sp},1-2\lambda/d)\) |
| \(\lambda=d/2\) | \(k=0\) or \(l=0\) | \(2^{d+1}-1\) | \(\min(g_{\rm sp},2/d)\) |
| \(\lambda>d/2\) | \((d,0),(0,d)\) | \(2\) | \(\min(g_{\rm sp},2\lambda/d-1)\) |

The local dimension is raised to \(M\) on the full lattice. At the critical point, the diagonal excitation over the local ground is \(2kl/d\). For \(0\le\lambda<d/2\) the excitation over \((0,0)\) is
\((1-2\lambda/d)(k+l)+4\lambda kl/d^2\), with minimum at one particle. For negative \(\lambda\), it equals \(k+l+(2|\lambda|/d)F(k,l)\), with first positive active energy \(\min(1-2\lambda/d,2d)\). When \(\lambda>d/2\), put \(t=2\lambda/d-1>0\). The energy above the minimum is

\[
E_{\rm c}(k,l)-(d-\lambda)=tF(k,d-l)+\frac{2kl}{d}.
\]

The two ground occupations are the two zeros of this expression. Every other pair is at least \(t\) above them, and \((d-1,0)\) attains \(t\). If the second multiplet is instead chosen with negative \(\gamma_5\) energy, the substitution \(l\mapsto d-l\) changes the centered model to the positive-positive model with \(\lambda\mapsto-\lambda\) and a constant \(-d\). Its transition is at \(-d/2\).

For the full color representation, the explicit critical values are \(-30\) and \(15/2\) for the two normalized interactions, with critical local dimensions \(2\) and \(65{,}535\), respectively. The uncentered critical coupling in the unnormalized \(N_aN_b\) convention is \(-2/15\). These are zero-temperature transitions of the auxiliary many-body models. At each positive temperature the \(\lambda\)-dependent partition function per cell is the finite positive sum

\[
Z_{\rm act}(\beta,\lambda)=
\sum_{k,l=0}^d\binom dk\binom dl\,e^{-\beta E(k,l)}.
\]

In the endpoint torus Gibbs state, the active occupations in separate cells are independent and the spectator factor is independent of \(\lambda\). The coupling-dependent pressure is real analytic at each fixed \(\beta>0\), including in the thermodynamic limit.

At the uncentered crossing the imaginary-time autocovariance of the single-cell observable \(A=N_a/d\) equals \(\operatorname{Var}_{\beta}(A)\) for all times because \(A\) commutes with the Hamiltonian. As \(\beta\to\infty\), the two equiprobable local ground occupations give variance \(1/4\). Evaluating at \(t=\beta/2\) rules out an all-temperature bound \(C e^{-\rho d_\beta(t,0)}\) with \(C,\rho>0\) independent of temperature at this coupling. The upper centered phase has the same obstruction because its two local ground occupations have \(A=0,1\).

## Finite-torus level crossings persist on an interval of \(s\)

Keep either interaction on the same chosen complement multiplets at all \(s\). At \(s<1\) the complement generally couples to the other modes. Global particle number \(N\) is still conserved, which gives an exact crossing statement without diagonalizing the full interacting Hamiltonian.

Let \(r\) be the number of one-particle modes per parent cell. For the full color model \(r=81\cdot4\cdot15=4860\). Let \(P=II^\dagger\). Write the spin-paired directional Wilson term as \(V_\mu=P_{\mu,-}T_\mu+P_{\mu,+}T_\mu^\dagger\). Each \(V_\mu\) has norm one because the unitary covariant shift commutes with the two orthogonal spin projectors. Then both the fine term \(\sum_\mu V_\mu^{\rm f}\) and the coarse-plus-complement term \(I\sum_\mu V_\mu^{\rm coarse}I^\dagger+2Q\) have norm at most four. The second claim uses their separate \(P,Q\) blocks. Thus \(\|H_{n,s}-H_{n,1}\|\le8(1-s)\) uniformly in the gauge fields and refinement. The bound also follows with the chosen fermion boundary signs. [Craig, (172)–(173)](https://arxiv.org/html/2610.09093v1#A2)

For a self-adjoint one-particle perturbation \(D\) on \(rM\) modes, diagonalizing it shows

\[
\left\|d\Gamma(D)-\tfrac12\operatorname{Tr}(D)\right\|
=\tfrac12\sum_j|\lambda_j(D)|\le \tfrac12 rM\|D\|.
\]

The trace scalar does not affect minimizers. The centered many-body perturbation from \(s=1\) therefore has norm at most \(4rM(1-s)\). Suppose that at a coupling \(\lambda\) the endpoint Hamiltonian satisfies

\[
\mathbb H_{n,1,\lambda}-E_0(1,\lambda)\ \ge\
\kappa\,|N-N_{\rm ref}|
\]

for some endpoint ground charge \(N_{\rm ref}\). The variational principle with an endpoint ground as the trial state bounds the expectation of the left side in every ground state of \(\mathbb H_{n,s,\lambda}\) by \(8rM(1-s)\). Since \(\mathbb H_{n,s,\lambda}\) and \(N\) commute, every ground-charge sector lies within \(8rM(1-s)/\kappa\) of \(N_{\rm ref}\).

For the uncentered interaction compare \(\lambda_-=-3d\) to \(\lambda_+=-d\). The active excitation at \(\lambda_+\) is at least \((k+l)/2\), using \(2kl\le d(k+l)\). The analogous hole energy at \(\lambda_-\) is at least \((u+v)/2\). The spectator costs at least \(g_{\rm sp}\) per excitation, so the charge inequality holds with \(\kappa=\min(g_{\rm sp},1/2)\) at both couplings. The two reference charges differ by \(2dM\). Hence if \(1-s<\kappa d/(8r)\), the two endpoint ground-charge intervals are disjoint. Choose a fixed charge cutoff strictly separating them. The least energies below and above this cutoff are continuous in \(\lambda\), and their difference has strictly opposite signs at the endpoints. They coincide at an interior coupling, at which each side contributes a ground state of a different total charge.

For the centered interaction instead compare \(0\) to \(d\). The two reference charges differ by \(dM\), because the two endpoint ground occupations at \(\lambda=d\) each contain exactly \(d\) particles. At \(\lambda=d\) the local excitation cost is \(d-k-l+4kl/d\ge |k+l-d|\). For \(k+l\le d\) this is immediate, and for \(k+l\ge d\) it follows from \((d-k)(d-l)\ge0\), giving \(kl\ge d(k+l-d)\). At zero coupling the active cost is \(k+l\). Thus the same argument applies with \(\kappa=g_{\rm sp}\) and strict bound \(1-s<g_{\rm sp}d/(16r)\).

| Full-color background | Uncentered, crossing in \((-45,-15)\) | Centered, crossing in \((0,15)\) |
|---|---:|---:|
| Identity links | \(s>1-1/5184\) | \(s>1-1/5184\) |
| Admissible fields on the B.3 \(g_{\rm sp}\ge9/40\) domain | \(s>1-1/11520\) | \(s>1-1/23040\) |

These intervals are uniform in torus size and refinement. For each such finite torus and \(s\), the result certifies an exact closing of the many-body ground gap somewhere in the stated coupling interval. The crossing coupling can depend on the torus and the background. Away from \(s=1\), an infinite-volume transition at a common coupling and the classification of its phases remain open.

## First-order drift and delayed tunneling at the uncentered crossing

Choose the two child differences with separated support pairs, for example
\((-1,-1,-1,-1),(1,1,1,1)\) and
\((-1,-1,1,1),(1,1,-1,-1)\).
Any two distinct selected child labels differ in at least two coordinates modulo 3. Copies of the same label differ by a multiple of 3 in each coordinate. Consequently there is no fine nearest-neighbor hop between selected sites, including across cell and periodic boundaries. On the selected positive-chirality subspace, the compression of the fine Wilson operator is \(+3I\) and that of the endpoint operator is \(+I\). In particular, with \(P_{\rm act}\) denoting the one-particle active projection, \(P_{\rm act}(H_{\rm fine}-H_{n,1})P_{\rm act}=2P_{\rm act}\) for every background. [Craig, (172)–(173)](https://arxiv.org/html/2610.09093v1#A2)

Fix the finite torus, put \(t=1-s\) and \(D=H_{\rm fine}-H_{n,1}\), and let \(P_0\) be the many-body ground projector at \((s,\lambda)=(1,-2d)\). Its basis vectors are indexed by subsets \(S\subseteq\Lambda\) of fully occupied cells, with the fixed spectator ground tensor factor. In this basis

\[
P_0d\Gamma(D)P_0=c_{\rm sp}P_0
   +4d\sum_{S\subseteq\Lambda}|S|\,|S\rangle\langle S|.
\]

The diagonal is the trace of \(D\) in the occupied one-particle subspace of each Slater state. Each filled cell contributes \(2d\) modes with expectation \(+3-1=2\). An off-diagonal entry would require changing a local active occupation by \(2d\), which a single quadratic term cannot do. The interaction derivative \(\sum_x V_{{\rm u},x}\) has diagonal \(|S|\) on the same subspace. Thus the first-order splitting cancels on \(\lambda=-2d-4dt\).

In particular, for each fixed finite torus there is a finite constant \(K\) such that a ground crossing lies in
\[
[-2d-4dt-Kt^2,\,-2d-4dt+Kt^2]
\]
for all sufficiently small \(t>0\). Write \(V=\sum_x V_{{\rm u},x}\) and \(W=t(d\Gamma(D)-4dV)+\delta V\), with \(\delta=\pm Kt^2\). Take \(C=1+\|d\Gamma(D)-4dV\|\) and \(K>2C^2/g_{\rm sp}\). For small \(t\), \(\|W\|\le Ct\), the ground energy differs from its endpoint value by at most \(Ct\), and the resolvent on the complementary subspace in the Feshbach formula has norm at most \(2/g_{\rm sp}\). Thus the correction to \(P_0WP_0\) has norm at most \(2C^2t^2/g_{\rm sp}\). The compressed perturbation is a scalar plus \(\delta|S|\). The empty configuration minimizes it for \(\delta>0\) and the full one minimizes it for \(\delta<0\). Their Slater trial energies rule out every other charge sector as a ground sector, since every other compressed charge energy is higher by at least \(|\delta|\), more than the Feshbach correction. Charge sectors absent from \(P_0\) are excluded by invertibility of the complementary block at the ground energy. The separated ground charges on the two lines imply a crossing between them. Both \(K\) and the range of this second-order window may depend on the torus.

The same mechanism gives a selection rule for all orders. Expand the finite-volume Feshbach effective matrix around this critical endpoint in powers of \(t\,d\Gamma(D)\), with energy in a small neighborhood of the separated cluster. The unperturbed resolvent, \(P_0\), \(1-P_0\), and any onsite coupling retuning all commute with every local active number \(N_{x,a}+N_{x,b}\). Total charge is conserved by all terms, so the matrix element between \(S,S'\) is zero identically unless \(|S|=|S'|\). In the separated support construction, the active-to-active block of \(D\) is diagonal, so an insertion can change the occupation at only one active cell by one unit, through an active-to-spectator or spectator-to-active term. Distinct \(S,S'\) of equal size differ by a removal and an addition of at least one filled cell, giving an \(\ell_1\) distance of at least \(4d\) in local active charges. Hence the off-diagonal coefficients vanish below order \(4d\), including all orders through 59 in the \(15\)-color example. Whether the order-60 coefficient is nonzero remains open. [Feshbach projection within the operator-theoretic framework](https://doi.org/10.1016/S0022-1236(03)00057-0)

### Second-order shifts use one-particle spectral data

Let \(H_{\rm sp}\psi_p=\epsilon_p\psi_p\) be an orthonormal spectator eigenbasis at \(s=1\), and let \(\varphi_{x,j}\) range over the \(2d\) active modes at parent \(x\). The shift of the filled cell relative to the empty cell at second order is

\[
\eta_x=\sum_{j,p}\frac{|\langle\varphi_{x,j},D\psi_p\rangle|^2}{1+|\epsilon_p|}
             \left(\mathbf 1_{\epsilon_p<0}-\mathbf 1_{\epsilon_p>0}\right).
\]

For a finite torus the effective matrix through order two, at \(\lambda=-2d-4dt+\delta\) with \(\delta=O(t^2)\), is diagonal. Its entry for \(S\) is a common scalar plus \(\delta |S|+t^2\sum_{x\in S}\eta_x\), with a matrix remainder \(O_\Lambda(t^3)\) uniform for evaluation energies within \(O_\Lambda(t)\) of the unperturbed ground energy. Indeed, the second-order correction is the negative sum of intermediate squared amplitudes divided by their excitation energies. In an empty cell the only active transition brings a particle from a negative-energy spectator mode. In a full cell it takes a particle to a positive-energy spectator mode. Altering the cell by one particle or one hole costs exactly 1 at the unperturbed crossing, so the denominator is \(1+|\epsilon_p|\) in both cases. Spectator-only excitations contribute a common scalar. The active-to-active block contributes no excited states, and excited states from different active cells are orthogonal. The difference between the two onsite sums gives the displayed \(\eta_x\). Coupling retuning has no matrix elements from the ground subspace to its complement. The Feshbach resolvent differs from the unperturbed one by \(O_\Lambda(t)\) by the positive separation, which gives the remainder.

On a periodic identity-link torus translation symmetry makes all \(\eta_x\) equal to \(\eta_\Lambda\). There is then a crossing at
\[
\lambda=-2d-4dt-\eta_\Lambda t^2+O_\Lambda(t^3).
\]
To justify the crossing, choose \(\delta=-\eta_\Lambda t^2\pm K't^3\) with \(K'\) larger than twice the norm constant of the displayed remainder. At the actual ground energy, the effective matrix minus that energy is positive semidefinite with kernel in a ground-charge sector, by Schur reduction of the positive semidefinite full Hamiltonian minus its ground energy. Its least eigenvalue is therefore attained in the empty or full reference sector respectively for the two signs. The other sectors are excluded by their compressed energy differences and the norm bound, just as for the first-order window. Continuity in the coupling gives the result.

For one parent and periodic identity links, \(\eta_\Lambda=0\) for the corner fixture. The constant child subspace is invariant for the fine operator, hence has no coupling to the active modes. On the remaining spectator flat modes the denominator is 2. The two support sites of each active mode are at least four fine hops apart, so the outputs of the eight fine hops from each site have disjoint support. A Wilson hop from a chiral spinor has equally large positive and negative chiral parts, and the fine diagonal is removed by projecting off the active modes. The two spectator sums therefore cancel.

For two parents along each of the four axes with periodic identity links, the coarse Fourier characters instead have momenta \(p\in\{0,\pi\}^4\). Write \(k=|\{\mu:p_\mu=\pi\}|\). Each active mode uses child labels \(\sigma,-\sigma\), with each \(\sigma_\mu=\pm1\). At a coarse Fourier corner, both labels have the same spin-preserving hop contributions and their signed difference cancels. For a given axis the outward fine hop from \(\sigma_\mu\) acquires factor \(e^{ip_\mu\sigma_\mu}\) relative to the inward hop. With the opposite label's contribution subtracted, the spin-flipping part is proportional to \(\sigma_\mu(e^{ip_\mu\sigma_\mu}-1)\gamma_\mu\chi\), with common squared prefactor \(1/(2\cdot81\cdot16)\) from the two-site difference, the inclusion, and coarse Fourier normalization. Euclidean gamma anticommutation gives zero real cross terms, so the coarse Fourier component has squared norm \(2k/(81\cdot16)\) in negative chirality. For \(k\ge1\) it has coarse Wilson eigenvalue \(-(2k-1)\). The zero corner contributes zero. The complete fine hop vector still has balanced chirality, so its formal signed contribution with denominator 2 for all modes is zero, as in the one-parent case. Correct that denominator on the coarse modes from 2 to \(2k\). The exact result per active mode is
\[
\sum_{k=1}^4\binom4k\frac{2k}{81\cdot16}\left(\frac1{2k}-\frac12\right)
     =-\frac{17}{1296}.
\]
Thus for \(d=15\) the full local shift is \(-85/216\), giving a crossing at \(-30-60t+(85/216)t^2+O_\Lambda(t^3)\). The quadratic shift differs from the one-parent torus. [Craig, (173), (177), (179)](https://arxiv.org/html/2610.09093v1#A2)

The onsite shift itself has a limit along periodic identity-link tori whose side lengths all grow. For arbitrary coarse momentum let \(u_j(p)\) be the unnormalized Fourier transform of the coarse vector \(I^\dagger H_{\rm fine}\varphi_{0,j}\). The balanced fine hop calculation still applies. The coarse correction then expresses \(\eta_\Lambda\) as the normalized momentum sum of
\[
\sum_j\left\langle u_j(p),
\left[\frac{\gamma_5}{2}-H_{\rm coarse}(p)|H_{\rm coarse}(p)|^{-1}
              (1+|H_{\rm coarse}(p)|)^{-1}\right]u_j(p)\right\rangle.
\]
Here \(u_j\) is a trigonometric polynomial and the bracket is continuous by the coarse free gap. The sum converges to the normalized Brillouin-zone integral. The fixed-torus perturbation remainder has volume-dependent constants, so this limit of the quadratic coefficient does not give an infinite-volume crossing curve.

## Replay

Run the following from the repository root. The checker evaluates the exact occupation spectra and multiplicities at all three regimes of each model, including the crossing and both sides close to it. It verifies the local inequalities used in the finite-torus crossing argument, the reported rational bounds on \(1-s\), and the separated support fixture and rational Fourier sums for the drift calculation.

~~~sh
python3 -B research/verification-representations/dobrushin/geometry/phase_verify.py
~~~

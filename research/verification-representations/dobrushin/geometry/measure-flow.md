# Finite-scale interacting transgression

On the common admissible domain, the construction below gives an exactly
compatible hierarchy of interacting vacuum lines, an exact finite
curvature and holonomy comparison, and a boundary-corrected sum. The
resulting current on the original lattice has exponential bounds on each
fixed order of original-link derivatives. The geometric line used here
is the relative many-body vacuum line.

## Compatible and uniformly gapped endpoints

Let \(E_n\) be Craig's one-particle space in the transported numerical
coordinates and \(P_{\chi,n}=(1+\gamma_5)/2\). Craig's projector in his
comparison is the **positive** spectral projector of \(H_{n,s}\).
Choose \(-d\Gamma(H_{n,s})\) as the free auxiliary Hamiltonian. Its
unique Fock ground state is the wedge of the positive one-particle
states. With \(+d\Gamma(H_{n,s})\), the occupied band at zero interaction
would be negative and its curvature would have the opposite sign.
[Craig v1, (16), (65)–(66), and (72)](https://arxiv.org/html/2610.09093v1)

Use the same two distinct spin orbitals \(a,b\) at each site, with
all \(d_R=15\) colors of \(\mathbf{10}\oplus\bar{\mathbf 5}\). For
\(N_{x,a}=\sum_{c=1}^{15}c^\dagger_{x,a,c}c_{x,a,c}\), define
\(V_n=\sum_x\lambda_{n,x}N_{x,a}N_{x,b}\) on the level-\(n\)
Fock space. The \(\lambda_{n,x}\) are real parameters independent of
the links. The normalized product \(N_{x,a}N_{x,b}/225\) has norm one.
Both densities are invariant under the unitary color action at \(x\).
For the isometry \(I_n:E_n\hookrightarrow E_{n+1}\) of (65) let
\(\iota_n\) be the CAR embedding determined by
\(\iota_n(c^\dagger(f))=c^\dagger(I_nf)\). Set
\[
\mathbb H_{n,s,r}(U)=-d\Gamma(H_{n,s}(U))
  +r[(1-s)V_{n+1}+s\iota_n(V_n)],\qquad (s,r)\in[0,1]^2.
\]
All interaction terms are inside a parent block in these coordinates.
The interaction coefficients may vary with the site and level. The
copied gauge action \(g_{n+1}I_n=I_ng_n\) makes this a gauge-covariant
family with a representation on each ambient numerical Fock space
independent of \(U,s,r\).
[Craig v1, Proposition 6.1 and (89)–(92)](https://arxiv.org/html/2610.09093v1)

The mixed terms permit a uniform quantitative threshold. For the
geometry and finite tori in the [B.3 certificate](../../craig/comparison.md),
take the original plaquette bound \(\varepsilon\le1.12\times10^{-8}\)
and parent tori of lengths at least three. This gives one-particle
\(g=9/40\); the paired hopping perturbation under the parent Lipschitz
weight is at most \(4(e^\kappa-1)\). At a fine-density vertex the
active orbitals in a parent block are the \(2\cdot15\cdot81=2430\)
fine orbitals. At a copied-density vertex the \(30\) orbitals
\(I_ne_{x,\ell,c}\) are orthonormal. For either family, an assigned
incoming field identifies the orbital's spin and color and, in the
fine family, its child, leaving at most \(15\) ways to choose the
other spin orbital's color. Different vertices can use either family.
Each family's orthonormality within a parent is all that is needed
for the incoming sum. In particular one can keep the copied vectors
as orbitals rather than expanding each across its \(81\) children.

Use the weighted imaginary-time estimate of [the onsite proof](../onsite/README.md)
with \(m=\rho=1/200\) and \(\kappa=1/30\). That estimate uses the
absolute spectral gap and paired hop norm, so it applies to nontrivial
links, to \(-H_{n,s}\), and to arbitrary fixed unit parent orbitals
at the source. If \(L_\mathrm{act}\) is an orthonormal active family
in each parent, its cardinality replaces the factor \(2\) in the
squared weighted spatial Cauchy–Schwarz bound. With
\[
\delta=4\left(\kappa+\frac{\kappa^2}{2(1-\kappa/3)}\right),\quad
R=g-\rho-\delta,\quad h=\kappa-m,
\]
both families therefore have
\[
\alpha^2\le2430\,(1/h+h)^4\,\frac{27g}{8R^3}<(2200000)^2,\qquad
K\le\frac{g-\rho}{g-\rho-8m/(1-m)}<\frac54 .
\]
Here \(\alpha\) sums the incoming active modes and integrates time
over one period. \(K\) bounds any one weighted propagator entry
between fixed unit parent orbitals. These constants do not require
translation invariance.

At an unmarked tree vertex, the incoming mode sum already uses
\(\alpha\). The partner color costs at most \(15\) and its three
remaining slots give the same falling-factorial count as in the
onsite proof. Sum the fine and copied weights using
\((1-s)+s=1\). The absolute expansion ratio is at most
\[
q=\frac{27}{4}\,15\,(2200000)\sup_{n,x}|\lambda_{n,x}|
\le \frac{891}{1000}
\quad\text{when }\sup_{n,x}|\lambda_{n,x}|\le4\cdot10^{-9}.
\]
The latter is \(9\cdot10^{-7}\) for the norm-one interaction.
The time exponential of rate \(\rho=0.005\), together with continuity
of the finite-dimensional energy eigenvalues along \(r\) from \(0\),
gives a simple ground state with gap at least \(0.005\) for every
\(s,r,U,n\) in this domain. This is the same finite-volume
continuation argument as in De Roeck–Salmhofer's Theorem 3.
[De Roeck–Salmhofer, Theorems 3 and 6](https://arxiv.org/html/1712.00977v2)

At \(s=0\) the ground state is the level-\(n+1\) ground state. At
\(s=1\) split \(E_{n+1}=I_nE_n\oplus K_n\). Under the graded Fock
tensor decomposition the even operator \(\iota_n(V_n)\) acts on
the first factor. The complement Hamiltonian is exactly
\(-d\Gamma(\gamma_5|_{K_n})\), with its fixed positive-chirality
vacuum line \(L^+_{K_n}\). The full ground line is thus
\(\iota_n(L_{n,r})\otimes L^+_{K_n}\). The reference
\(\mathcal R_{n+1}=\det\operatorname{ran}P_{\chi,n+1}\) has the
same complement factor \(L^+_{K_n}\), so it cancels against its dual
in the relative line. All these tensor maps are fixed in the
transported numerical bases, so the endpoint identification
preserves the projector connections without an extra connection
term. This is the interacting counterpart of Craig's (72).

## The coupling–refinement square

Let \(\Pi_{n,s,r}\) be the rank-one ground projector. The curvature
form of its relative line, in the fixed ambient coordinates of
Craig's comparison, is
\[
\Omega_n^{\rm tot}=i\,\operatorname{Tr}
  (\Pi_{n,s,r}\,d\Pi_{n,s,r}\wedge d\Pi_{n,s,r}).
\]
The fixed reference contributes zero differential curvature. This
form is closed, since differentiating \(\Pi^2=\Pi\) makes \(d\Pi\)
off-diagonal and a product of three off-diagonal blocks has trace
zero. Define the one-forms and scalar
\[
\begin{aligned}
B_n^r &=\int_0^1 \Omega_n^{\rm tot}(\partial_s,\cdot)\,ds,\\
A_n^r &=\int_0^r \Omega_{n,\mathrm{lev}}(\partial_u,\cdot)\,du,\\
C_n^r &=\int_0^1\!\int_0^r
       \Omega_n^{\rm tot}(\partial_s,\partial_u)\,du\,ds.
\end{aligned}
\]
Here \(\Omega_{n,\mathrm{lev}}\) is on the coupling and original
links for the single level-\(n\) Hamiltonian. Via the endpoint
identifications it is the \(s=1\) restriction of
\(\Omega_n^{\rm tot}\), and \(\Omega_{n+1,\mathrm{lev}}\) is its
\(s=0\) restriction. All variations act on the original links.

At fixed \(r\), write \(\Omega_{n,\mathrm{lev}}^r\) for the
field-field part and \(\mathcal T_n^r\) for the projector
return phase. Closure and the cylinder holonomy calculation give
\[
d_U B_n^r=\Omega_{n,\mathrm{lev}}^r-\Omega_{n+1,\mathrm{lev}}^r,
\qquad
e^{i\oint_\gamma B_n^r}
=\frac{\mathcal T_n^r(\gamma)}{\mathcal T_{n+1}^r(\gamma)}.
\]
The cylinder itself exists for every closed admissible loop,
including noncontractible ones. Its boundary orientation is
coarse minus fine, giving the same sign as (74).
[Craig v1, Lemma 5.1 and (74)–(75)](https://arxiv.org/html/2610.09093v1#S5)

The \((u,s,U)\) component of closure, with the arguments ordered
as \((\partial_u,\partial_s,\eta)\), gives
\(\partial_u\Omega(s,\eta)-\partial_s\Omega(u,\eta)
=d_U[\Omega(s,u)](\eta)\). Thus the mixed square has the
exact identity
\[
\boxed{B_n^r-B_n^0=A_n^r-A_{n+1}^r+d_U C_n^r.}
\]
It follows for every finite cutoff \(N\) that
\[
\boxed{
\sum_{n=0}^{N-1}(B_n^r-d_U C_n^r)+A_N^r
=\sum_{n=0}^{N-1} B_n^0+A_0^r .}
\]
The correction removes exact derivatives on the links and retains
an explicit fine-endpoint one-form. The finite holonomies also obey
\(e^{i\oint_\gamma A_N^r}=\mathcal T_N^r(\gamma)/\mathcal T_N^0(\gamma)\).
Thus the boundary-corrected sum has the free fine relative line
as its only unresolved return phase, with precisely the estimates
proved by Craig on his admissibility domain. The bare sequence
\(\sum_n B_n^r\) requires control of \(A_N^r\) and \(d_U\sum_n C_n^r\)
in addition. This distinction is absent if one only compares
Chern numbers.

## An exponentially local correction on the original lattice

At level zero, \(V_0\) is link-independent in the numerical
coordinates and \(d_{e,a}\mathbb H\) is supported on the endpoints
of the tested original link \(e\). Every ordered higher variation
of this insertion also has this support, or is zero when it involves
a different link. On a finite torus a simple gapped ground state
allows the spectral identity
\[
\Omega_{0,\mathrm{lev}}(\partial_u,d_{e,a})
=-2\,\operatorname{Im}\int_0^\infty
t\,\langle V_0(t);d_{e,a}\mathbb H\rangle_0\,dt .
\]
The sign follows from \(i\operatorname{Tr}\Pi[d\Pi,d\Pi]\)
and the ground-line matrix elements with denominator
\((E_j-E_0)^2\). Volume-uniform higher link derivatives of this
expression can be bounded with the following multipoint
version of the same tree estimate.

For \(k\ge2\) fixed-time, even local insertions with support
\(X_i\) and time \(t_i\), expand the **connected** time-ordered
cumulant about the free state. It is the \(k\)-source derivative
of the logarithm of the generating function, as in (62)–(63);
the connected BKAR forest identity retains trees on all
\(p+k\) labeled vertices. The determinant bound by one follows
from chronological trace Hölder with Gram-vector replicas.
Choose insertion 1 as the root and cut the unique incoming edge
of each other external root, leaving \(k\) anchored components.
The \(k-1\) cut edges cost \(K^{k-1}\); the other \(p\) edges
integrate all interaction vertices, respecting the same
incoming-mode bounds. The tree's total spatial and circular time
lengths bound each root-to-insertion separation. Operators
in a common external support can enter and leave at different
sites of that support. In the following use each external
support is one site or a bond, so each such intermediate
passage costs at most one unit of spatial length. There are
at most \(k-2\) such passages on a path between two external
vertices, and no extra time length. Hence the full weight bounds
each distance from the root support to another external support,
up to \(e^{m(k-2)}\).

For external monomial degrees \(d_1,\dots,d_k\), the degree count
via Prüfer words gives a factor
\[
\frac{(p+k-2)!}{p!}\!
\left(\prod_i d_i\right)
[z^{\,p+k-2}](1+z)^{3p+\sum_i(d_i-1)} .
\]
It is obtained by taking a factor \(d_i\binom{d_i-1}{j}\)
for a fixed external vertex with \(j+1\) incident edges,
and \(\binom 3j\) for an integrated interaction vertex after
the incoming sum. Evaluating the nonnegative generating
polynomial at \(z=1/2\) and summing \(p\) proves a
weighted coefficient bound
\[
K^{k-1}\,2^{k-2}\,(k-2)!\,(1-q)^{-(k-1)}
\prod_i\mathcal B(O_i),
\qquad
\mathcal B(O)=\sum_j|w_j|\,d_j(3/2)^{d_j-1},
\]
with the above possible support-passage factor, where \(O\)
has normal-ordered monomial coefficients \(w_j\).
The extra roots add only polynomial factors in \(p\);
the convergence ratio \(q\) stays the same.
[De Roeck–Salmhofer, Theorem 6 and `4.1](https://arxiv.org/html/1712.00977v2)
· [Abdesselam–Rivasseau forest formula](https://arxiv.org/abs/hep-th/9409094)

Differentiate the finite-temperature correlation before taking
the ground-state limit. Each link variation either hits a
local current insertion, or adds one integrated current to the
connected cumulant by Duhamel differentiation of the logarithmic
generating function. A term from differentiating a current is
supported on that same original link. Decompose \(V_0\) into
its onsite terms \(V_z\) and root the cumulant at \(e\).
If \(D=\max_i d(e,e_i)\) for the tested derivative links,
the total spatial length, including intermediate bond passages,
is at least \(D\) and at least \(d(e,z)\). Use half the
spatial weight for each. Then
\(\sum_z e^{-m d(e,z)/2}\) is volume-uniform. Terms with a
derivative placed directly on the root involve the same link
\(e\); derivatives not at \(e\) occur among the other current
insertions. Each external time circular distance from zero
is at most the total time length, so split the time weight
among the \(k-1\) non-root external times. The integrations
over those times are uniformly finite, including the factor
\(t\) of the \(V_z\) insertion on \(0\le t\le\beta/2\).
The Gibbs correlations converge to the ground correlations
on any fixed time set at fixed volume. On a compact local
parameter patch the finite-dimensional positive gap also
gives convergence of their link derivatives there. The same
weighted bound controls the time tails uniformly.

As a result, for every fixed derivative order \(j\) there is
an admissibility- and volume-uniform constant \(C_j\) such that
\[
|d_{e_1,a_1}\cdots d_{e_j,a_j} A_0^r(d_{e,a})|
 \le C_j\,\sup_x|\lambda_{0,x}|\,
          e^{-(m/2)\max_i d(e,e_i)} .
\]
For \(j=0\) use \(D=0\). The underlying link functions at
level zero depend on their single represented original links,
so their fixed-order derivative norms are uniformly bounded
by compactness of \(SU(5)\). This is an on-admissible-domain
derivative locality bound. An off-domain extension and a
decomposition into Craig's uniformly local coefficient
shells are separate requirements.

## Relative connection, covariance, and anomaly scope

Assume the original field lies in the common domain of the
free measure construction and the B.3 gap certificate. Let
\(\Psi^0(U)\) be Craig's global equivariant section of the
original relative line there. Transport it in the original-level
coupling \(u\) by the Kato equation
\(\partial_u\Psi=[\partial_u\Pi,\Pi]\Psi\) on the ground factor,
leaving the reference factor fixed. This is smooth and
gauge-equivariant because \(g\) acts by a fixed unitary on
the numerical Fock space and the ODE is unique. The radial
connection coefficient vanishes, so
\[
\mathfrak L_{\mathrm{vac}}^r=\mathfrak L^0+A_0^r .
\]
Equivalently this is the boundary-corrected cutoff limit
above. It has the correct curvature and return phase for
the interacting relative vacuum line on every closed
admissible loop. Chern classes of the line are preserved by
the gapped homotopy.

For the infinitesimal gauge vector \(v_\omega=-\nabla\omega\)
let \(\mathbb G_n=d\Gamma(G_n)\), where \(G_n\) is Craig's
copied anti-Hermitian one-body gauge generator. Applying
\(\operatorname{Tr}(\Pi[X,[\mathbb G_n,\Pi]])
=\operatorname{Tr}(\mathbb G_nX)\) and differentiating along
\(u\) gives
\[
A_n^r(v_\omega)=i\,\operatorname{Tr}[(\Pi_{n,r}-\Pi_{n,0})\mathbb G_n].
\]
The fixed reference gives the same expectation at both
ends; its eigenvalue under the gauge representation is zero
infinitesimally, since the copied \(SU(5)\) generators are
traceless on the completely filled reference spin-color
blocks. Thus \(\mathfrak L_{\mathrm{vac}}^r(v_\omega)\)
equals the gauge moment of the relative interacting vacuum
line, using Craig's free divergence at \(r=0\).
When \(r>0\), the first term is measured by the interacting
one-particle **density matrix** through
\(\langle d\Gamma(G_n)\rangle\). The original chiral
Grassmann measure uses the **overlap projector** and its
specified Weyl action. An identification with an interacting
chiral integration prescription would require an additional
definition and anomaly matching theorem. Craig's unmodified
trace cancellation does not itself control the new density
matrix or the fine-cutoff gauge moment.
[Craig v1, (90)–(95), `9](https://arxiv.org/html/2610.09093v1)

## Exact diagnostic: the gap does not freeze loop phases

For three fermionic modes \(a,b,p\), let
\[
\mathbb K_r(\theta)=-2n_p+
e^{i\theta}c_a^\dagger c_b+e^{-i\theta}c_b^\dagger c_a+r n_p n_a,
\qquad 0\le r\le3/2 .
\]
The quartic term is invariant under \(e^{i\theta n_a}\),
and the full Hamiltonian is equivariant along this circle.
The ground state is in the \(n_p=1,\ n_a+n_b=1\)
sector with energy \(-2+(r-\sqrt{r^2+4})/2\); the gap is
\((\sqrt{r^2+4}-r)/2\ge1/2\). In the periodic gauge
\(e^{i\theta n_a}\Omega_r(0)\) the Berry connection equals
\(-\langle n_a\rangle_r d\theta\), where
\(\langle n_a\rangle_r=(1-r/\sqrt{r^2+4})/2\).
The return phase at \(r=0\) is \(-1\), and at \(r=3/2\) is
\(e^{-2\pi i/5}\); the derivative of the density at \(r=0\)
is \(-1/4\). Therefore even arbitrarily small nonzero
quartic perturbations can change the loop phase while the
gap persists. This is an algebraic \(U(1)\) diagnostic of
the role of the coupling correction, rather than a statement
about the additional \(SU(5)\) color cancellations.

From the repository root, run
`python3 -B research/verification-representations/dobrushin/geometry/measure_verify.py`
for the constants, the low-order multi-root counts and the
finite diagnostic.

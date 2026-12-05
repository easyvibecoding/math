# Notes from the December 2, 2026 research sweep

English · [繁體中文](README.zh-TW.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.24851167)

## Width-two ReLU verification

The full interval admits polynomial-time verification, and the radix-four digit set gives NP-completeness even with the digit count in binary. Version 2 also covers reachability between explicitly described rational polyhedra and unary-bounded iteration. The manuscript states the Lean coverage and proves the remaining algorithm and bit-complexity claims. [Zenodo v2](https://doi.org/10.5281/zenodo.24747196) · [Zenodo v1](https://doi.org/10.5281/zenodo.24745254) · [Proofs and exact replays](https://github.com/easyvibecoding/math/tree/16bf7aa6c6fd0ab4cd50a04dbd300140f728e267/research/width-two-relu)

## Integer two-hidden-layer \(2\operatorname{MAX}_7\)

Brunck et al. settle the unrestricted-real-weight depth question, so the previous MAX13 search was stopped. Cheng's arithmetic question remains whether \(2\operatorname{MAX}_7\) has an integer realization with two hidden layers and zero biases. The paper gives a chain certificate for \(6\operatorname{MAX}_7\) and a mod-three separation for the specified finite pair-max dictionary. Its Theorem 18 and Proposition 19 identify the order-three class whose vanishing over all integral directions would settle the problem. [Brunck et al., v2](https://arxiv.org/abs/2610.28587v2) · [Cheng, Sections 5–8](https://arxiv.org/html/2611.27018v1#S5)

The public arXiv source tar lists only the LaTeX paper, bibliography, class, bibliography style and packaging manifest. The named supplement is absent and its arXiv ancillary URL returned HTTP 404. The two published certificates therefore lack an independent replay here. No later primary paper located by searches for Cheng's title, arXiv identifier and dyadic MAX7 gave the full integer answer.

An independent replay of the public Rueß et al. rational MAX7 certificate succeeded. The 57 orbit representatives give a raw denominator of 30,240. Collecting repeated pair maxima and identical primitive hinge forms in that representation reduces the denominator to 5,040. All 287 mixed-sign hinge forms cancel on the sorted cone, and symmetry extends the exact linear identity to the full domain. This verifies one rational representation and its integer multiple. The arithmetic question at multiplier two remains open. [Pinned Rueß et al. certificate](https://github.com/kilianar/max-relu-certificates/blob/8eccc53a9ce1111b8abd8b5443864373d9aa1301/certificates/certificate_7_3.json)

```sh
max7_certificate=$(mktemp)
curl -fsSL 'https://raw.githubusercontent.com/kilianar/max-relu-certificates/8eccc53a9ce1111b8abd8b5443864373d9aa1301/certificates/certificate_7_3.json' -o "$max7_certificate"
shasum -a 256 "$max7_certificate"
python3 -B research/four-problem-screening-2026-12-02/replay_ruess_max7.py "$max7_certificate"
```

The expected SHA-256 is `b79aaaf423187cf5aaa51c9272799bf36198759dd018a1a286716cce7b1b53be`.
The same exact replay checks the separate six-input certificate. Its four orbit representatives reduce from a raw denominator of 1,440 to 180 in this decomposition. Both replayed denominators retain a factor of three. [Pinned six-input certificate](https://github.com/kilianar/max-relu-certificates/blob/8eccc53a9ce1111b8abd8b5443864373d9aa1301/certificates/certificate_6_2.json)

There is a limitation on transferring the finite character to the full model. Every finite collection of rational sample points admits a two-hidden-layer, zero-bias integer network whose values agree with MAX7 at those points. Rescale to integer sample points. For each primitive oriented sample ray \(v\), Bézout coefficients give an integer linear form \(b_v\) with \(b_v(v)=1\). Fix an index \(p\) with \(v_p\ne0\) and put
\[
 S_v(x)=\sum_{j\ne p}|v_p x_j-v_j x_p|,
 \qquad g_v(x)=\sigma(b_v(x)-C_v S_v(x)).
\]
Choose the integer \(C_v\) greater than the absolute value of \(b_v\) on every sample. At any integer sample off the line of \(v\), \(S_v\ge1\), so \(g_v=0\). On a positive multiple \(c v\) it is \(c\), and on a negative multiple it is zero. The first hidden layer computes the signed parts of \(b_v\) and of the \(n-1\) penalty forms. A single second-layer neuron computes \(g_v\). Parallel copies and the integer output coefficients \(\operatorname{MAX}_7(v)\) match MAX7 on the whole sample set. Positive homogeneity transfers the result back to the original rational samples.

In particular, any finite mod-three character that evaluates to \(1\) on MAX7 has a nonzero pairing with at least one integer two-hidden-layer network. This applies even when a character averages finite orbits. It leaves Cheng's finite-dictionary separation intact and directs a global proof toward the relative kernel or another invariant beyond point evaluations. As a control, the interpolation on \(e_1,e_2\) in \(\mathbb R^2\) can fail at \(e_1+e_2\). The global \(2\operatorname{MAX}_7\) question remains open here.

### The top quotient has no finite sample separator

For a rational sample ray \(v\), replace the sum of absolute penalties by
one linear form \(\ell_v\) that vanishes on \(v\) and is nonzero on every
nonparallel sample. Choose \(\ell_v=\sum_j B^j L_{vj}\), where
\(L_{vj}(x)=v_p x_j-v_j x_p\) for \(j\ne p\), using any consecutive
indexing of these \(d-1\) forms. On the primitive integral samples,
choose \(B>1+\max_{j,x}|L_{vj}(x)|\). If any summand has a nonzero
coefficient, the highest nonzero digit dominates the lower ones,
so the form does not vanish. Write \(b(v)=1\) and pick \(C\) larger
than every sample value of \(|b|\). A gate now has the support-function
identity
\[
  \sigma(b-C|\ell_v|)
  =\max\{b,C\ell_v,-C\ell_v\}-\max\{C\ell_v,-C\ell_v\}.
\]
The two supports are a lattice triangle of dimension at most two
and a lattice segment. Their vertices are the integer coefficient
vectors of the displayed forms. As in the point interpolation,
this gate vanishes at all other oriented sample directions and
equals \(1\) at \(v\).

Summing these differences with coefficients equal to the integer
target value on each primitive sample ray matches that target
at every selected lattice point, provided the target is positively
homogeneous and integral on lattice points. In particular the
reduced MAX7 function \(f_6(x)=\max(0,x_1,\ldots,x_6)\) can be matched
in \(\mathcal V_{\mathbb Z}\cap\mathcal L_2\). Any mod-three functional
using finitely many lattice evaluations and annihilating the
lower-dimensional remainders must therefore annihilate \(f_6\).
This holds for all finite point-evaluation functionals on Cheng's top
quotient, including combinations of finite orbit averages.
The replay tests the new triangle–segment interpolant on the same
64 rational point values as the network interpolant. [Cheng, Section 7.2](https://arxiv.org/html/2611.27018v1#S7.SS2)

### Arbitrary finite sets of oriented rays

Rationality of the samples is unnecessary for existence. For distinct oriented real rays \(u,v\), choose an integer linear form \(L_{uv}\) strictly negative at a representative of \(u\) and strictly positive at a representative of \(v\). For linearly independent representatives a real linear form can be prescribed these two values independently. Opposite rays are separated by any form nonzero on the shared line with the correct sign. The strict inequalities survive rational approximation and denominator clearing. Thus \(P_u=\sum_{v\ne u}\sigma(L_{uv})\) vanishes near \(u\) and is strictly positive at every other center. For a linear piece \(q_u=x_i\) with \(i\) maximizing at \(u\), the two second-layer gates \(\sigma(q_u-C P_u)-\sigma(-q_u-C P_u)\) agree with \(q_u\) at \(u\) and vanish at the other centers for large integral \(C\). Encode \(q_u\) in the first layer by its two signed parts. Summing these subnetworks matches MAX7 on every selected ray, including the origin by homogeneity.

For \(N\) rational samples in dimension \(d\), the earlier arithmetic construction uses at most \(2dN\) first-layer units and \(N\) second-layer units. Clearing denominators in each vector, computing its primitive direction and using extended gcd give weights of polynomial bit length in the input description. Thus a finite table of exact samples cannot certify the known odd-multiplier lower bound against the entire architecture, even for this efficient family of interpolants. [Depth lower bound with a missing prime](https://arxiv.org/abs/2502.06283v2)

### Local neighborhoods

The point interpolation statement strengthens to finite local patching for directions whose local functions already have two-hidden-layer integer realizations. Let \(u\) be a primitive ray center and reuse \(b_u,L_{uj}\) from the point proof, with \(b_u(u)=1\) and \(L_{uj}(x)=u_p x_j-u_j x_p\). Build a first-layer penalty
\[
 P_u(x)=\sigma(-b_u(x))+\sum_{j\ne p}
  \bigl[\sigma(M L_{uj}(x)-b_u(x))+\sigma(-M L_{uj}(x)-b_u(x))\bigr].
\]
At \(u\), every ReLU input in this penalty is strictly negative. At each other oriented sample center \(v\), \(P_u(v)\ge1\) if \(M> \max_v|b_u(v)|\). This includes the opposite ray, which is detected by \(\sigma(-b_u)\). Replace every second-layer preactivation \(a(x)\) of the local network at \(u\) by \(a(x)-C P_u(x)\), with \(C\) large enough that all such gates are strictly inactive at the other centers. The penalty vanishes on an open neighborhood of \(u\) and continuity gives zero contributions on neighborhoods of the other centers. Adding the guarded networks gives the prescribed finite family of local functions. The executable demonstrates the construction with local germs of \(2\operatorname{MAX}_7\) involving at most two tied maxima. For more ties the same patching argument applies when an exact local formula is supplied.

At an all-tied input \(u=t(1,\ldots,1)\), matching \(2\operatorname{MAX}_7\) on an open neighborhood is equivalent to global representation. Indeed, the one-sided directional derivative of any integer two-hidden-layer ReLU network is also realized by an integer two-hidden-layer zero-bias network. At each gate the derivative is the linear preactivation derivative, its positive part, or zero according as the original preactivation is positive, zero, or negative. Represent the linear case as the difference of the two nonnegative ReLUs with opposite preactivations. At the all-tied input the target's derivative is precisely \(2\operatorname{MAX}_7(h)\) for every direction \(h\). Thus finite point-value tests and finite tests with known local formulas leave the all-tied germ as a separate exact obstruction.

### A fixed first layer fits every compatible finite table

The [working note](finite-interpolation.pdf) proves a stronger finite-data theorem. The same \(2d\) coordinate ReLUs \((\sigma(x_j),\sigma(-x_j))\) suffice as the first layer for every finite choice of distinct oriented rays and prescribed integral linear forms near them. Each ray uses four second-layer units. For rational point labels, normalize nonzero inputs to positive multiples of primitive lattice vectors. The full feasibility test checks the zero label at the origin, integral normalized labels, and agreement along each oriented ray. The fixed first width \(2d\) is optimal for universally fitting such compatible tables. On a positive orthant a fixed coordinate layer becomes linear, so any subsequent sum of ReLU hinges has a constant gradient jump on each hinge line. A three-way maximum has both a kink and a smooth part on the same line. This gives a global negative control for the fixed family. [Related rank criterion for injective ReLU layers](https://jmlr.org/papers/v23/21-0282.html)

The Lean file checks the four-gate identity, finite assembly under the separating bounds, and positive scaling of one integer layer. The manuscript proves existence of the separating forms, the bit complexity and the two lower bounds. The exact replay checks 64 maximum values, 180 linear values and derivatives, two feasible rational tables and three infeasible tables with the fixed first layer.

Another failed global separator is normalized volume modulo three in dimension six. Complementary coordinate tetrahedra \(P,Q\) have normalized six-volume zero, and their Minkowski sum has normalized six-volume \(6!/(3!3!)=20\). Thus the mod-three volume does not respect addition of support functions in this dimension. The volume argument of Averkov, Hojny and Merkert instead uses additivity in a prime-power dimension. [Averkov, Hojny and Merkert, Sections 2–3](https://arxiv.org/html/2502.06283v2#S3)

Run the standard-library exact controls with the following command from the repository root.

```sh
python3 -B research/four-problem-screening-2026-12-02/max7_samples.py
```

With the repository's dependencies and Lean version installed, run
`lake env lean -DwarningAsError=true research/four-problem-screening-2026-12-02/AxisLinearPatches.lean`
to verify the formal lemmas.

## Complex qutrit strong satisfiability

The dimension-three classification is now a separate preprint. The finished proof uses a concrete 117-variable rank-one template with four rank-monotone steps and a Hermitian realness gadget. The original compactness argument was useful for finding the target and can be replaced by this explicit construction. [Zenodo](https://doi.org/10.5281/zenodo.24746047) · [GitHub and Lean](https://github.com/easyvibecoding/math/tree/8147fcea85133b351e5f3beee2d08028446b3865/research/qutrit-satisfiability)

## Rank-three PSD completion with unit diagonal and zero edge entries

A connected 4-regular, clique-number-three restriction is existential-real complete, also for exact rank three. The variable-copy chains bound the degrees, and octahedral fillers preserve feasibility while making every degree exactly four. At maximum degree three the only obstruction is a K4 component. The complement of C7 supplies a smallest infeasible 4-regular K4-free example. [Zenodo](https://doi.org/10.5281/zenodo.24746617) · [GitHub and Lean](https://github.com/easyvibecoding/math/tree/7ea966642d990731ca0bcf60fe374308d228fc4e/research/degree-four-psd)

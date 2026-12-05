# Periodic completion of locally admissible gauge fields

[繁體中文](README.zh-TW.md) · [Working note (PDF)](note.pdf) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854199)

Local assignments of gauge links on a rectangular patch can be completed on the **same** periodic lattice with the same maximum plaquette error, provided each restricted axis contains at most half of its period. Full periodic axes may be copied verbatim. The half-period condition is sharp for cylinders, even with nonabelian completions allowed. This supplies a geometric input for upgrading derivative bounds over admissible backgrounds to a decomposition into smooth coefficients of finitely many independent link variables.

## Smooth completion at exactly the same admissibility threshold

Let the lattice be a product of cyclic coordinates of periods at least three. Specify group-valued oriented links in a product patch, each of whose axes is either the full circle or a consecutive closed arc of $m$ edges. Reverse orientation inverts the assigned group element. On a restricted axis of period $L$, rotate its initial vertex to $0$ and set

$$
 f(k)=\min\{k,m,L-k\},\qquad 0\le k\le L .
$$

If $2m\le L$, then $f(0)=f(L)$, $f(k)=k$ on the input arc, and consecutive values differ by at most one. Use the periodic identity on a full axis and take the coordinatewise product $F$ of these maps. Complete an ambient link by the value of its image link, the inverse for a reversed image, and the identity if it collapses. Each completed link is thus a smooth function of at most one input matrix. The completion agrees with the input on the whole patch.

An elementary plaquette varies in exactly two coordinates. If an axis step collapses, its boundary maps to an edge and its reversal. Its holonomy is the identity. Otherwise it maps to one input plaquette. Changing the start of the boundary word conjugates the product and reversing orientation inverts the product. Consequently, if $G\subseteq U(N)$, each completed plaquette error $\|I-P\|$ is zero or the error of an input plaquette, for the operator norm or any unitarily invariant norm. All input plaquettes are reproduced, so the supremum is exactly preserved. The same statement holds for any group error function invariant under conjugation and inversion and vanishing at the identity. No logarithms, choice of gauge, or division by the number of sites enter the construction.

More generally, a proper arc of $m<L$ edges can be retraced along its complementary arc in steps of size at most $q=\max(1,\lceil m/(L-m)\rceil)$. Pull an ambient link back to the corresponding straight input path. Each ambient plaquette then maps to a rectangle of size at most $q_iq_j$ in directions $i,j$, where $q_i=1$ on a full axis. A rectangle holonomy is an ordered product of conjugates of the constituent plaquette holonomies, by cancellation of internal edges. Telescoping the product of unitary factors gives ambient plaquette error at most $q_iq_j\epsilon$ when every input error is at most $\epsilon$. The fold with $2m\le L$ is the case $q=1$.

## Sharp obstruction on the same torus

Suppose the patch wraps the transverse circle of period $M$ and occupies $m$ out of $L$ horizontal edges, with $L/2<m<L$. For **any** completed unitary field, write $W_x$ for the transverse Wilson loop based at row zero of column $x$. Across one column, let $H_y$ be the horizontal link and $V_y,V'_y$ the old and new transverse links. The plaquette is $P_y=H_yV'_yH_{y+1}^{-1}V_y^{-1}$. The target transverse loop conjugated by $H_0$ is $\prod_y(P_yV_y)$. Replacing each $P_yV_y$ by $V_y$ changes the product by at most $\sum_y\|I-P_y\|$, since all other factors are unitary. Hence

$$
 \big|\|W_{x+1}-I\|-\|W_x-I\|\big|\le M\epsilon.
$$

Take all horizontal input links equal to $I$ and set the transverse link at $x$ equal to $A^x$, with $A=\mathrm{diag}(e^{i\alpha},e^{-i\alpha},1,\ldots)$. This is an $SU(N)$ patch for any $N\ge2$. Each specified plaquette equals $A$. The two end loops are $I$ and $A^{mM}$, so the missing strip could satisfy the same error bound only if

$$
 2|\sin(mM\alpha/2)|\le (L-m)M\,2|\sin(\alpha/2)|.
$$

For sufficiently small nonzero $\alpha$, the left-to-right ratio tends to $m/(L-m)>1$. Thus the obstruction occurs at arbitrarily small error, even if the putative extension is allowed to be fully noncommuting. More generally, $m/(L-m)$ is a lower bound on any uniform multiplicative error allowance on such strips. The preceding completion bound shows this factor is optimal whenever that ratio is an integer.

The exact $3\times3$ witness has $m=2$ and eigenvalues $u,\bar u$ for $A$, with $u=(9999+200i)/10001$. All six prescribed plaquettes have squared operator error $4/10001$. The last column permits squared total Wilson-loop change at most $36/10001$. The prescribed change is exactly $14390401887904001440000/1000600150020001500060001$, which exceeds that budget.

## Transfer to smooth supported coefficients

This step is conditional on a uniform exterior comparison for the coefficient under study. Let $b(U)$ be a smooth scalar function of globally admissible fields at a given scale, associated with a fixed root site. Use a fixed basis of the Lie algebra and write $D_{\boldsymbol K}$ for each ordered tuple of left-invariant input-link derivatives. Suppose that, uniformly over the volume, the following estimates hold for each fixed tuple length $\ell$, a scale factor $a_h$, and some common $\eta>0$.

1. The sum over all tuples of $\sup_U|D_{\boldsymbol K}b(U)|$ is at most $C_\ell a_h$. Restricting this sum to tuples with any index outside radius $s$ improves it by $e^{-\eta s}$.
2. If $U,V$ agree on all links with endpoints in the radius-$s$ cube, the sum over derivative tuples within radius $s/2$ of $\sup_{U,V}|D_{\boldsymbol K}b(U)-D_{\boldsymbol K}b(V)|$ is at most $C_\ell a_h e^{-\eta s}$. Here the supremum for each term is over those agreeing globally admissible pairs. An empty tuple is included at order zero.

For each integer $r\ge1$, on an axis with $L\ge4r$ take the centered $2r$-edge arc and otherwise take the whole periodic axis. The resulting nested product patches $S_r$ contain every link whose endpoints lie in the radius-$r$ cube and lie within radius $2r$. The number of their links and plaquettes is $O((1+r)^d)$. Take the completion map $E_r$ above on the **same** ambient torus. For each locally admissible $W$ on $S_r$, the fields $E_r(W)$ and $E_{r-1}(W|_{S_{r-1}})$ are both globally admissible and coincide on $S_{r-1}$. Define the $r$-th difference by subtracting their $b$-values, taking just $b(E_1(W))$ when $r=1$.

The chain rule splits its summed derivatives into two classes. The terms with all differentiated ambient links in the radius-$(r-1)/2$ cube use the same unchanged link coordinates in both completions, so estimate 2 applies. A term with an outside ambient derivative uses estimate 1 for each completion. To bound the total multiplicity, observe that each ambient output depends on a single input link by identity, inversion, or a constant. Every term of the iterated chain rule is indexed by an ambient tuple of length at most $\ell$ and a partition of at most $\ell$ differentiation slots. Each nonempty collection of slots feeding an ambient derivative must use the unique input coordinate of that ambient link. Derivatives of inversion in the chosen invariant basis are uniformly bounded on the compact group. Thus summing over input tuples introduces a factor depending only on $\ell,G$, even when a single input link is copied to many ambient links. In particular, derivatives up to order $\ell$ have summed supremum $O(C'_\ell a_h e^{-\eta(r-1)/2})$, with the base term controlled by estimate 1.

Choose a slightly stricter target admissibility threshold. Multiply each difference by a product of smooth plaquette cutoffs equal to one near the stricter domain, each supported strictly inside the domain for the estimates. The cutoff product extends the result by zero to independent $G$ inputs on $S_r$. Such an individual cutoff exists by compactness and smooth separation on $G$. Its derivatives have summed cost at most a fixed polynomial in the number of plaquettes, by the product rule and the four-link dependence of each plaquette. This preserves exponential summability in the support radius with a fixed reduced rate at every fixed derivative order. On the stricter globally admissible domain the sum equals $b(U)$: all cutoffs are one, the differences telescope, and every axis eventually becomes a full axis. This argument uses plaquette-only admissibility and may change the sector or a specified global boundary holonomy when either is required in addition.

## Relation to Craig and prior work

- Craig, Appendix B.3, obtains the free gap on fields specified in a neighborhood while retaining all output sites. Appendix C.5 then constructs the original smooth extension from finite polynomial terms and plaquette cutoffs. The reflection argument is an alternate geometric input at the level of a whole gauge field on a product patch. It avoids a compressed spectral calculation and supplies a separate sharp obstruction for overly wide strips. [Craig, Appendices B.3 and C.5](https://arxiv.org/html/2610.09093v1)
- Standard lattice reflection also reverses link orientation using group inversion. For example, the early link-reflection positivity argument uses that symmetry for Wilson's action. The claim here concerns retraction onto a patch and preservation of a pointwise plaquette bound for each assignment. [Osterwalder–Seiler, *Gauge field theories on a lattice*](https://doi.org/10.1016/0003-4916(78)90039-8)
- A gap and finite range give the exterior-comparison hypothesis for local one-particle resolvent observables by the standard weighted resolvent bound. The missing step for the weakly interacting Craig comparison current is verifying estimates 1 and 2 in this precise sum-of-suprema form for every pair of admissible fields agreeing in the interior. An existing special radial-patch comparison gives a route via marked covariance differences, but the completion theorem itself supplies neither a many-body gap nor these exterior estimates. [Hernández–Jansen–Lüscher](https://arxiv.org/html/hep-lat/9808010v2) · [De Roeck–Salmhofer](https://arxiv.org/html/1712.00977v2)

## Replay

```sh
python3 -B check_reflection.py | diff -u reflection-results.json -
```

The checker uses exact rational unit quaternions and covers 2,959 ambient plaquettes in six cases, with translated orbits, full axes, plateaus, an axis contracted to one vertex, and a flat gauge control. It also checks the strict rational Wilson-loop obstruction. The checker verifies the finite instances and the written argument supplies the general theorem.

Lean 4 verifies the one-axis fold and its necessary return-path bound, all nine plaquette orientation and collapse cases, and preservation of every admissibility test invariant under conjugation and inversion. From the repository root run **lake env lean -DwarningAsError=true research/value-ranked-extensions-2026-12-03/craig/ReflectPlaquette.lean**. The proof uses standard axioms only. The coordinate product, analytic transfer, and general strip obstruction are written arguments.

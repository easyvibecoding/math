# Exact predicates and bounded softmax envelopes

English · [繁體中文](exact.zh-TW.md)

The existing neural-circuit study uses the exact identity
$(A'-A)(V'-V)$ for a fixed-input head's routing-by-value interaction.
Its continuation can create interactions of its own and the shared-edit
study's polynomial extension matches specified binary ablation endpoints.
Here the input parameter ranges continuously, and the objective is a
decision about activations, class probabilities, or a scalar attention
output. [Existing head and continuation analysis](../../neural-circuits/paper.tex) · [Shared-edit analysis](../../neural-circuits/shared-edits.tex)

## Exact ReLU baseline

Over the real numbers,
$$
y=\max(0,t)
\quad\Longleftrightarrow\quad
\exists s,r\; y=s^2,\quad y-t=r^2,\quad sr=0.
$$
The squares enforce $y\ge0$ and $y\ge t$. If $s=0$, then $y=0$
and $t\le0$. If $r=0$, then $y=t\ge0$.
Conversely, choose $(s,r)=(\sqrt t,0)$ when $t\ge0$
and $(s,r)=(0,\sqrt{-t})$ when $t\le0$.
Both choices give $(0,0)$ at the tie. An equivalent square-free
description is $y\ge0,\ y\ge t,\ y(y-t)=0$. Both encodings use
constant-size constraints per gate. The size of the encoding leaves
open the cost of solving the combined network constraints.

## Exact ordering and fixed-threshold predicates

Write $\sigma(t)=1/(1+e^{-t})$ and $p_i(z)=e^{z_i}/\sum_j e^{z_j}$
for finite logits. For each allowed attention position, the softmax
denominator is strictly positive. Masked positions can be removed from
the sums with at least one position remaining. These identities follow
from strict monotonicity of the real exponential.

| Predicate | Equivalent condition |
|---|---|
| $\sigma(a)\ge\sigma(b)$ | $a\ge b$ |
| $\sigma(t)\ge\tau$ for $0<\tau<1$ | $t\ge\log(\tau/(1-\tau))$ |
| $p_i(z)\ge p_j(z)$ | $z_i\ge z_j$ |
| $p_i(z)\ge c\,p_j(z)$ for fixed $c>0$ | $z_i-z_j\ge\log c$ |
| $p_1(z)\ge\tau$ for two classes and $0<\tau<1$ | $z_1-z_2\ge\log(\tau/(1-\tau))$ |
| $p_i(z)\ge\tau$ for $n$ classes and $0<\tau<1$ | $\sum_{j\ne i}e^{z_j-z_i}\le (1-\tau)/\tau$ |

The ordering equivalences preserve ties. Strict comparisons use the
corresponding strict inequalities. For two classes the identity is
$p_1(z)=\sigma(z_1-z_2)$. The threshold $1/2$ is the zero logit-gap
test. Thresholds other than $1/2$ supply a fixed logarithmic cut,
which an implementation must represent exactly or enclose rigorously.
The sigmoid range is $(0,1)$, as is each softmax coordinate with at
least two allowed positions. With one allowed position the coordinate
is identically one.

For the earlier routing-by-value rank bound, a routing difference has
zero sum across its $T$ allowed positions. Hence an interaction matrix
of the form $(\Delta A)(\Delta V)$ has rank at most $T-1$ for one
output position and a fixed linear readout. This bound is attained in
the unrestricted finite-logit head model. Use uniform routing $p$ and
routes $p+\delta(e_i-e_T)$ for $1\le i<T$, with
$\delta=1/(2T)$. Their probabilities are positive. Logits equal to
their componentwise logarithms realize the routes. Test value changes $e_j$
for $1\le j<T$ to obtain the interaction table $\delta I$.
This argument uses a fixed set of allowed positions and stays at the
head output. [Existing rank bound](../../neural-circuits/paper.tex)

## Exact attention with integer multiples of a shared logit

Use the softmax weighted sum from Vaswani et al., Eq. (1), at one query
position and take scalar readout values $v_i$.
[Vaswani et al., Eq. (1)](https://proceedings.neurips.cc/paper_files/paper/2017/file/3f5ee243547dee91fbd053c1c4a845aa-Paper.pdf#page=4)

With logits $(t,0,-t)$, values $(1,0,1)$, and $u=e^t>0$,
$$
F(t)=\frac{u^2+1}{u^2+u+1},\qquad
F(t)-\frac23=\frac{(u-1)^2}{3(u^2+u+1)}.
$$
Thus $F(t)\ge 2/3$ is equivalent to $(u-1)^2\ge0$.
Equality holds exactly when $t=0$.

Now take $z_i(t)=a_it+b_i$ for integers $a_i$, put
$c_i=e^{b_i}>0$ and $a_0=\min_i a_i$. Cancel the positive common
factor $u^{a_0}$ in the numerator and denominator. Then
$$
D(u)=\sum_i c_i u^{a_i-a_0}>0,\qquad
N(u)=\sum_i c_i v_i u^{a_i-a_0},\qquad
F(t)\ge\theta
\quad\Longleftrightarrow\quad
H(u):=N(u)-\theta D(u)\ge0.
\tag{1}
$$
Each comparison direction, including strict comparison and equality,
is preserved. For an existential statement about the output itself,
$D(u)y=N(u)$ is also exact on the transformed domain. The same
derivation handles rational slopes by choosing a common positive
denominator $q$ and substituting $u=e^{t/q}$.

If the offsets are common, their positive factor cancels. If the
relative offsets to a fixed reference $b_{\rm ref}$ have known
algebraic exponentials $e^{b_i-b_{\rm ref}}$, and $v_i,\theta$ are
algebraic, (1) is an explicit polynomial over algebraic numbers. Each named algebraic constant can
be specified by a rational polynomial and an isolating interval.
Arbitrary known real offsets give a symbolic identity with real
coefficients and require a representation of those coefficients to
obtain a computable exact certificate.

Preserve the image of the parameter domain under the substitution.
All real $t$ corresponds to $u>0$, and the domain
$[\log A,\log B]$ for $0<A\le B$ corresponds to $[A,B]$.
A given interval of real $t$ endpoints can introduce nonalgebraic
bounds when transformed. Extra constraints expressed in both $t$
and $u$ must preserve the relation $u=e^t$ unless they too have
been transformed. For algebraic coefficients over an algebraic
interval, isolating the roots of $H$ and testing the sign on the
intervening intervals gives an exact certificate. Treat the
identically zero polynomial separately, and check endpoints and
roots for strict inequalities.

Group equal exponents before certification and drop terms whose
combined coefficient is zero. A nonzero polynomial with $r$ remaining
terms has at most $r-1$ distinct positive roots, regardless of its
degree. Divide by the lowest power of $u$, which is positive on the
domain. This makes one term constant. Differentiation leaves $r-1$
terms, and induction with Rolle's theorem bounds the roots of the
normalized polynomial. The base case has one nonzero constant term.
This bounds the number of positive roots to isolate in principle.
The bit complexity of exponents, coefficients, and isolation data
still matters.

For a subsequent scalar affine readout $g(F)=aF+b$, the same
positive denominator gives the test $aN+(b-\theta)D\ge0$.
If converting the readout threshold into a bound on $F$, a
negative $a$ reverses the comparison and $a=0$ gives the constant
test $b\ge\theta$. A polynomial continuation in the transformed
variables supports explicit denominator clearing with positive powers
of $D$. A ReLU continuation supports the exact gate constraints
above. An activation elsewhere in the untransformed real input must
be justified in its own coordinate domain. [Existing continuation identity](../../neural-circuits/paper.tex)

## Obstruction for the real sigmoid graph

Suppose the graph of the real sigmoid on a nonempty open interval
were definable by finitely many pure polynomial constraints, including
any finite number of quantified auxiliary real variables. Quantifier
elimination over real closed fields makes that graph semialgebraic.
Any point in this graph must lie on the zero set of one of the
nonzero polynomials appearing in a quantifier-free description.
Otherwise all the tested signs are constant on a neighborhood, so the
graph would contain an open ball. The product of the finitely many
nonzero polynomials therefore gives a nonzero $P(t,y)$ vanishing on
the graph. [Tarski's quantifier elimination](https://www.jstor.org/stable/jj.8501420)

Let $d=\deg_y P$. The polynomial
$$
Q(t,X)=(1+X)^dP\left(t,\frac{X}{1+X}\right)
$$
is nonzero, since the rational substitution for $y$ has inverse
$X=y/(1-y)$. Writing $Q(t,X)=\sum_{j=0}^{M}q_j(t)X^j$ with
$q_M\ne0$, the identity $\sum_j q_j(t)e^{jt}=0$ on the input
interval extends to all real $t$ by real analyticity. Divide by
$e^{Mt}$ and take $t\to+\infty$. Every term of degree below $M$
in $X$ tends to zero, so $q_M(t)\to0$, which contradicts
$q_M$ being a nonzero polynomial. This rules out a finite
semialgebraic lift even on a bounded interval of positive length.
It applies to binary softmax via $p_1(t,0)=\sigma(t)$ and to the
$n$-class graph with $n\ge2$ via
$p_1(t,0,\ldots,0)=\sigma(t-\log(n-1))$.
The obstruction concerns the graph in the original real coordinates
and leaves the exact predicates above valid.

## Rational envelopes for general finite logits

Let $B\ge0$ be rational and choose an integer $m\ge0$ with
$m+2>B$. For $0\le x\le B$, define
$$
S_m(x)=\sum_{j=0}^{m}\frac{x^j}{j!},\qquad
R_m(B)=\frac{B^{m+1}}{(m+1)!}\frac{1}{1-B/(m+2)}.
$$
After the first omitted term, consecutive terms of the Taylor series
have ratio at most $B/(m+2)$. The geometric sum then proves
$S_m(x)\le e^x\le S_m(x)+R_m(B)$.
For $-B\le x\le0$, take the reciprocals at $-x$ in reverse
order. The resulting lower and upper envelopes $L(x),U(x)$ have
width at most $R_m(B)$ throughout $[-B,B]$, since
$S_m(-x)\ge1$ on the negative half. The common positive lower bound
is $1/(S_m(B)+R_m(B))$. Each rational input uses exact rational
arithmetic.

For a logit interval $[\ell_i,h_i]\subseteq[-B,B]$, monotonicity
gives $E_i^{\rm lo}=L(\ell_i)\le e^{z_i}\le
U(h_i)=E_i^{\rm hi}$. The softmax coordinate obeys
$$
\frac{E_i^{\rm lo}}{E_i^{\rm lo}+\sum_{j\ne i}E_j^{\rm hi}}
\le p_i\le
\frac{E_i^{\rm hi}}{E_i^{\rm hi}+\sum_{j\ne i}E_j^{\rm lo}}.
\tag{2}
$$
The derivatives in the positive exponent variables have the matching
signs, increasing in $E_i$ and decreasing in other coordinates.
Exact exponentials of the input endpoints therefore give the sharp
coordinate bounds on an independent logit box. Rational endpoints
in (2) preserve soundness for any coupled set inside the box.
Writing $\delta_i=E_i^{\rm hi}-E_i^{\rm lo}$ and
$L_\Sigma=\sum_i E_i^{\rm lo}$, the difference between the two
bounds in (2) is at most
$$
\min\!\left\{1,\frac{\sum_i\delta_i}{L_\Sigma}\right\}.
$$
Indeed, each absolute partial derivative of
$E_i/\sum_j E_j$ is at most $1/L_\Sigma$ on the positive box.
For pointwise exponential approximation with logits fixed,
$\delta_i\le R_m(B)$, yielding the uniform width bound
$R_m(B)(S_m(B)+R_m(B))$. The same rule bounds sigmoid via two logits.
A common logit shift leaves softmax unchanged, so it may be used to
enforce a smaller certified $B$.

For a fixed threshold on the scalar readout, enclose
$H(z)=\sum_i(v_i-\theta)e^{z_i}$ directly. Choose $E_i^{\rm lo}$
for the lower bound on terms with positive coefficient and
$E_i^{\rm hi}$ for terms with negative coefficient. Exchange their
roles for the upper bound. Zero coefficients can be removed.
The width is $\sum_i|v_i-\theta|\delta_i$.
A lower bound $\ge0$ certifies the weak universal inequality on
the box. To refute it, an admissible point with upper bound $<0$
suffices. A bound straddling zero leaves the decision open.
For $B=1,m=4$, the reproducible constants are
$S_4(1)=65/24$, $R_4(1)=1/100$, and
$S_4(1)+R_4(1)=1631/600$.
Related primary work optimizes convex and concave relaxations for
softmax and affine/interval transformers for sigmoid. The elementary
rational envelopes here are intended for exact checking of declared
bounds. [Wei et al., AISTATS 2023](https://proceedings.mlr.press/v206/wei23c.html) · [Singh et al., POPL 2019](https://files.sri.inf.ethz.ch/website/papers/DeepPoly.pdf)

## A zero-margin regression case

On any $[0,h]$ with $h>0$ for the three-position example, taking the
logits independently gives the box
$[0,h]\times\{0\}\times[-h,0]$.
The box contains $(0,0,-h)$, with output
$(1+e^{-h})/(2+e^{-h})<2/3$. The true tied model has its minimum
$2/3$ at $t=0$. The same bound failure occurs on $[-h,0]$.
Even when the exponent endpoints are exact, a finite interval partition
using only independent-logit boxes has this loss on any nontrivial
cell adjoining zero. The identity $(u-1)^2\ge0$ closes the boundary
case exactly. This supplies a failure of an interval abstraction on a
single head. The separate scaling experiments measure enumeration and
certificate costs.

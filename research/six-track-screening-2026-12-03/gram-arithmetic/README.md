# Arithmetic parameters for planar Gram cycles

English · [繁體中文](README.zh-TW.md)

For a single cycle with unit diagonal, consider ordinary rational
correlations whose two possible edge phases lie in a known
Gaussian-prime catalog. If the catalog has size $k$, exponent recovery
followed by dynamic programming gives an XP algorithm in $k$ with
polynomial running time for every fixed $k$. The problem is
$\mathrm{W}[1]$-hard in $k$ even in this explicit rational model.
Bounding the largest per-edge exponent $\Delta$ along with $k$ gives an
FPT algorithm. Bounding $\Delta$ alone still leaves NP-hardness at
$\Delta=1$.

[Working note](note.pdf) · [Source](note.tex) ·
[Exact solver and bounded checks](verify.py) · [Replay receipt](verification.json) ·
[Lean weighted balancing identity](ArithmeticBalance.lean)

## Known input and related results

The rank bound is *at most* two and the realizing vectors are real.
Their planar Gram coordinates are rational on the subfamily treated
here. The input specifies a real rational correlation on each cycle
edge. Fix a catalog of distinct odd rational primes
$p_j=a_j^2+b_j^2$ and their associated Gaussian primes
$\pi_j=a_j+i b_j$, $1\le j\le k$. The catalog is given, or the first
$k$ primes congruent to $1$ modulo $4$ and their splits are fixed
canonically. The promise is that each of the two unit phases over an
edge correlation belongs to the group
$$
\langle i,w_1,\ldots,w_k\rangle,
\qquad w_j=\pi_j/\overline{\pi_j}.
$$
The edge phase exponents are recovered from the input. Complex numbers
here encode planar **real** vectors.

The existing manuscript proves NP-completeness for ordinary explicit
rational entries on one cycle and uses Gaussian prime valuations.
The phase replay explains why independent sign choices on different
cycles are insufficient for general graphs. Eisenberg-Nagy, Laurent
and Varvitsiotis give the signed-cycle test and discuss the bit-length
obstacle in Remark 3.1. Laurent, Mascarin and Telen's Remark 2.7 and
equation (16) relate rank-two completions to the cycle polynomial and
its algebraic hypersurface. The arithmetic question here concerns
parameterized complexity of an exact zero query on an implicit
polynomial family. [Existing cycle manuscript](../../rank-two-psd-completion/paper.tex) ·
[Three-path phase obstruction](../../verification-representations/phases/README.md) ·
[Eisenberg-Nagy, Laurent and Varvitsiotis](https://arxiv.org/pdf/1203.6602) ·
[Laurent, Mascarin and Telen](https://arxiv.org/html/2605.02484v1)

## Decode the catalog coordinates

Let $c=A/D$ be the specified reduced fraction, with $D>0$.
Compute $B=\sqrt{D^2-A^2}$ by integer square root and check the equality.
Then $z=(A+iB)/D$ is the canonical phase with nonnegative imaginary
part, and the other phase is its conjugate. If the square check fails
or $c$ is out of range, this decoder rejects the input.

Each catalog phase has a unique expression
$z=i^t\prod_j w_j^{e_j}$ with $t\in\mathbb Z/4$.
Indeed the Gaussian-prime valuations at $\pi_j$ and
$\overline{\pi_j}$ give $e_j$ and $-e_j$. Clearing the denominator
writes the expression as
$$
\frac{
i^t\prod_j\pi_j^{2\max(e_j,0)}
\overline{\pi_j}^{\,2\max(-e_j,0)}
}{
\prod_j p_j^{|e_j|}
}.
$$
The Gaussian numerator at each $p_j$ contains at most one of the two
prime factors of $p_j$. Thus no rational prime divides the denominator
and both numerator coordinates. This identifies their common
denominator with $D$, since $A/D$ was already reduced. Hence
$|e_j|=v_{p_j}(D)$, found by dividing only by catalog primes.
For a nonzero exponent its sign is positive when $\pi_j$ divides
$A+iB$ and negative when $\overline{\pi_j}$ divides it. Divisibility
checks multiplication by the conjugate followed by divisibility of
both integer coordinates by $p_j$. The last division by the product
of the recovered free powers must leave one of $1,i,-1,-i$ and gives
$t$. The code checks this last condition and the remaining denominator.
All exponents have magnitude at most $\log_2 D$, so arithmetic after the
catalog is known has polynomial bit cost. Discovering the prime
catalog from completely unstructured denominators is a separate
preprocessing question.

## Upper bounds and the torsion component

Planar unit vectors on an oriented cycle may be written as unit complex
numbers. Ratios telescope around the cycle. Conversely, a sequence of
ratios closing to one gives all vertex coordinates by multiplying from
the starting ratio $1$. Thus a solution chooses signs $\sigma_\ell$ with
$$
\sum_{\ell=1}^n \sigma_\ell (e_\ell,t_\ell)=0
\quad\text{in }\mathbb Z^k\times\mathbb Z/4.
$$
Starting from the identity, a dynamic program adds either sign of the
next vector. Its number of states in any layer is at most
$4\prod_{j=1}^k(2R_j+1)$ where $R_j=\sum_\ell |e_{\ell,j}|$.
For each state the two transitions use $O(k+1)$ integer operations.
The post-decoding bit running time is
$O(n\prod_j(2R_j+1)\operatorname{poly}(k,\log L))$, where $L$ is
the total explicit input bit length. Since $\sum_j R_j\le L$, this
gives $L^{O(k+1)}$ and polynomial time for each fixed $k$.
The modular coordinate matters even at $k=0$. Three zero correlations
give three quarter-turns, whose signed exponent sum is odd.

When the catalog is supplied or can be constructed in polynomial time
in the input bit length, there is also an FPT bound in the number $d$
of distinct types
$(e_\ell,t_\ell)$. For each type $u$ of multiplicity $N_u$, use an
integer $x_u$ between $0$ and $N_u$ to count negative signs. Impose
$$
\sum_u(N_u-2x_u)e_u=0,\qquad
\sum_u(N_u-2x_u)t_u=4y
$$
with one additional integer variable $y$. This integer program has
$d+1$ variables. Fixed-variable integer programming gives
$f(d)L^{O(1)}$ with an input-independent polynomial exponent.
In particular $d\le 4(2\Delta+1)^k$ for
$\Delta=\max_{\ell,j}|e_{\ell,j}|$, using $\Delta=0$ for an empty catalog.
The executable checks the grouped constraints by enumeration on small
fixtures and uses the dynamic program for its exact solver. The
theoretical FPT bound uses the integer programming theorem.
[Lenstra, Integer Programming with a Fixed Number of Variables](https://doi.org/10.1287/MOOR.8.4.538)

## Why each parameter by itself is insufficient

Ganian, Klute and Ordyniak show that Multidimensional Subset Sum is
$\mathrm{W}[1]$-hard in its dimension $k$ even when all entries are unary.
For vectors $v_1,\ldots,v_m$ and target $b$, append
$v_*=\sum_\ell v_\ell-2b$. Encode these $m+1$ integer vectors as the
phases $\prod_j w_j^{v_{\ell,j}}$ with no inserted torsion. Write the
real parts explicitly. Add four zero correlations to complete the
cycle. In a closing product globally conjugate the signs, if needed,
to fix the balancing exponent's sign to $-1$. If $S$ consists of the
negatively signed item phases, the remaining free exponent is
$2(b-\sum_{\ell\in S}v_\ell)$. It is zero exactly for a subset sum
solution. In that case choosing $i$ on all four zero edges closes the
torsion coordinate. Conversely the zero edges cannot alter the free
coordinates. Canonicalization may invert a phase, which only swaps
its two available signs. [Ganian, Klute and Ordyniak, Lemma 3](https://doi.org/10.1007/s00453-020-00758-8)

The total exponent magnitudes, including those of $v_*$, are at most
$2\sum_\ell\|v_\ell\|_1+2\|b\|_1$. The bit cost of writing each rational
phase is logarithmic in the catalog primes times its total exponent
magnitude. The unary source pays that magnitude, so the translation
is parameterized polynomial time even in the explicit
fraction representation. The catalog and its generation depend only
on $k$. The same output admits a rational Gram witness of rank at most
three. Realize the phase path in the first two coordinates, from
$p=(1,0,0)$ to $q$, and close it by the path $q,e_3,p,e_3,p$.
Each return edge is orthogonal. Thus the rank-at-most-two query is
$\mathrm{W}[1]$-hard even under a supplied rank-at-most-three witness.
In particular the construction lies in the ordinary cycle elliptope.

For the $\Delta=1$ hardness, start with restricted Exact Cover by
3-Sets in which each element occurs in exactly three triples.
Use the incidence vectors of the triples and target the all-ones
vector. The balancing vector is all ones and every other exponent
vector is binary. The same reduction gives NP-hardness. For this
unparameterized reduction, the first $k$ split primes have polynomial
magnitude in $k$ by the fixed-progression prime bound used in the
existing manuscript, so the catalog may be constructed by trial
division and sum-of-squares enumeration in polynomial time.
[Gonzalez, §3 and Appendix A](https://www.cs.columbia.edu/~verma/classes/uml/ref/clustering_minimize_intercluster_distance_gonzalez.pdf#page=5) ·
[Existing cycle manuscript, explicit bit analysis](../../rank-two-psd-completion/paper.tex)

The succinct model with binary exponents has a different threshold.
Even one fixed generator $w_1$ of infinite order encodes PARTITION
when the input provides $w_1^{a_\ell}$ by giving each $a_\ell$ in binary.
The phase closes exactly when a signed sum of the $a_\ell$ is zero.
Padding by identity phases handles fewer than three edges. Writing the
same correlations explicitly can require denominators $5^{a_\ell}$,
whose bit length grows linearly in $a_\ell$. This accounts for the
difference between binary-exponent hardness and polynomial time in the
explicit length at $k=1$. [Karp, Reducibility Among Combinatorial Problems](https://doi.org/10.1007/978-1-4684-2001-2_9)

## Replay and scope

Run from the math repository root with Python 3.10 or later and the pinned
Lean toolchain.

~~~sh
track=research/six-track-screening-2026-12-03/gram-arithmetic
python3 -B "$track/verify.py" --check "$track/verification.json"
python3 -B "$track/verify.py" --generators 1 -- -3/5 -3/5 1
lake build RankTwoPSDCompletion
lake env lean -DwarningAsError=true "$track/ArithmeticBalance.lean"
~~~

The receipt checks 196 canonical round trips, 100 cycles against direct
rational phase multiplication and a grouped multiplicity oracle, 69
subset-sum instances with a rational three-dimensional witness, and two
opposite outcomes at $\Delta=1$. Lean checks the scalar weighted
balancing identity used coordinatewise in the reduction. The Gaussian
arithmetic, bit model and complexity transfers have written proofs above.

A positive certificate needs one sign bit per edge. Multiplying edge
phases along the path gives rational planar coordinates whose common
denominator divides $P=\prod_\ell D_\ell$. Their bit length is
$O(\log P)$. On any chosen signing, a nonclosing product has real
part $A/P<1$. Since the product has modulus one, its squared distance
from $1$ is $2(1-A/P)\ge 2/P$. This gives a data-dependent gap to
verify a **signing** and is checked by the direct oracle on the tested
nonclosing products. There is no uniform positive phase gap even for
one generator. A subsequence of positive powers of an infinite-order
unit phase approaches $1$ by the pigeonhole principle. The triangle with correlations
$(\Re(w_1^r),1,1)$ has residual $|w_1^r-1|>0$ for every $r>0$.

Approximate completion under perturbations of the entries and
deciding higher-rank feasibility remain separate questions.

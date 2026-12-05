# Directional diameter bounds for multi-failure response codes

[繁體中文](README.zh-TW.md) · [Zenodo v2](https://doi.org/10.5281/zenodo.24854198)

For the binary response model below, the minimum number of deterministic codes has order \(2^n/n^s\). The leading lower constant comes from a structural theorem on a single code class. The upper bound uses radius-one coverings and a decoder that records a split between allowed deletions and additions.

## Setting

Continue the binary version of the public chain in [A Failure Threshold for Hidden Weights in Planar Graphs](https://doi.org/10.5281/zenodo.24766938). Each cell has a hidden weight \(3\) or \(4\), represented by a subset \(A\subseteq[n]\) of the weight-four cells. Each finite numerical response is a public additive term plus \(|S\cap A|\), with \(|S|\le r\). Every \(S\) of size at most \(r\) can be queried. This covers the fixed-terminal distance and the total spanning forest weight, separately or together. Reachability and any component count are public. The encoder is deterministic and the estimate may be real.

Fix \(s=\lfloor 2\epsilon\rfloor\ge1\) and assume \(r\ge s+1\). Two inputs \(A,B\) can share a code exactly if their **asymmetric distance**
\[
d_{\mathrm a}(A,B)=\max(|A\setminus B|,|B\setminus A|)
\]
is at most \(s\). Indeed the largest query difference in each direction is the corresponding difference size truncated at \(r\). A pairwise compatible class admits one decoder: use the midpoint of its minimum and maximum responses, evaluated separately for each query and output. These facts were established in the previous working note.

Write \(M_s(n)\) for the smallest number of response codes in the stated regime. Once \(r\ge s+1\), the feasible code classes and hence this minimum depend only on \(n,s\).

**Theorem 1 (Response-code bounds).** For any fixed integer \(s\ge1\) and \(r\ge s+1\), as \(n\to\infty\),
\[
 (2^s\lfloor s/2\rfloor!\lceil s/2\rceil!-o(1))\frac{2^n}{n^s}
 \ \le\ M_s(n)\ \le\
 ((s+1)s^s+o(1))\frac{2^n}{n^s}.
\]
The sharper lower constant comes from a structural result about a single class. Its capacity bound for a class meeting the middle ranks is asymptotically attained. The constants of the whole cover remain apart for \(s\ge2\).

## The structure of a large class

For a center \(C\) and nonnegative integers \(u,v\) with \(u+v=s\), put
\[
 B_{u,v}(C)=\{X\subseteq[n] : |C\setminus X|\le u,\ |X\setminus C|\le v\}.
\]
Every pair in \(B_{u,v}(C)\) has asymmetric distance at most \(s\), by splitting each directed difference at \(C\).

**Theorem 2 (Structure of a code class).** Every nonempty family \(\mathcal F\) of asymmetric diameter at most \(s\) lies, apart from \(O_s(n^{s-1})\) members, inside one \(B_{u,v}(C)\). For fixed \(s\), if \(\mathcal F\) contains a set whose size differs from \(n/2\) by at most \(\lceil n^{3/4}\rceil\), then
\[
 |\mathcal F|\ \le\ (1+o(1))\frac{n^s}{2^s\lfloor s/2\rfloor!\lceil s/2\rceil!}.
\]
The leading coefficient is attained by \(B_{\lfloor s/2\rfloor,\lceil s/2\rceil}(C)\) with \(|C|=\lfloor n/2\rfloor\).

**Proof.** Let \(d\le s\) be the actual diameter, with the singleton case immediate. Choose \(A,B\in\mathcal F\) with \(|A\setminus B|=d\). Put \(I=A\cap B\), \(P=A\setminus B\), \(Q=B\setminus A\), and \(O=[n]\setminus(A\cup B)\). For \(X\in\mathcal F\), set \(U_X=I\setminus X\), \(V_X=X\cap O\), \(R_X=X\cap(P\cup Q)\) and \(u_X=|U_X|,\ v_X=|V_X|\). In \(|A\setminus X|\le d\), the term from \(P\) is \(d-|X\cap P|\). This yields \(u_X\le |X\cap P|\). In \(|X\setminus B|\le d\), the term from \(P\) is \(|X\cap P|\). This yields \(v_X\le d-|X\cap P|\). Thus \(u_X+v_X\le d\). The core \(P\cup Q\) has size at most \(2d\).

Members with \(u_X+v_X\le d-1\) have at most \(d-1\) free-coordinate changes and contribute \(O_d(n^{d-1})\). If there is a member with \(u_X+v_X=d\), fix one such \(X\). For another member \(Y\) with \(u_Y+v_Y=d\), suppose \(U_X\cap U_Y=V_X\cap V_Y=\varnothing\). The three regions \(I,P\cup Q,O\) give
\[
 |X\setminus Y|=u_Y+v_X+|R_X\setminus R_Y|,\qquad
 |Y\setminus X|=u_X+v_Y+|R_Y\setminus R_X|.
\]
The two distances sum to \(2d+|R_X\triangle R_Y|\) and are both at most \(d\). Hence \(R_X=R_Y\) and the first distance forces \(u_Y\le u_X\), while the second forces \(u_X\le u_Y\). A member of any other full type \((u_Y,R_Y)\) therefore shares at least one of its free-coordinate changes with \(X\). There are at most \(d\) places to share, at most \(d-1\) other free-coordinate changes, and at most \(2^{2d}\) cores. These other full types together contribute \(O_d(n^{d-1})\).

The one surviving full type lies in \(B_{u_X,v_X}(I\cup R_X)\) and has at most
\[
 \binom{|I|}{u_X}\binom{|O|}{d-u_X}
\]
members. If there are no full types, all members are in the \(O_d(n^{d-1})\) term. If \(d<s\), the argument gives \(|\mathcal F|=O_s(n^{s-1})\). In the case of no full type or \(d<s\), we can take any center and allow the entire family in the error term. For the central-size assertion, compatibility bounds the sizes of all members within \(s\) of one another. Both \(|I|\) and \(|O|\) are \(n/2+O_s(n^{3/4})\). At \(d=s\) the maximum of the displayed product has leading term \((n/2)^s/(\lfloor s/2\rfloor!\lceil s/2\rceil!)\). A balanced mixed ball about a central center has this leading size, since choices of deleted versus added coordinates are independent. \(\square\)

## Proof of Theorem 1

Ranks within \(\lceil n^{3/4}\rceil\) of \(n/2\) have \(2^n(1-O(n^{-1/2}))\) words by Chebyshev's inequality. Every code that covers any one of these words obeys the upper bound in Theorem 2. Dividing gives the lower bound for \(M_s(n)\). The ordinary Hamming-diameter argument gives only \((s!-o(1))2^n/n^s\), by applying Kleitman's theorem at diameter \(2s\), since this ignores the directional requirement. Without the middle-rank condition, that theorem gives the exact capacity: the ordinary Hamming ball of radius \(s\) around the empty set has diameter at most \(s\) in the asymmetric distance and attains the bound for \(n>2s\). At \(s=2\) the lower constant improves from \(2\) to \(4\). [Kleitman theorem and proof](https://arxiv.org/html/1812.05989#S1.Thmtheorem1)

For the upper bound, every ordinary Hamming ball of radius \(s\) about \(C\) is the union of \(s+1\) mixed balls \(B_{u,s-u}(C)\). Store a covering center and one such split. For a subset query \(S\), the true count differs from \(|S\cap C|\) by a value in \([-u,s-u]\), so adding \((s-2u)/2\) suffices for uniform additive error \(s/2\). The same offset works on each finite scalar query in the chain. Divide the \(n\) coordinates into \(s\) nearly equal blocks and take the product of binary radius-one coverings in those blocks. The [Kabatianskii–Panchenko radius-one theorem](https://www.mathnet.ru/eng/ppi717) gives \((1+o(1))2^{n_j}/(n_j+1)\) centers in each block. Their product covers the full cube to Hamming radius \(s\) with \((s^s+o(1))2^n/n^s\) centers. The split multiplier is \(s+1\).

An additional comparison uses the radius-two linear code family from [Davydov–Marcugini–Pambianco–Wu, Theorem 2.1](https://arxiv.org/html/2609.16078v1#S2): for every \(t\ge14\), at \(n_t=51\cdot2^{t-5}-1\), its redundancy is \(2t\), so three splits give
\[
 M_2(n_t)\le 3\,2^{n_t-2t}
   = \left(\frac{7803}{1024}+o(1)\right)\frac{2^{n_t}}{n_t^2}.
\]
This improves the all-length constant \(12\) along that sequence. The construction uses their covering theorem as an external input and the split decoder above. Covering density for ordinary radius two is itself an active problem. [Krivelevich–Sudakov–Vu](https://www.math.tau.ac.il/~krivelev/covcodes.pdf)

## Prior work and verification scope

The asymmetric distance is the classical distance for binary asymmetric error-correcting codes. Those codes impose a lower bound on distance. [Borden](https://etzion.net.technion.ac.il/files/2016/02/P18.pdf) uses the same distance, while [Cooper–Ellis–Kahng](https://arxiv.org/abs/math/0309081) study covers by balls with a fixed one-sided error orientation. Here every code denotes a bounded-diameter class, and it may use its own mixture of deletions and additions. The search located the classical same-distance packing, the fixed-orientation covering, and Hamming-diameter results. Priority of the stated two-anchor structure remains unconfirmed.

The Lean 4 file `DirectionalDiameter.lean` proves the exact two directed-difference formulas when free edits are disjoint and the consequent equality of the full types, using tagged disjoint regions. The counts of types, the asymptotic estimates, and the response-code bounds are written proofs. `replay.py` checks 129 normalized anchors, 3,582 extensions, 567 full pairs with disjoint changes, 3,692 compatible pairs in mixed balls, and 187,292 exact decoder evaluations. One four-coordinate compatible family `(1, 2, 7, 12)` in subset bitmasks is contained in no single mixed ball. It verifies that the structure statement needs to allow exceptions.

[Pinned Lean and exact replays](https://github.com/easyvibecoding/math/tree/c4e2e975ed7f5fb04cdf14f9c514241e4cf126eb/research/value-ranked-extensions-2026-12-03/compression). From the checkout root, check the Lean part.

~~~sh
topic=research/value-ranked-extensions-2026-12-03/compression
lake env lean -DwarningAsError=true "$topic/DirectionalDiameter.lean"
~~~

Run the exact finite checks from this directory.

~~~sh
python3 -B replay.py | diff -u results.json -
~~~

Rebuild the PDF from the standalone TeX source with TeX Live's XeLaTeX.

~~~sh
xelatex -interaction=nonstopmode -halt-on-error report.tex
xelatex -interaction=nonstopmode -halt-on-error report.tex
~~~

The middle-rank covering density at \(s=2\) and the finite optimum number of fixed-width bits at arbitrary lengths remain open in this note.

## AI assistance

OpenAI Codex assisted with the proof exploration, formalization, exact replay and manuscript preparation.

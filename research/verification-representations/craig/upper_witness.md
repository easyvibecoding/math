# Exact upper witness for the free interpolation gap

Run from the repository root with Python 3.8 or later. The script uses only the Python standard library.

~~~sh
python3 research/verification-representations/craig/upper_witness.py
~~~

The deterministic output is in [upper_witness.json](upper_witness.json). Each inertia triple is ordered as negative, zero, positive, with eigenvalues counted with multiplicity.

## Certified bound

At \(p=(\pi,3t,3t,3t)\), \(t=2\arctan(1/18)\), and \(s=31/64\), the two endpoint checks give

| Shift \(\lambda\) | Positive denominators of the 81 shifted diagonal blocks | Negatives of the four-dimensional Schur complement | Inertia of \(\widehat H_s-\lambda I\) |
| --- | ---: | ---: | --- |
| \(0.45270\) | 81 | 2 | \((162,0,162)\) |
| \(0.45272\) | 81 | 4 | \((164,0,160)\) |

Consequently \(\widehat H_s(p)\) has two eigenvalues counted with multiplicity in the open interval \((0.45270,0.45272)\). Its smallest singular value is at most the magnitude of either eigenvalue, so the minimum \(g_*\) in (180) satisfies \(g_*<0.45272\). The parameter choice certifies an upper bound for the free symbol at the normalization in (179). Locating the global minimum requires additional evidence. [Craig, Appendix B.2](https://arxiv.org/html/2610.09093v1#A2)

## Exact arithmetic and inertia

The half-angle identities give \(\cos t=323/325\) and \(\sin t=36/325\). The fine branches in (178) multiply the phase \(e^{it}\) or \(e^{i\pi/3}\) by the three cube roots of unity. Their real and imaginary parts therefore lie in \(\mathbb Q(\sqrt 3)\). The script stores each real value as \(a+b\sqrt 3\), with \(a,b\) rational and the positive embedding of \(\sqrt 3\). When \(a,b\) have opposite signs, the sign of \(a^2-3b^2\) and the sign of \(a\) determine the result by comparing magnitudes. No floating-point operation enters the sign decisions. [Craig, equations (176)–(179)](https://arxiv.org/html/2610.09093v1#A2)

Write \(D=\bigoplus_k(L_s(k)-\lambda I_4)\) and \(W=sC_p\) using (181), and retain the inclusion operator \(I\) of (178). For this witness \(s>0\) and \(\lVert c\rVert^2>0\), so \(W=s\,c\cdot\boldsymbol\Gamma\) has inertia \((2,0,2)\). Form the Hermitian bordered matrix

\[
 B=\begin{pmatrix}D&I\\I^\dagger&-W^{-1}\end{pmatrix}.
\]

Block elimination by congruence in the last block gives the direct sum of \(-W^{-1}\) and \(D+IWI^\dagger=\widehat H_s-\lambda I\). Elimination in the first block gives the direct sum of \(D\) and \(S=-W^{-1}-I^\dagger D^{-1}I\). Hence

\[
 n_-(\widehat H_s-\lambda I)=n_-(D)+n_-(S)-2.
\]

The nullity of \(\widehat H_s-\lambda I\) equals the nullity of \(S\) since both eliminated blocks are invertible. This compares full Hermitian inertias using a four-dimensional Schur complement. [Craig, equations (179)–(185)](https://arxiv.org/html/2610.09093v1#A2)

From the Clifford relations, any real \(v\cdot\boldsymbol\Gamma\) squares to \(\lVert v\rVert^2 I_4\) and has trace zero. Each \(\Gamma_j\) is traceless because conjugation by a distinct \(\Gamma_i\) changes its sign. Thus \(aI+v\cdot\boldsymbol\Gamma\) has eigenvalues \(a+\lVert v\rVert\) and \(a-\lVert v\rVert\), each twice. In each fine block write \(L_s(k)=u_k\cdot\boldsymbol\Gamma\), then

\[
 (L_s(k)-\lambda I)^{-1}
 =\frac{u_k\cdot\boldsymbol\Gamma+\lambda I}{\lVert u_k\rVert^2-\lambda^2}.
\]

The replay checks all 81 denominators, including the blocks with zero inclusion amplitude. Each is strictly positive at both shifts and contributes two negatives to \(D\). With \(w(k)\) as in (178), write

\[
 S=-\sum_k\frac{\lvert w(k)\rvert^2\lambda}{\lVert u_k\rVert^2-\lambda^2}I_4
 +\left(
 -\frac{c}{s\lVert c\rVert^2}
 -\sum_k\frac{\lvert w(k)\rvert^2u_k}{\lVert u_k\rVert^2-\lambda^2}
 \right)\cdot\boldsymbol\Gamma.
\]

The scalar of \(S\) is strictly negative at both shifts. The sign of its scalar squared minus its vector norm squared is negative at \(0.45270\) and positive at \(0.45272\). The two signs give the respective negative counts of two and four in the table. [Craig, equations (178), (183)–(185)](https://arxiv.org/html/2610.09093v1#A2)

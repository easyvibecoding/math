# Ten bases and overlapping misses

Consider a 25-ray real KS set with ten complete bases, using distinct rays and the traditional \(010\) rules. By the certified exclusion of smaller sets, every ray lies in a complete basis and the orthogonality graph is connected. Indeed, an isolated component with no colouring would itself be a smaller KS set. Rays in no complete basis can be assigned 0 after colouring all others. [Li–Ganesh](https://arxiv.org/html/2611.35799v1)

Write \(e\) for the number of orthogonal pairs and \(A\) for the number of pairs in a common basis whose endpoints each belong to exactly one basis. We prove \(C=e+30-A\ge70\), strengthened to \(C\ge71\) if the bipartite ray–basis incidence graph is a forest. The previous paper established \(C\ge69\) using single-event probabilities. [Ten-basis paper](https://doi.org/10.5281/zenodo.24760724)

## Union bound with a forest

Use the previous paper's random unit direction \(z\), threshold \(1/3<t<1/2\), and selection of one high-score ray per basis where possible. A ray \(v\) is high when \(|v\cdot z|^2>t\). Let \(M_B\) denote a basis \(B\) with no high ray, and let \(q(t)\) be the probability two specified orthogonal rays are both high. Thus \(\mathbb P(M_B)=3\sqrt t-2+3q(t)\). An edge counted by \(A\) cannot have both endpoints selected, since its endpoints could only be selected by their common basis.

Choose a forest \(T\) whose vertices are bases. At each \(z\), the number of present miss events minus the number of \(T\)-edges with both endpoints present equals the number of components of the nonempty induced forest, or zero if there are no misses. It bounds the indicator of the union of misses above. Including the high-score edge conflicts gives

\[
\mathbb P(\text{failure}) \le 10(3\sqrt t-2)+Cq(t)
   -\sum_{BB'\in E(T)}\mathbb P(M_B\cap M_{B'}).
\]

A value below one yields a direction whose selected rays are independent and meet every basis. These rays give a valid colouring.

The incidence graph has 35 vertices and 30 edges, and has no cycle of length 4, 6 or 8. Two shared rays would give a 4-cycle and identify the third rays in the two bases. A 6-cycle would give a triple of distinct overlap rays, each pair orthogonal in one of the three original bases. Its third ray in any one of those bases would coincide with the third overlap ray, giving a 4-cycle. An 8-cycle would make distinct overlap rays form a 4-cycle in the orthogonality graph, where two distinct rays have a unique common perpendicular. A cycle thus consumes at least ten edges and at least five shared rays, exhausting the five excess ray incidences \(30-25\). Hence the incidence graph has at most one cycle and at most six connected components. Joining bases that share a ray gives at least four forest edges with shared-ray endpoints.

In the acyclic case there are exactly five connected components and we can take five edges between bases that share a ray. Connectivity of the full orthogonality graph gives four more forest edges between incidence components. Each of these four edges connects a pair of disjoint bases with at least one orthogonal cross-pair. Every member of the two classes has the lower bound below, independent of the relative orientation of its remaining rays.

## Lower bound for two misses

For two bases sharing an axis, use \(|z_3|=u\) for the absolute height along this axis and parameterize the remaining direction on the circle. The height is uniform on \([0,1]\). In \(0\le u\le\sqrt t\) the shared ray is never high. The other four rays supply at most eight arcs of length \(2\arccos\sqrt{t/(1-u^2)}\), counting both orientations of each ray. This gives a joint miss probability at least

\[
\int_0^{\sqrt t}\left[1-\frac8\pi
        \arccos\sqrt{\frac{t}{1-u^2}}\right]_+\,du .
\]

Here \([x]_+=\max(x,0)\). A horizontal staircase at heights \(j/8192\) gives a lower bound on this integral. The interval where the function is at least height \(h\) begins at \(\sqrt{\max(0,1-t/\cos^2(\pi(1-h)/8))}\). Replace \(\pi\) by its lower bound and cosine by its alternating Taylor upper bound through degree eight. Both replacements increase cosine, so they increase the start threshold. Round the start up and \(\sqrt t\) down to the rational grid.

For two disjoint bases with a perpendicular pair, choose these axes as the first two coordinate axes, with sampled absolute coordinates \(D_1,D_2\); write \(H=\sqrt{1-D_1^2-D_2^2}\). For the first basis the other two rays can be represented by a rotation of the two remaining axes by an angle up to \(\pi/4\) in absolute value, after choosing signs and ordering. For the second basis this also holds in its own perpendicular plane.

When \(0\le H\le D_1,D_2\le\sqrt t\), signs of the first two coordinates can be chosen independently, relative to the third. In each perpendicular plane one of the two absolute coordinates is at most \(\max(D_i,H)\) and the other is at most \((D_i+H)/\sqrt2\) for the axis \(D_i\) in that plane. To see the latter, \(D_i\sin|\theta|+H\cos|\theta|\) increases on \([0,\pi/4]\) because \(D_i\ge H\). Thus both misses occur for at least two antipodal choices of signs whenever \(H+\max(D_1,D_2)\le\sqrt{2t}\).

Let \(x=D_1^2\), \(y=D_2^2\). Restrict to \(2/5\le x\le y\le t\), \(y\ge 11/25\), and

\[
x\ge L(y)=1-2t-2y+2\sqrt{2ty}.
\]

The condition \(x,y\ge2/5\) gives \(H\le D_1,D_2\). The inequality for \(L(y)\) is precisely \(H+\sqrt y\le\sqrt{2t}\) on this patch. Including the reflected patch \(x\leftrightarrow y\), the normalized spherical area from the two antipodal signs is bounded below by integrating \(1/(4\pi\sqrt{xy(1-x-y)})\) on this patch. A single choice of all three signs contributes \(1/(16\pi\sqrt{xy(1-x-y)})\).

Since \(L'(y)<0\) for \(y>t/2\), use its upward bound at the start of each of 128 strips and use \(x\le y_{\rm start}\). Subdivide this \(x\)-interval into 24 boxes. The factor \(xy(1-x-y)\) decreases with each coordinate for \(x,y\ge2/5\), so the area density is bounded below using the lower left corners. Only strips with verified \(x\ge2/5\) and nonempty width are used.

## Upper bound for two high rays and exact replay

Use the earlier integral for \(q(t)\), with \(\delta=1-2t\), height \(\sqrt{\delta}\,v\), and \(w=\delta(1-v^2)/(1-\delta v^2)\). The positive expansion of \(\arcsin w\) for \(0\le w\le\delta<1\) is bounded above by \(w+w^3/6+w^5/(1-\delta^2)\), since all remaining coefficients are at most 1. For the linear term use the geometric expansion of \(1/(1-\delta v^2)\) through \((\delta v^2)^4\), with remainder at most \((\delta v^2)^5/(1-\delta)\). For the cubic and fifth terms bound the denominator below by \((1-\delta)^3\) and \((1-\delta)^5\). The resulting polynomial moments on \([0,1]\) are exact rationals.

All numerical inequalities are rechecked with `python3 -B sphere_overlap.py`. The code checks the rational enclosure of \(\pi\) via the alternating series for Machin's identity and uses integer square roots for directed rounding. With \(C\le69\), \(t=1893/4000\), and four shared-axis edges, the upper bound is \(0.997680212\). With \(C\le70\), \(t=951/2000\), five shared-axis edges and four cross-axis edges, it is \(0.999854882\). Both printed bounds are rounded up. The present manuscript applies the same miss probabilities to its shared-first rule. [Script](sphere_overlap.py) · [Raw results](verification.json)

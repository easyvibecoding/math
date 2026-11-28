# A girth threshold for another-solution Sudoku with three candidate symbols

## Abstract

We study generalized Sudoku with side length $s$ and at most three blanks per unit, all in one band and one column of each box. In the bipartite graph that joins a row and a column for each blank, the shortest cycle length measures a scale of interaction. For every fixed $0<\alpha<1/2$, we prove NP-completeness of deciding whether a supplied completion has an alternative and parsimonious #P-completeness of counting completions when the shortest cycle has length greater than $s^\alpha$. The hard instances use only three candidate symbols, the three-candidate edges form an induced matching, and every individual candidate is supported by every collection of at most $\lfloor s^\alpha\rfloor$ units that contains its cell. Conversely, exact counting takes polynomial time when the girth is at least a constant times $\sqrt{s}\log\log s/\log s$, and in particular at scale $\sqrt{s}$. The lower bound uses a solution-bijective subdivision of two-candidate edges. The algorithm bounds the remaining number of three-candidate cells using the irregular Moore bound and counts each two-candidate residual exactly.

## 1. Problem and main result

An order-$m$ Sudoku has side length $s=m^2$ and $m\times m$ boxes. A completed board uses each symbol from $1$ through $s$ once in every row, column, and box. A candidate at a blank is a symbol absent from all three of its units in the given partial board. The **candidate width** is the maximum number of candidates at any blank, with width zero on a filled board. The instances use fixed clues and the usual Sudoku rules.

An instance of **another-solution Sudoku** consists of a partial board and one valid completion $S$. The decision question is whether a different completion exists. For the counting version with $S$ supplied, we count completions other than $S$.

Throughout the main result, blanks lie in the top band and in the first column of each box, with at most three blanks in every row, column, and box. The **blank graph** has a vertex for each active row or column and one edge for each blank that joins its row to its column. An active unit contains a blank. Let $g$ be the girth of this graph, or $\infty$ for a forest. Say that a collection of units **supports** a candidate in one of its cells if that value extends to a filling of the union of the selected units using the original candidates and satisfying all the selected units. The requirement is for each individual candidate in that union.

**Theorem 1.** For every fixed $0<\alpha<1/2$, another-solution Sudoku is NP-complete, and both total and alternative completion counting are #P-complete under parsimonious reductions, under the following simultaneous promises.

- The blanks obey the geometry above and use only three globally designated candidate symbols. Each blank has two or three candidates.
- The three-candidate edges form an induced matching in the blank graph. In particular, a unit contains at most one three-candidate cell.
- The blank graph has girth $g>s^\alpha$. Every collection of at most $\lfloor s^\alpha\rfloor$ units supports each candidate in its union.

For any board with the same blank geometry and bound on blanks per unit, exact counting takes $2^{O((m/g)\log(4m/g))}\operatorname{poly}(s)$ time for finite $g$ and polynomial time for a forest. Consequently, $g\ge C m\log\log m/\log m$ suffices for polynomial time for each fixed $C>0$ and sufficiently large $m$. The algorithm uses the girth promise and needs no supplied completion.

The blank geometry limits the graph to at most $2m=2\sqrt{s}$ vertices. The boundary among fixed powers of the side length is $1/2$. The bounds leave finer promises, such as $g\ge\sqrt{s}/(\log s)^2$, open.

**Proposition 2 (candidate-width baseline).** At width at most two, exact counting is polynomial even with no supplied completion. At width at most three, another-solution Sudoku is NP-complete and total and alternative completion counting are #P-complete under parsimonious reductions. The width-three hardness holds with the blank geometry above and only three candidate symbols. The proof can exhaust both naked singles, which fix a cell with one remaining candidate, and hidden singles, which fix the sole position for a missing symbol in a unit.

### 1.1. Relation to prior work

Easton and Parker established hardness of finding a first Latin-square completion even with three missing symbols and at most three blanks per row and column. Yato and Seta proved the unrestricted another-solution result and gave the solution-bijective Latin-square embedding used here. Combining the first-completion theorem with that embedding gives first-completion hardness at width three. The width-two proof uses the relations underlying bivalue and bilocation graphs. [Easton and Parker, 2001](https://doi.org/10.1016/S0166-218X(00)00282-1) · [Horton, Easton and Parker, 2000, Theorem 13](https://www.researchgate.net/publication/266049505_On_the_complexity_of_certain_completion_problems) · [Yato and Seta, 2003](https://globals.ieice.org/en_transactions/fundamentals/10.1587/e86-a_5_1052/_p) · [Eppstein, 2005, §3](https://arxiv.org/abs/cs/0507053)

The width-three counting and another-solution baseline also follow from prior constructions and a small change to a connector. Positive 1-in-3-SAT has parsimonious, solution-bijective reductions from SAT and to its planar cubic restriction. Marx's variable and clause graphs give exactly one list edge coloring per satisfying assignment. Marx's two-list connector has an independent factor of eight from its upper cube with one edge deleted. The factor is known for each connector, so division gives a counting reduction from the planar cubic #P-completeness result of Cai and Fan. To preserve each solution bijectively, restore the deleted edge temporarily, use a coordinate coloring of the cube in which that edge has the connector's pinned color, then pin the actual upper edges to that coloring and discard the temporary edge. The remaining three-edge path alternates the two allowed colors and extends uniquely. Factoring the complement and applying the Latin embedding preserve the bijection. The [literature and proof audit](novelty_and_proof_audit.md) gives the source locations and the count of eight. Sections 2–5 give an independent, linear-size graph construction to control the exact blank geometry in Theorem 1. [Bosboom et al., 2020, Lemma 2.1](https://arxiv.org/abs/1803.01176) · [Cai and Fan, 2023, Theorem 2.1](https://arxiv.org/abs/2303.16705) · [Döcker et al., 2026, §§3–4](https://arxiv.org/html/2611.31145v1) · [Marx, 2005, Theorems 2.2–2.3](https://www.cs.bme.hu/~dmarx/papers/planar-edge-prext.pdf)

For local reasoning, testing support in one unit is generalized arc consistency for its all-different constraint. The sparse incomparability theorem gives reductions for decision CSPs with any fixed girth lower bound. Theorem 1 concerns growth of the girth with the output side length, the induced matching of three-candidate cells, and preservation of every completion under ordinary Sudoku clues. The other direction quantifies the running time of exact counting in the same blank geometry. [Régin, 1994](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf) · [Kun, Theorem 1](https://arxiv.org/abs/0706.1701) · [Alon, Hoory and Linial, 2002](https://doi.org/10.1007/S003730200002)

## 2. Exact counting at width two

Apply naked and hidden singles to exhaustion. Reject a duplicate clue, an empty candidate set, or a missing symbol with no possible position. Each successful placement is forced in every completion. Candidate sets only shrink. On reaching a nonempty residual board of width at most two, every remaining cell therefore has exactly two candidates.

Consider a unit with $h$ residual cells. It is missing $h$ symbols. These cells provide $2h$ candidate appearances in total. Every missing symbol must have at least two appearances because zero is a contradiction and one would be a hidden single. Each missing symbol therefore has exactly two appearances.

Build a graph with one vertex for each residual candidate placement. Join the two candidates of each cell. Also join the two positions of each missing symbol in each unit, the relation used in Eppstein's bilocation graph. An edge requires exactly one endpoint to be selected. The resulting constraints are precisely the residual cell and unit constraints. A non-bipartite component yields zero completions. Every bipartite component has exactly two choices, given by selecting one of its two color classes. If the graph has $b$ components and is bipartite, the number of completions is $2^b$. The empty residual board gives $2^0=1$. Propagation, graph construction, and bipartiteness testing take polynomial time. The output has polynomial bit length. [Eppstein, 2005, §3](https://arxiv.org/abs/cs/0507053)

## 3. Boolean formulas with a unique extension at every gate

Write $E(a,b,c)$ for the positive exact-one constraint $a+b+c=1$ on Boolean variables. The three constraints $E(T,F_0,F_1)$, $E(T,F_0,F_2)$, and $E(T,F_1,F_2)$ have the unique solution $T=1$ and $F_0=F_1=F_2=0$. With $F_0=0$, $E(v,\bar v,F_0)$ introduces a uniquely determined complement. [Hunt et al., 1998, Lemma 3.6](https://doi.org/10.1137/S0097539793304601)

For an OR gate with inputs $x,y$ and output $z$, introduce four variables $p_{00},p_{01},p_{10},p_{11}$ for the input pair and an auxiliary $a$. Impose

$$
\begin{aligned}
E(p_{00},p_{01},a),\quad &E(p_{10},p_{11},\bar a),\\
E(p_{10},p_{11},\bar x),\quad &E(p_{01},p_{11},\bar y),\\
&E(p_{00},z,F_0).
\end{aligned}
$$

The first two equations select exactly one input pair. The next two identify it with $(x,y)$, and the last one forces $z=1-p_{00}=x\lor y$. Every input assignment uniquely determines the selectors, auxiliary, output, and complements. NOT uses the complement constraint. A conjunction of required outputs is enforced by requiring each output $q$ to satisfy $E(q,F_0,F_1)$. This gives a parsimonious polynomial reduction from CNF satisfiability to positive exact-one triples and an explicit forward and inverse map of models. To retain any unused source variable, include its complement constraint. Treat a repeated variable in a triple as two occurrences.

To obtain a supplied model for the another-solution reduction, take a CNF $F$ with variables $x_1,\ldots,x_t$ and add one switch $w$. Replace each original clause $C$ by $(\neg w\lor C)$ and impose $(w\lor\neg x_i)$ for every $i$. When $w=0$, every $x_i=0$ and that model always exists. When $w=1$, the models correspond exactly to the models of $F$. The model with $w=0$ and its gate values are computable directly. The number of other models is exactly $\#F$.

## 4. A bijection to precolored cubic bipartite graphs

We use colors $1,2,3$ and require that the three edges at every vertex receive all three colors. A pin prescribes an edge color. During construction, a port denotes an incident edge awaiting connection. The construction will close every port, producing a simple cubic bipartite graph.

### 4.1. Wires and variable occurrences

A wire of type $ab$ is a three-edge path whose two internal vertices each have their third edge pinned to the remaining color. Its two ends lie on opposite sides. The allowed colors on its three unpinned edges are $a,b,a$ or $b,a,b$, so the wire carries one endpoint color to the other with a unique extension.

A hub has incident wires of types $12$, $23$, and $31$. Its ordered endpoint colors must be $(1,2,3)$ or $(2,3,1)$. Indeed, choosing the $12$ color forces the other two by exclusion. Call the first configuration true and the second false. For a variable with $p$ occurrences, arrange $p$ left hubs and $p$ right hubs in a cycle. Join left hub $i$ to right hub $i$ by a type-$23$ wire and right hub $i$ to left hub $i+1$ by a type-$31$ wire, wrapping cyclically. For $p=1$, these are two paths with distinct internal vertices. The two types transmit the hub configuration, so the entire cycle has a common Boolean value. Each occurrence still has a type-$12$ port on each side.

### 4.2. A clause with unique extensions

The clause has four vertices on each side, $L_0,\ldots,L_3$ and $R_0,\ldots,R_3$. Its three input ports are at $L_0,L_1,L_2$ and will carry colors $1$ or $2$. Interpret color $1$ as true. An internal edge $L_3R_3$ is pinned to color $1$. Three additional ports are pinned at $R_0,R_1,R_3$ with colors $1,2,2$, respectively.

Number the eight unpinned internal edges in this order.

| Edge | Endpoints | Edge | Endpoints |
| --- | --- | --- | --- |
| $e_1$ | $L_1R_1$ | $e_5$ | $L_0R_1$ |
| $e_2$ | $L_2R_2$ | $e_6$ | $L_1R_0$ |
| $e_3$ | $L_0R_2$ | $e_7$ | $L_2R_3$ |
| $e_4$ | $L_3R_0$ | $e_8$ | $L_3R_2$ |

Each side has four vertices, each with one edge of each color. Internal edges use equal incidences on the two sides. Thus the three inputs must have the same color multiset as the three pinned external ports, namely $\{1,2,2\}$. For each of these inputs there is exactly one extension.

| Input at $(L_0,L_1,L_2)$ | Colors on $(e_1,\ldots,e_8)$ |
| --- | --- |
| $(1,2,2)$ | $(1,1,2,2,3,3,3,3)$ |
| $(2,1,2)$ | $(3,1,3,3,1,2,3,2)$ |
| $(2,2,1)$ | $(1,2,1,2,3,3,3,3)$ |

To verify uniqueness, the two pins at $R_3$ force $e_7=3$, and then $L_2$ forces $e_2$. At $L_1$, $e_1$ belongs to $\{1,3\}$ by the pin at $R_1$, and $e_6$ belongs to $\{2,3\}$ by the pin at $R_0$. The input at $L_1$ therefore fixes both. The vertices $R_1$, $R_0$, $L_3$, and $L_0$ force $e_5,e_4,e_8,e_3$ in that order. In every row of the table, the remaining check at $R_2$ gives three distinct colors.

### 4.3. Closing the graph

For each triple make a clause and a mirrored copy with the two sides exchanged. Join each of its three external pinned ports to its counterpart on the mirror by an edge of the prescribed color. Each occurrence connects its two variable ports to the two clause input ports on the opposite sides via type-$12$ wires. The two copies thus receive identical logical inputs, and both extensions are unique.

To close the wire pins, group all wires by their missing color. Within each group, enumerate the wires cyclically and join the left internal vertex of wire $i$ to the right internal vertex of wire $i+1$ by an edge pinned to that color. In any nonempty formula the two cycle types have $3c$ wires apiece and the occurrence type has $6c$ wires, where $c$ is the number of triples. Thus every group has at least two wires. No pin edge duplicates an internal wire edge, because the two internal vertices of the same wire are never paired. All wire interiors are otherwise disjoint. The mirrored pins join distinct pairs of clause vertices. Every vertex now has degree three and all edges join opposite sides.

Every proper completion of the precoloring projects to a satisfying assignment by reading the color on one occurrence wire per variable. Conversely, an assignment determines every wire, both copies of each clause, and all pins. The maps are polynomial and inverse. Counting vertices gives $m=23c$ on each side. Hubs and cycle wires contribute $9c$ per side, clause copies $8c$, and occurrence wires $6c$. The graph has $69c$ edges, of which $12c$ wire pins and $5c$ clause pins are precolored. Exactly $52c$ edges remain uncolored.

## 5. Latin-square and Sudoku embeddings

Take the complement of the cubic bipartite graph inside $K_{m,m}$. It is $(m-3)$-regular, so it decomposes into $m-3$ perfect matchings by repeated application of Hall's theorem. The matchings can be found in polynomial time. Regard the two parts as Latin-square rows and columns. Assign symbols $4,\ldots,m$ to the matchings, keep pins as symbols $1,2,3$, and leave uncolored edges blank. Completions of this partial Latin square correspond bijectively to graph colorings. The matching factorization is fixed by the reduction and contributes no choices to a completion. Only the three edge colors can be entered in a blank, with at most three blanks in any row or column.

Use the following form of Yato's embedding. Indices $r,c$ in the Sudoku board start at zero. Away from the designated slots, set the symbol to

$$
1+\bigl((r\bmod m)m+\lfloor r/m\rfloor+c\bigr)\bmod m^2.
$$

A slot is a cell $(i,jm)$ with $0\le i,j<m$. If the Latin entry $(i,j)$ is $d$, put $1+m(d-1)$ in its slot. A blank Latin entry produces a blank slot. This is a concrete solution-preserving embedding. [Yato's construction, §3.2](https://zanotti.univ-tln.fr/ALGO/I51/SudokuNP-complet.pdf#page=24)

For completeness, the displayed base pattern is a full Sudoku. A row cycles through all symbols. The offsets of the rows form all residues modulo $m^2$, giving the column property. In a box write $r=bm+i$ and $c=qm+j$. The low base-$m$ digit of the zero-based value is $(b+j)\bmod m$. For each fixed $j$, the high digit cycles over all $m$ values as $i$ varies, giving the box property. In the top band, each slot uses a low digit of zero. The fixed cells of its row, column, and box already use all symbols of nonzero low digit. The Latin row constraint governs the slots in the corresponding Sudoku row. The Latin column constraint governs both the slots in the Sudoku column $jm$ and the slots in the associated box. A completed Latin square thus fills the slots uniquely, and reading the high digits recovers it. The three symbols actually omitted are $1$, $m+1$, and $2m+1$.

This proves the hardness in Proposition 2. Starting with CNF and using §3 without the switch gives a bijection for total completion counts. Using the switch supplies a named completion and a bijection between its alternatives and models of the original CNF, which establishes both the decision hardness and the alternative-count hardness. A completion, with or without a difference from $S$, is verifiable in polynomial time. To exhaust singles on instances with a supplied solution, apply polynomial-time propagation and keep the same named solution. All completions and the candidate-width bound are retained, and every placement shrinks the blank set. We use the standard parsimonious completeness of #SAT for #P. [A precise statement of parsimonious #SAT completeness](https://arxiv.org/abs/2506.06716)

**Corollary 3.** Let $q$ be the number of three-candidate cells after singles and $L$ the explicit input length. Width-three Sudoku admits exact counting in $3^q\operatorname{poly}(L)$ time. Assign the $q$ cells in all possible ways. The remaining candidate sets only shrink and have size at most two, so §2 counts the completions of each branch. These completion sets are disjoint. For another-solution testing, compare the total with one.

For 3-CNF formulas with $t$ variables and $O(t)$ clauses, the switch and OR encoding use $O(t)$ triples. The construction gives $q\le B=O(t)$, where $B$ is the number of blanks, and $L=\operatorname{poly}(t)$. An algorithm for another-solution testing on this family with running time $2^{o(q)}\operatorname{poly}(L)$ or $2^{o(B)}\operatorname{poly}(L)$ would yield a $2^{o(t)}$ algorithm for sparse 3-SAT.

## 6. Realizing an exact number of completions

**Proposition 4.** For each integer $K\ge 2$, a puzzle in the restricted three-symbol family above can have exactly $K$ completions, with $\Theta(\log K)$ blanks and side length $\Theta((\log K)^2)$. The construction also gives a reference completion.

Use $t=\lfloor\log_2 K\rfloor+1$ input bits for an integer $x$. Compute the predicate $x<K$ from the least significant end toward the most significant end. Begin with a false comparison on the empty suffix. At a bit where $K$ has bit $1$, the new comparison is $\neg x_i\lor\text{old}$. At a bit where $K$ has bit $0$, the new comparison is $\neg x_i\land\text{old}$. Requiring this output to be true gives exactly the $K$ inputs $0,\ldots,K-1$. The circuit has $O(t)$ gates, and $x=0$ gives the reference. The construction through §§3–5 preserves the count and uses $m=O(t)$ and $O(t)$ blanks.

For the matching bounds, $B$ blanks of width at most three admit at most $3^B$ candidate assignments. Within one band there are only $m$ rows and at most three blanks per row, so $K\le 3^B\le 3^{3m}$. Hence $B=\Omega(\log K)$ and $m^2=\Omega((\log K)^2)$. Both orders are attained by the construction.

At width two the positive counts are exactly the powers of two. To realize $2^b$ for $b\ge 1$, take $b$ disjoint four-cycles in a bipartite graph with $2b$ vertices per side. Color the complement with fixed matchings using symbols $3$ through $2b$ and leave the cycle edges blank in the Latin square. Each cycle has two independent colorings with symbols $1,2$. The Sudoku embedding of §5 preserves the count, keeps all blanks in one band, and has $4b$ blanks and side length $(2b)^2$. The case $b=0$ is a filled puzzle.

## 7. Long blank cycles and the proof of Theorem 1

### 7.1. Isolating the three-candidate cells

In the precolored graph of §4, the raw colors at an uncolored edge are the intersection of the colors still missing at its endpoints. These are also the raw Sudoku candidates after §5. Give $e_7$ color 3 in both copies of each clause. This is forced by the two pins at $R_3$ and preserves every coloring. The edge $e_3=L_0R_2$ is the only three-candidate edge of that copy. The remaining uncolored edges in the whole graph consist of $48c$ two-candidate edges and $2c$ three-candidate edges for $c$ triples. Different clause copies meet only through fixed edges or paths through wire interiors. Consequently, no uncolored edge between endpoints of different three-candidate edges exists, so the three-candidate edges form an induced matching.

The table lists the incident domains at each active vertex after fixing $e_7$. Here $ab$ denotes $\{a,b\}$ and $123$ denotes $\{1,2,3\}$. The mirrored clause has the same table with its sides exchanged.

| Active vertex | Domains of uncolored edges |
| --- | --- |
| Wire interior | $ab,ab$ for the wire type $ab$ |
| Variable hub or $L_1$ | $12,23,13$ |
| $L_2$ | $12,12$ |
| $L_3$ or $R_0$ | $23,23$ |
| $R_1$ | $13,13$ |
| $L_0$ | $12,13,123$ |
| $R_2$ | $12,23,123$ |

Each value of each domain extends to distinct colors on the incident edges. For equal pairs, use either ordering. For three different pairs, the two cyclic assignments cover both choices at every edge. At $L_0$ and $R_2$ the three rows of the table in §4.2 cover all choices. In the Sudoku board, each column containing blanks shares their exact scope with its top-band box. The same support therefore holds in a row, column, or box. This is true of the raw candidates even when the formula is unsatisfiable. There are no naked or hidden singles among the remaining blanks. A hidden single would make the other value of its cell fail the support test in that unit.

### 7.2. Lengthening the cycles with a unique extension

Fix an integer $r\ge 3$. Replace every two-candidate edge $uv$ of domain $ab$ by a path of $2r+1$ uncolored edges from its old left endpoint $u$ to its old right endpoint $v$. Each internal vertex will have one pinned edge of the remaining color $6-a-b$. On each path, list the $r$ internal pairs in their order as $(L_i,R_i)$, with $R_i$ immediately preceding $L_i$ along the path. For each pin color, concatenate its paths' internal pairs into one cyclic list. Pin each left member to the right member of its predecessor pair. Within each path a left member is adjacent along the path only to its own right member and the next right member, or to $v$ at the end. A predecessor lies in a different path or uses a nonadjacent index. Even when one path forms the whole group, $r\ge 3$ prevents duplication across the wrap. Each internal vertex gets one pin, the new graph is simple and cubic bipartite, and all old pins are retained.

At either old endpoint the path presents exactly the old domain, and all its internal vertices have the two uncolored incident edges of that same domain. The uncolored edges alternate. The odd length ensures that both ends carry the same color and that a legal old color has one extension. The newly pinned edges impose no choices beyond their prescribed color. This gives inverse maps between the colorings before and after subdivision and lifts any supplied coloring. It preserves all local support at old endpoints and creates supported equal pairs at new vertices. The three-candidate edges stay an induced matching because the only changes to the uncolored graph replace other edges by paths with new interiors.

The numbers of vertices per side, blanks, and three-candidate blanks are

$$
m=(23+48r)c,\qquad B=(50+96r)c,\qquad q=2c.
$$

No cycle consists solely of three-candidate edges, since those edges form a matching. A cycle that enters any new path must traverse the entire path because its internal vertices have uncolored degree two. After the embedding in §5 the uncolored graph is precisely the blank graph, so its girth is at least $2r+1$.

### 7.3. Why a small collection of units cannot prune a candidate

Consider a collection of $k<g$ units in a constructed board. A box with blanks and its associated column impose the same all-different condition on the same blanks once the givens have been accounted for in the candidate sets. Identify duplicate scopes of this form and discard units with no blanks. The selected scopes correspond to at most $k$ vertices of the blank graph. The graph induced by these vertices is a forest because it has fewer than $g$ vertices.

To extend a specified candidate, start with a selected unit containing its cell. Choose a distinct assignment in that unit using the specified candidate, as in §7.1 or §7.2. Traverse the tree from this root. Each new unit shares exactly one blank with its parent, so single-unit support gives a filling compatible with the value already fixed there. A blank incident to just one selected vertex is private to that selected unit. Start the other trees with any supported filling at their roots. The assignments together satisfy the selected units and extend the candidate. This establishes the full claim for each candidate separately, including when a board has no completion.

### 7.4. Hardness at every power below one half

Let $0<\alpha<1/2$ be fixed. Choose a positive integer $p$ with $p(1-2\alpha)>2\alpha$, and take $r=A c^p+3$ for a fixed integer $A$ large enough that $A^{1-2\alpha}\ge 71^{2\alpha}$. Since $m\le 71rc$, we have $s^\alpha=m^{2\alpha}\le r<2r+1$. The output length of the explicit board is polynomial in the length of the original formula, since $p$ is fixed. Sections 3–5 and the subdivision together give inverse maps on all completions. Without the switch in §3, this is a parsimonious reduction from #SAT. With the switch, the input with $w=0$ supplies an explicit completion, and all other completions correspond to the original satisfying assignments. A completion can be verified in polynomial time, including the requirement to differ from a supplied completion. The structural and local-support properties follow from §§7.1–7.3.

On sparse 3-SAT with $t$ variables and $O(t)$ clauses, the same argument as in §5 gives $c=O(t)$. After subdivision, $m/g\le(23+48r)c/(2r+1)\le24c$ and $s$ is polynomial in $t$ for fixed $\alpha$. A $2^{o(m/g)}\operatorname{poly}(s)$ algorithm for another-solution testing on the promised instances would therefore yield a $2^{o(t)}$ algorithm for sparse 3-SAT.

### 7.5. Exact counting when the girth is large

Let $N$ be the number of vertices in the input blank graph. Apply singles as in §2. A contradiction or a filled board yields 0 or 1 immediately. Otherwise delete isolated vertices from the remaining blank graph. Each active vertex has degree at least two, since a unit with one remaining blank would force that entry or certify a contradiction. Each degree is at most three, and the number $n$ of residual vertices satisfies $n\le N\le2m$. The residual graph is a subgraph, so its girth is at least the initial $g$. If the initial graph was a forest, the nonempty residual case is impossible.

Let $a$ be the number of degree-three vertices in the residual graph, so its average degree is $d=2+a/n$. For finite input girth $g=2\ell$, with $\ell\ge 2$, the even case of the irregular Moore bound gives

$$
n\ \ge\ 2\sum_{j=0}^{\ell-1}(d-1)^j
\ \ge\ \ell(1+a/n)^{\lfloor\ell/2\rfloor}.
$$

The second inequality keeps the final $\lceil\ell/2\rceil$ terms. Since $\log(1+x)\ge x/2$ for $0\le x\le 1$ and $\lfloor\ell/2\rfloor\ge\ell/3$, this implies $a=O((n/g)\log(2n/g))$. A three-candidate blank must have a degree-three row and column. With each such edge using two of the $3a$ incidences, $q\le3a/2$. Corollary 3 thus gives a time bound of $2^{O((N/g)\log(2N/g))}\operatorname{poly}(s)$. Using $N\le2m$ yields the time bound in Theorem 1. For $g\ge C m\log\log m/\log m$ the exponent is $O(\log m)$, and for $g\ge C m$ it is bounded by a constant. [Alon, Hoory and Linial, 2002, Theorem 1](https://doi.org/10.1007/S003730200002)

## 8. Reproducibility

The finite checks support the concrete construction. The proofs above apply at arbitrary order and do not rely on the reach of the enumeration.

- An Algorithm X enumerator verifies all eight clause inputs and their extension counts. It also checks 29 small exact-one instances by comparing complete assignments with the projected graph colorings, and runs 12 CNF reductions with and without a reference model. [Knuth, 2000](https://arxiv.org/abs/cs/0011047)
- Three independently materialized $529\times529$ Sudoku boards each have 52 blanks. A separate exact-cover encoding of the Sudoku constraints counts 0, 1, and 3 completions. After applying both kinds of singles, all three boards have 50 blanks, with 48 two-candidate cells and two three-candidate cells. Exact-cover enumeration and the ternary-cell branching algorithm give the same counts on the residual boards.
- The full graph colorings verify the comparator construction for $K=1,2,3,5,7,11,16,31$. The large Sudoku boards for this series are specified by the embedding and their sizes. The explicit board-level check uses the $529\times529$ cases.
- The polynomial-width counter agrees with 119,030 eligible records of the 4×4 truth table and gives 8 and 256 completions on the previously enumerated 9×9 and 16×16 fixtures, without a supplied solution.
- Four subdivided instances have 0, 1, 3, and 5 completions by independent exact cover on the precolored graph. The verifier checks the projected solution sets, the supplied references, the induced matching, and the local support of every candidate. A breadth-first calculation gives girth 36 on the first three and 96 on the last. This gives local support for every candidate across any 95 selected units containing its cell in the last instance. The subdivided Sudoku boards are specified by their embeddings, without materializing their full arrays.
- Three materialized $529\times529$ boards with the forced clause edges already filled have 66 active units each. The verifier enumerates the locally valid permutations and checks all original candidates in each active unit. A separate Sudoku exact cover again gives 0, 1, and 3 completions.
- Exact cover on transcriptions of Marx's Figures 1 and 2 gives two variable colorings and three clause colorings, one per allowed assignment of the ports. For Figure 4, equal allowed colors at the terminals give eight extensions in the original connector and one after fixing the cube. Unequal colors give no extension in either version.

From the workspace root, run the verifier with Python 3.10 or later. Its JSON records the actual counts and instance sizes.

```sh
python3 -B -m research.verify_three_candidates
python3 -B -m research.verify_local_consistency
```

The artifact consists of the [Boolean encoder](exact_one.py), [graph and counting code](three_candidates.py), [exact-cover verifier](verify_three_candidates.py), [local-support verifier](verify_local_consistency.py), and the two machine-readable reports on [candidate width](three_candidate_verification.json) and [local support](local_consistency_verification.json).

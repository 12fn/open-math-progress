# Two enumerations of the high-girth rows

## Statement and conventions

Let $C(n,s)$ count isomorphism classes of simple undirected connected graphs on $n$ vertices with maximum degree at most three, minimum degree at least two and girth at least $s$. Let $N(n,s)$ count those with a one-dimensional real adjacency kernel spanned by an everywhere nonzero vector. Isomorphism is arbitrary vertex bijection preserving adjacency, with no embedded structure, root, cycle, degree labelling or kernel vector distinguished.

**Theorem (computer assisted).** In the following table the first two columns after the order count candidates. The next three count nuts by exact girth 8, exact girth 9 and all girths at least 10. The last two are cumulative nut counts.

| $n$ | $C(n,8)$ | $C(n,9)$ | $g=8$ | $g=9$ | $g\ge10$ | $N(n,8)$ | $N(n,9)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
|21|9,909|861|5|1|0|6|1|
|22|34,688|2,475|0|0|0|0|0|
|23|125,811|7,381|46|13|0|59|13|
|24|477,021|23,456|2|2|0|4|2|

Orders 21 and 22 are controls for the nut counts in Coolsaet, Fowler and Goedgebeur, [Table 2](https://arxiv.org/pdf/1709.04254#page=12). Their chemical condition does not require minimum degree two. Connectivity at these orders rules out isolated vertices. At a leaf the adjacency equation would force the coordinate of its neighbour to vanish. Thus the extra restriction in $C$ costs no nuts. The candidate counts exclude leaves by design.

## Independent verifier and completeness

The following argument and `check.cpp` suffice with the certificates. They require no output or source from the BFS implementation apart from the records under test.

### Growth by paths

Generate to order 24, starting with every cycle of length 8 through 24. From each current graph $H$ do both of the following in every possible way within the vertex budget.

1. Join distinct degree-two vertices $u,v$ by a path of length $l\ge1$ whose internal vertices are new. Require $l+d_H(u,v)\ge 8$.
2. Join a degree-two vertex by a path of length at least one to one vertex of a fresh cycle of length at least eight. All vertices outside $H$ on the path except its endpoint are new and off the cycle.

Both preserve the candidate conditions. In the first move every new cycle traverses the whole path and an old $u,v$ path, with the shortest possible length given by the test. This also prevents a parallel edge. In the second move the stem edges are bridges in the result. Both moves increase the number $t$ of cubic vertices by two, including a path of length one with no change of order in the first move. The handshake identity makes $t$ even. Processing the pairs $(n,t)$ lexicographically therefore suffices.

To prove coverage, take any target and start with any cycle in it. Such a cycle exists since an endpoint of a longest simple path has at least two neighbours, all on that path. At each stage keep a connected subgraph $H$ of minimum degree two, with only the edges already used. If it is proper, connectivity gives an unused edge at some $u$ of $H$. In $H$ this vertex has degree two. Follow that edge, continuing through new vertices without immediate reversal until first hitting $H$ or repeating a new vertex. Continuation is possible by minimum degree, and finiteness forces a hit. A hit on $H$ cannot be a return to $u$, since two unused incident edges would be needed there. A different old endpoint has degree two in $H$, giving the first move. A first repetition of a new vertex gives the second move, with the initial segment to the first occurrence as stem. In either case additional target edges between vertices already present may be left for later. The girth conditions hold because the result is a subgraph of the target. Each step adds edges, so this reaches the target. This proof also covers cut vertices and bridges.

In `children`, $k$ counts internal path vertices. The path version loops over unordered endpoints, the stem version over single endpoints and all fresh cycle lengths. There is one placement up to isomorphism for a fixed choice in each move. `reconstruct` and `remember` keep one representative of each class. Replacing a parent by an isomorphic one loses nothing since isomorphisms transport all allowed choices.

### How equality and completeness are checked

The verifier computes for each vertex a number from successive distance shells, each described by its size and number of degree-three vertices. It groups graphs by an order-independent sum of functions of these numbers. Isomorphic graphs have equal keys and corresponding vertex numbers, including under the specified unsigned wraparound. No uniqueness assumption about these numbers enters the test.

Within a bucket, `Item::extend` maps vertex 0 first, then an unmapped neighbour of the mapped set (available by connectivity). It tries all unused vertices of matching number consistent with every adjacency and nonadjacency to the mapped vertices. Thus a success certifies an actual isomorphism and a matching isomorphism can always be followed to success. All vertex sets here fit in 24 bits. The independent generation finishes **before** reading the first certificate graph.

The verifier decodes every graph, checks simple graph6 syntax and padding, degrees, connectivity, cubic count and exact girth. For each BFS source, a nontree edge $ab$ gives $d(a)+d(b)+1$ as an upper bound on the girth by taking its fundamental cycle. Endpoints of an edge have levels differing by at most one. The code counts a nontree edge when the other vertex is already discovered at the same or greater depth. This sees each such edge from a shallower endpoint or at equal depth. From a source on a shortest cycle of length $g$, some edge of that cycle is outside the BFS tree. For any cycle edge, the two arcs from that source to its endpoints avoiding the edge have lengths summing to $g-1$, so the bound on that nontree edge is at most $g$. Minimizing gives exactly $g$.

A record must mark a previously unmarked isomorphism class in its bin. At end **every** generated class at all four reported orders must be marked, including classes whose records have no positive witness. This establishes a bijection with the entire candidate census. The verifier recomputes all nonempty $(n,g,t)$ bins and compares them with `cert/counts.tsv`.

### Verifier's integer test

Write $A$ for the adjacency matrix, and $B_i$ for the matrix with row and column $i$ deleted. For real symmetric $A$ the nut test is equivalent to
```math
\det A=0,\qquad \det B_i\ne0\quad\text{for every }i.
```
Indeed a nonsingular deletion and singularity imply nullity one. If a nonzero kernel vector vanished at $i$, the corresponding deletion would be singular. Conversely, given a full generator $x$, if $B_i y=0$ for $y\ne0$, insert a zero at $i$ in $y$ to get $z$. Then $Az$ is supported at most at $i$ and $x^T Az=0$ by symmetry. Since $x_i\ne0$, $Az=0$, contradicting uniqueness up to scaling. This is also related to [the paper's Theorem 2.1 and Lemma 2.2](https://arxiv.org/pdf/1709.04254#page=5).

The verifier uses fraction-free elimination with row pivoting. To justify the arithmetic, after $k$ pivots let $P$ be the leading $k$-square block in the current row order of the original matrix and $p=\det P$ (initially 1). Each trailing entry is the determinant bordering $P$ by the corresponding row and column. This is true initially. Such entries equal $p$ times the entries of the Schur complement, by clearing the lower left block with $P^{-1}$. For a next pivot $a$ and trailing entries $b,c,d$ forming the block
$`\left(\begin{smallmatrix}a&b\\ c&d\end{smallmatrix}\right)`$,
the two-row, two-column border determinant is therefore $p(ad-bc)/p^2$. This gives exactly the update $(ad-bc)/p$, preserving the invariant. Swapping two remaining rows permutes the corresponding borders and costs one sign at the end. A missing pivot means a zero column in the Schur complement and determinant zero. All divisions are checked for exactness.

Each row of each minor has norm at most $\sqrt 3$. Hadamard's inequality bounds the absolute determinant by $3^{12}=531441$, so even the numerator before division is bounded by $`2(531441)^2<2^{63}`$. The code uses signed 64-bit integers for these calculations. For each positive it also checks the supplied nonzero last principal determinant and the primitive, full, last-entry-positive integer vector by direct substitution. For a negative it rejects any purported witness.

## Independent search used to produce the records

### Outward generation from a shortest cycle

`search.cpp` loops over every possible exact girth $s=8,\ldots,n$. Fix an oriented shortest cycle. It has no chord, and no two vertices on it have a common neighbour **off** it. Otherwise there would be a cycle of length at most $`\lfloor s/2\rfloor+2<s`$. Thus the initial external neighbours are distinct and described by one bit per cycle vertex. Try all words with at most $n-s$ ones, keeping the numerically least one from each orbit under cyclic shifts and reversal (`seed`). This only chooses a convention for numbering the cycle. Each attached vertex is queued in increasing order of its cycle neighbour.

`visit` processes the oldest pending vertex. Cycle vertices are already finished. Pending vertices have at least one incident edge. The current vertex can take up to two more edges, ending at pending vertices of remaining capacity or at fresh vertices appended to the queue. The cases are zero additions, one fresh, two fresh, one pending, one of each, and two pending in increasing order. For an edge to a pending vertex `farEnough` excludes exactly the vertices within distance $s-2$ in the current graph. A second such edge is tested after inserting the first. This is necessary and sufficient to avoid any cycle shorter than $s$ and excludes repeated edges. Fresh vertices cannot yet close cycles. On completing a vertex its degree must be two or three. Two siblings discovered together may be ordered by nondecreasing final degree, since at discovery they are indistinguishable and either order can be chosen in following a target. At the check of the second sibling, the degree of the first is already final. Saturated vertices need no further edges.

Following any given target in this queue order is possible since every partial graph is a subgraph and the only ordering restrictions just described can be met. If the queue empties in a connected target, all vertices have been discovered. Conversely each accepted traversal ends with all degrees valid, exactly $n$ vertices, connectivity by construction, no shorter cycle, and the original $s$-cycle.

### Canonical form

`label` starts with a single colour and refines by the old colour and sorted multiset of neighbour colours, padded by 31 if necessary. Sorting distinct keys gives invariant consecutive colour numbers. Vertex index breaks sort ties only and is dropped for colour equality. At stability, choose the earliest smallest nonsingleton cell, give each possible member in turn a fresh singleton colour, and recurse. Cells never merge and every branching step increases their number. At a discrete colouring, record all adjacency rows in colour order. The minimum over branches is invariant under isomorphism by induction, since all choices correspond under relabelling. Conversely equal leaf codes exhibit a bijection preserving adjacency. Hash-table equality uses all rows. Different iterations of the girth loop are disjoint since each graph has its prescribed exact girth.

### Modular test in the search

Following the last-vertex criterion of Coolsaet, Fowler and Goedgebeur, partition $A$ as $`\left(\begin{smallmatrix}B&b\\ b^T&0\end{smallmatrix}\right)`$. Reject singular $B$ by the deletion argument. Otherwise set $y=B^{-1}b$. A full one-dimensional kernel exists exactly when every $y_i\ne0$ and $b^T y=0$, with generator $(-y,1)$. This follows immediately from the block equations, since the first coordinates are fixed by the last one.

The search performs Gauss–Jordan elimination modulo $p=1000003$, checked prime by trial division. Residue products use 64-bit arithmetic and reductions, and the unreduced dot product sums at most three residues. Invertibility of $B$ and vanishing of $`\det A=-\det B\, b^T y`$ are determined exactly since $p>531441$. Each coordinate of $`\det B\,y`$ is a signed minor of size $n-1$ by Cramer's rule. These minors and $\det B$ have absolute value at most $`3^{23/2}<p/2`$. Centered residues therefore recover them uniquely, including zero tests. Divide the resulting integral generator by the gcd and choose its sign. The search checks the row equations as well.

## Computational conclusion

The successful bijection, integer test and bin comparison in `./scope ./verify` give the displayed table by summation. The search replay `./scope ./replay` independently reproduces the certificates. See [README.md](README.md) for the format, mutation commands, and scope of additional Lean checking. In particular the two last columns at order 24 count only four isomorphism classes in total since the two at girth nine are included in the four at girth at least eight.

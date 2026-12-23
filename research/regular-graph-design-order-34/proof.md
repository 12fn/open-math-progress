# Cubic neighbourhood designs of orders 34 and 28

## Statements

In [Forbes and Rutherford, arXiv:2409.10159v2, Theorem 5.2, p. 9](https://arxiv.org/pdf/2409.10159v2#page=9), the exact qualification on existence is

> except for n ∈ {16, 22} and except possibly for n ∈ {28, 34}.

We address their construction in §§1–2 and 5. A design here includes all closed neighbourhoods of a simple cubic graph of girth at least five. Every block is a four-element set, replication is constant, an edge occurs twice and a nonedge once.

**Theorem A.** Such a design exists on 34 points, even with a connected graph and an automorphism of order four.

**Theorem B.** If such a design exists on 28 points, its graph is connected, nonbipartite and of girth five or six. The design has trivial automorphism group. This last condition is on the full block set. It does not imply that the cubic graph itself has trivial automorphism group.

Theorem A settles the 34 case. Theorem B is a necessary condition. It does not by itself decide order 28. That order was later excluded by computer search, see [cubic neighbourhood design spectrum](../cubic-neighbourhood-design-spectrum/README.md).

## Reduction

Write $A$ for the adjacency matrix. Two vertices occur together in the closed neighbourhood of each common neighbour. When adjacent they occur also in the two blocks centred at the endpoints. Girth at least five makes these the only occurrences of an adjacent pair and gives at most one occurrence of a nonadjacent pair. Thus the remaining pairs form the graph

$$
 H=\overline{G^2},\qquad A_H=J+2I-A-A^2 .
$$

Here $J$ is all ones. Each point has three neighbours and six distinct vertices at distance two. A completion amounts exactly to partitioning the edges of $H$ into four-cliques. Each point then occurs in $4+(n-10)/3$ blocks and the number of remainder blocks is $n(n-10)/12$. Repeated four-sets in the full list would force all their pairs to be edges of the cubic graph, contradicting the girth condition.

## Theorem A. A short construction

Let $s$ cycle each successive group of four labels from 0 through 31 in increasing cyclic order and interchange 32 and 33. Take the orbits under $s$ of the following pairs as edges and of the following four-sets as remainder blocks. Use each distinct translate once. Complete the list of blocks with all 34 closed neighbourhoods.

```orbits
7 8
3 12
8 16
13 16
3 20
4 20
20 22
5 24
19 24
24 26
10 28
14 28
28 30
0 32
32 33

4 6 8 10
12 14 16 18
0 6 7 12
6 13 14 24
3 7 28 29
4 16 24 32
4 19 21 28
5 8 20 32
11 27 28 32
12 17 29 32
0 15 20 24
2 9 10 12
10 16 17 20
13 20 23 28
1 2 11 16
0 25 26 28
9 22 24 28
1 18 23 24
```

The nine closed neighbourhoods at multiples of four, in order of centre, are

    0 13 21 32     4  9 20 27     7  8 16 30
    3 12 19 30     8 13 16 25     3  4 20 22
    5 19 24 26    10 14 28 30     0  2 32 33

Thus the graph is cubic. Vertices 32 and 33 are adjacent and together reach all of group 0 in one step. From group 0 the matchings reach all of groups 3 and 5, from these all of groups 4, 7 and 1, and from group 1 all of groups 2 and 6. This proves connectivity. The two short remainder orbits have length two and each of the other sixteen has length four.

For a check requiring only small sums, index the groups from 0 through 8. For $i<j$ take the pairs $(4i,4j+t)$ with $t$ running from zero up to one less than the size of group $j$. On the diagonal take offsets 1 and 2 in a four-group and offset 1 in group 8. This represents all unordered pair orbits. Each string in the following table gives the neighbourhood counts in increasing offset order.

~~~counts
0 01 0100 0000 0200 1000 0201 0000 0001 21
1 - 00 0200 0000 0110 2010 0102 0001 00
2 - - 00 1100 2000 0001 0110 1020 00
3 - - - 00 0002 1000 1000 1020 01
4 - - - - 00 0000 0201 0011 00
5 - - - - - 02 0001 0000 01
6 - - - - - - 02 0000 00
7 - - - - - - - 02 00
8 - - - - - - - - 2
~~~

For clarity, to reproduce the sums, for each pair $P$ and each displayed representative $B$ in the relevant block list, add

$$
 \frac{|\{a\in\{0,1,2,3\}: P\subseteq s^a B\}|}
 {|\{a\in\{0,1,2,3\}:s^aB=B\}|}.
$$

For the remainder list this gives 1 at every zero of the table and 0 elsewhere. For example the first entry 01 comes from the pair $(0,1)$ missing from the neighbourhoods and $(0,2)$ occurring in the neighbourhood at 32. The former is supplied by translating $\{1,2,11,16\}$ backwards once. Twos coincide exactly with edges. Thus no adjacent pair has a common neighbour and no other pair has two. This proves the girth condition as well as the required multiplicities. The resulting 102 blocks have replication 12. The permutation $s$ preserves both lists and has order four.

The expanded certificate is in [cert/34.txt](cert/34.txt). The direct pair check and the Lean proof are independent of the way the representatives were found.

## Theorem B. Connectedness and local restrictions

At order 28 there must be 42 remainder blocks with replication six. Let $M$ be their point-by-block incidence matrix. Then

$$
 MM^{\mathsf T}=6I+A_H=8I+J-A-A^2.
$$

For a disconnected cubic graph a nonzero vector constant on each component and orthogonal to the all-ones vector is an eigenvector of $A$ of eigenvalue 3. The right side acts on it by $-4$, contradicting positive semidefiniteness. More generally every eigenvalue $t$ on that orthogonal complement satisfies $t^2+t\le 8$.

There is another useful necessary condition in girth five. Let $C$ be any pentagon and $Y$ the five off-cycle neighbours, which are distinct by girth. For $X=C\cup Y$ the remainder blocks have total intersection size 60 with $X$, so

$$
 e_H(X)=\sum_B\binom{|B\cap X|}{2}\ \ge\ \sum_B(|B\cap X|-1)=18 .
$$

No pair of $C$ is available in $H$. Each member of $Y$ can pair with at most two members of $C$ and there are ten possible pairs within $Y$. An edge between two members of $Y$ would lose their pair and at least two further cross pairs from this upper bound of 20. Indeed their two attachment points cannot be consecutive, by girth, so each endpoint loses the other attachment point. Hence $Y$ is independent in $G$, and at most two pairs in $Y$ can have a common neighbour.

## How the finite exclusions work

Each of the three checks below is a finite proof by replay. Input files are given in [README.md](README.md). The source files named here suffice for verification without the search programs.

For the two unrestricted block checks, [cover.hpp](cover.hpp) lists all four-subsets and keeps precisely those with six residual edges. Each uncovered edge carries a word with one bit for each surviving clique containing it. The program checks capacity first. The all-ones word marks covered edges. Pick an uncovered edge with the fewest options. For each remaining clique through it, delete from all lists every clique meeting the choice in at least two vertices, then mark its six edges covered. Earlier covered edges stay marked. A zero word is failure and no edges left is success. By induction on the number of edges left, this tries every possible partition. A discovered partition makes the verifier reject the exclusion.

### 1. Graphs of girth at least seven

[verify7.cpp](verify7.cpp) verifies each of the 21 adjacency tables in [cert/g7.txt](cert/g7.txt). Each line gives 28 neighbour masks, bit $j$ representing vertex $j$. The ball of radius three about each vertex must have the full tree size $1+3+6+12=22$. This is equivalent to girth at least seven for a cubic graph. A collision of two nonbacktracking paths from the root of lengths at most three gives a cycle of length at most six, and a root on a cycle of length at most six has such a collision. All graphs here are connected since each component would need at least 22 vertices.

To prove completeness, prescribe the rooted tree on labels 0 to 21 in breadth-first order, children in consecutive groups, and leave six more labels. Count all labelled completions. The procedure **complete** uses increasing vertex order and fills missing neighbours in increasing order. An added edge is legal exactly when its current endpoints are at distance at least six or disconnected. A shorter distance would create a forbidden cycle, and every forbidden cycle has a last edge. Among the six labels initially outside the tree, those still unused are interchangeable and have the largest labels. At a given row, after the selected old neighbours, fill its $k$ remaining slots from the $u$ unused vertices in $\binom{u}{k}$ ways, recursing only on the first such choice. The other choices have equally many continuations by relabelling unused vertices. The recursion also explores every possible next old neighbour. A residual component entirely on unused labels cannot occur. The direct count is **486,144,000**.

The program also enumerates every isomorphism between pairs of input graphs and every automorphism by extending a partial bijection one vertex at a time, testing all earlier adjacencies and nonadjacencies. It rejects isomorphic entries. A graph $G$ accounts for

$$
 \frac{28\cdot 3!\cdot 2^9\cdot 6!}{|\mathrm{Aut}\,G|}
$$

completions. Choose the root, order its three neighbours, order the two children at each of the next nine internal vertices and assign the last six labels. Exactly the automorphisms identify such labellings. The sum equals the direct count, proving completeness. The unrestricted block check rejects every one of these graphs.

### 2. Bipartite graphs

Read [cert/bip.txt](cert/bip.txt) as incidence matrices. Each row of the file supplies fourteen masks for the neighbourhoods in the opposite part. Cubicity makes the parts equal, and no four-cycle means the triples on one part form a linear system, in which no pair occurs twice. The checker [verifyb.cpp](verifyb.cpp) verifies these conditions and rejects duplicates up to arbitrary graph isomorphism, including exchanges of sides. It compares all graphs with equal sorted signatures of closed walk counts at lengths six and eight. Different signatures preclude isomorphism. Within a class it counts all adjacency-preserving bijections by partial extension, also giving the exact automorphism order for each graph.

For a graph with $c$ components, its contribution to the number of unordered linear triple systems on 14 labelled points is

$$
 2^c\cdot14!\,/\,|\mathrm{Aut}\,G|.
$$

There are two choices for the point side in each component, followed by the labelling. The action of the automorphism group on these choices is free since fixing all labelled points fixes each distinct triple. Two choices yield the same system precisely when related by an automorphism.

Here is the independent count in [censusb.hpp](censusb.hpp). Process points $x$ in order, creating all still needed triples at $x$ using larger points. Bookkeep used pairs and remaining degrees. Previously unseen points are interchangeable. In a row, each new triple uses two old partners, one old and one fresh, or two fresh ones. Process triples with an old partner in increasing order of least old partner. In the two-old case test the pair of partners too. The recursion explicitly loops over the old partners, never reusing a pair or exceeding degree three.

Suppose there were $u$ fresh points before the row, excluding $x$. For $a$ mixed pairs and $b$ entirely fresh pairs, multiply the count of one canonical continuation by

$$
 \frac{u!}{(u-a-2b)!\,2^b b!}.
$$

Indeed the mixed pairs have distinct old partners, and the remaining pairs are unordered internally and among themselves. Any choices have equally many continuations by a permutation of the originally fresh labels. The code introduces fresh labels consecutively, giving new points remaining degree two. If the next point to process has never been used, it starts with degree requirement three. This covers disconnected configurations as well. Only entries for pairs with the smaller partner still unprocessed matter. The recursion terminates when the last row has no unfilled slot.

The direct count and the sum over the **11,416** representatives agree at **1,815,067,494,583,200**. The count fits unsigned 64-bit arithmetic even using the upper bound $42!/(6^{28}14!)<2^{64}$ from partitioning three distinguishable copies of each point into unordered triples and dividing by the multiplicity of each linear system. Intermediate subtree totals count only choices extending a prescribed prefix.

For **11,228** representatives, [cert/prices.gz](cert/prices.gz) supplies integer weights $w_e$ on the 252 residual edges. The checker verifies for every residual four-clique $K$ that

$$
 42 \sum_{e\in E(K)}w_e < \sum_{e\in E(H)}w_e.
$$

Summing over a putative partition gives a strict contradiction. Weights are bounded in absolute value by $10^9$ in the checker and sums use signed 64-bit arithmetic. A record starts with 252 and then the weights in increasing order of the larger endpoint and then the smaller, numbering row vertices 0–13 and column vertices 14–27. A record consisting of zero requests the unrestricted block check instead. All **188** such checks reject a partition. No numerical convergence assumption is involved.

### 3. Symmetry of the design

A permutation preserving all blocks preserves the edges by pair multiplicities, hence also the closed neighbourhoods and the remainder. From any nonidentity such permutation, raising it to a suitable power gives one of prime order $p$. We now derive all cases for [verify28.cpp](verify28.cpp). Write $f$ for the number of fixed vertices and $m=(28-f)/p$ for the number of moving orbits.

**Odd primes.** For $p>3$, fixing a vertex fixes all its neighbours and hence the whole connected graph. Thus $p$ divides 28, giving $p=7$ and $f=0$. For $p=3$, two adjacent fixed vertices force all their neighbours to be fixed, and the same conclusion propagates. Thus fixed vertices are independent, and each is attached to a triple forming one moving orbit. These triples are distinct, since two fixed vertices sharing a neighbour would share three. Hence $4f\le28$ and $f\equiv1\bmod 3$. Every pair of fixed vertices is residual and lies in a unique remainder block, which must itself be fixed. Such a block containing two fixed points has all four points fixed. Consequently $6$ divides $\binom f2$, eliminating 7. This leaves $f=1,4$.

**Involutions.** Write $F$ for the graph on fixed vertices. Degrees in $F$ are one and three, since the action on three neighbours fixes one or three. Each degree-one vertex (leaf) has its other two neighbours in a moving pair. A moving pair cannot attach to two fixed vertices, by the girth condition. Let $l$ count leaves, equivalently attached pairs, and let $d$ count moving pairs with an internal edge. These classes are disjoint by triangle-freeness. A moving pair with a common neighbour has a unique one, necessarily fixed. There are therefore

$$
 R=m-l-d
$$

residual moving pairs. The number of residual pairs among the fixed vertices is

$$
 B=\binom f2-\frac{3f-2l}{2}-3(f-l)
   = f(f-10)/2+4l .
$$

Indeed a common neighbour of two fixed vertices must be fixed, and the degree-three vertices of $F$ each give three paths of length two.

Count residual pairs with one fixed and one moving vertex. Of $2mf$ cross pairs, $2l$ are edges and $6l$ are at distance two. Each cross edge extends through the fixed endpoint to one other fixed point and through the moving endpoint to two other moving points. The resulting paths are distinct and have distinct endpoint pairs by girth. Each moving point is in six remainder blocks. Only a fixed block can contain two or more fixed vertices, since a pair of them would determine that block. A fixed block through a moving point contains its partner and at most two fixed points. There is at most one such block and only points in the $R$ residual moving pairs can have one. Thus

$$
 2mf-8l\le 12m+2R,\qquad (f-7)m\le3l-d .
$$

Since $m>0$ and $l\le m$, even $f$ is at most ten.

* If $f=10$ we have $m=l=9$, $d=R=0$. The fixed graph is a three-leaf star and three separate edges. A fixed vertex on a separate edge has eight residual fixed partners. They would all have to occur in all-fixed blocks, impossible since each such block through it gives three partners.
* For $0<f\le8$, $F$ is a forest. Otherwise the shortest cycle of length $g\ge5$ in $F$ has no chord and needs $g$ distinct outside neighbours. A shared outside neighbour would yield a cycle of length at most $\lfloor g/2\rfloor+2<g$. If the forest has $c$ components, summing degrees gives $l=f/2+c$.
* For $f=8$ there are at least five leaves. Then $B\ge12$ and $R\le5$, so an all-fixed remainder block is necessary. The four closed neighbourhoods in $F$ of its points must be disjoint, forcing all four to be leaves. If $l=5$ there are only three possible parents. If $l=6$, the two degree-three vertices either form two stars or are joined with a separate edge elsewhere. If $l=7$ there is a star and two separate edges. In each case one can take at most one leaf per parent and at most one endpoint per separate edge, giving at most three. If $l=8$ there are four separate edges. Now $B=24$, $R\le2$, and after using all-fixed blocks the number of fixed pairs still to cover must be a multiple of six at most two, hence zero. Four blocks would be transversals of the four edges covering every cross pair. Each point would occur twice, so any one block must meet the other blocks in four incidences, impossible with three other blocks meeting it at most once each.
* When $f\le6$, four disjoint closed neighbourhoods in $F$ are impossible. The same is true vacuously for $f=0$. A fixed remainder block consists of two fixed points and a moving pair, or two moving pairs. Every residual pair fixed as a set has to occur in such a block. Therefore $B\le R$ and $(B+R)/2$ is the number of fixed blocks, necessarily even since there are 42 blocks. In particular at $f=6$ the forest must have $l=4$ since $l\ge5$ gives $B\ge8>R$.

These equations give exactly the following parameter lists before the graph checks.

| $p$ | $f$ | $l$ (attached orbits) | fixed graph | $d$ |
|---|---|---|---|---|
| 2 | 0 | 0 | empty | 2, 6, 10, 14 |
| 2 | 2 | 2 | one edge | 3, 7, 11 |
| 2 | 4 | 3 | three-leaf star | 1, 5, 9 |
| 2 | 4 | 4 | two edges | 0, 4 |
| 2 | 6 | 4 | two adjacent centres each with two leaves | 3 |
| 3 | 1 or 4 | $f$ | isolated points | 0 |
| 7 | 0 | 0 | empty | 0 |

For odd primes $d=0$ denotes absence of involutory internal edges. Internal cycles for $p=7$ are accounted for separately below.

**Enumeration of the moving part.** Label each moving orbit by residues modulo $p$ so the permutation adds one. Between two different orbits every edge orbit is a matching $a\mapsto a+s$ for a shift $s$. Inside one orbit of odd prime size any edge orbit is a cycle given by a nonzero shift. This cannot occur for $p=3$. For $p=2$ an internal edge is already counted by $d$. The moving quotient therefore has degree two at the $l+d$ special orbits and three elsewhere, counting a loop twice. For $p=2$ two matchings between the same orbits would form a four-cycle, as would a matching between two orbits with internal edges.

Number attached orbits first, each distinctly marked by its fixed neighbour, then the $d$ orbits, then the rest. The verifier fills the upper triangle of the multiplicity table row by row with the remaining degree bounds. A loop uses two units. The only ordering condition sorts still-interchangeable columns in nonincreasing order of their current entry. Indeed among vertices strictly after the current row with equal kind and identical previous entries, an arbitrary permutation preserves everything already prescribed before this row. Sorting within each tied interval therefore loses no type. Initial order is by kind and subsequent keys refine these intervals. With no attachments the quotient must be connected. Otherwise every component must meet an attachment. The test permits extra graphs if the fixed part does not end up connecting everything. Shape deduplication requires an explicit kind-preserving permutation matching every multiplicity. Hashes only narrow the comparisons.

The verifier selects a spanning forest on the moving quotient. Changing the origin within each orbit sets the shift of one matching on each forest edge to zero, by working outward from the roots. All other shifts are tried, including both orientations of loops. Repeated edges or loops on actual points are rejected. Degree and common-neighbour tests on the expanded graph give exactly the girth and degree requirements.

**Invariant block check.** Use one column per orbit of residual unordered pairs. Enumerate all residual four-cliques by intersecting successive sets of larger neighbours. Keep one representative per block orbit and discard an orbit if two distinct translates intersect in two or more points. It suffices to compare each translate with the original, by applying a common inverse translation. A retained orbit covers every pair in each of its represented columns exactly once, by invariance and the intersection test. This also handles singleton orbits. Conversely every invariant remainder set is a union of retained orbits. The bit-vector recursion tries each live row through a least-supported uncovered column, deleting all rows sharing any of its columns. The same induction as for the unrestricted check applies.

The census certificate [cert/28.txt](cert/28.txt) has records $p,f,l,d,Q,T,V,0$. The verifier fixes all required parameter tuples internally. It recomputes the number $Q$ of quotient shapes, the number $T$ of simple expanded assignments and the number $V$ passing the degree and girth conditions. These count the stated enumeration, with possible repeated isomorphism types of lifts. The last entry requires no successful cover, checked by full traversal. A different spanning forest gives the same shift counts. Shifts on distinguishable parallel edges are normalised by the chosen forest, and changing the origins gives a bijection of normalised assignments between any two forest choices. All records pass. This completes Theorem B.

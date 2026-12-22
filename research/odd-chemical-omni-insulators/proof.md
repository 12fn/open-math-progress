# Odd molecular graphs with a singular deck

## Statements and translation

[Birkinshaw, Fowler, Goedgebeur and Jooken, MATCH 93 (2025), 379–413](https://match.pmf.kg.ac.rs/electronic_versions/Match93/n2/match93n2_379-413.pdf#page=14), p. 392, ask

> Question 1. Does there exist a chemical ipso omni-insulator of odd order?

[Gutman, Furtula, Farrugia and Sciriha, Croat. Chem. Acta 89 (2016), 449–454](https://www.um.edu.mt/library/oar/bitstream/123456789/28164/1/Constructing_NSSD_Molecular_Graphs_2016.pdf#page=6), p. 454, state

> Conjecture. There are no NSSD molecular graphs with an odd number of vertices.

The answers are **yes** and **false**, respectively.

The base graph here is finite, undirected, simple and connected. Both papers impose maximum degree at most three (MATCH §§3–4 and the definition of chemical graph, Croat. Chem. Acta p. 449). All edges have unit weight. Let $`A`$ be its ordinary zero-one adjacency matrix. In MATCH a loop at $`i`$ in the conduction graph represents conduction at the Fermi level when both contacts are at $`i`$. The ipso omni-insulation condition is absence of all these loops. By Theorem 3 this requires nullity zero. By Theorem 2 in that case booleanising the inverse places a loop exactly when the corresponding diagonal entry is nonzero. Thus the test is
```math
\det A\ne0,\qquad (A^{-1})_{ii}=0\quad\text{for every }i.
\qquad\text{(1)}
```
Equivalently, by the cofactor formula, every principal submatrix obtained by deleting one row and the corresponding column has zero determinant while the whole matrix is nonsingular. Those submatrices are the adjacency matrices of the cards in the deck. This is precisely NSSD (2016, p. 450). Interlacing gives nullity one on each card, also agreeing directly with the insulating ipso row of MATCH Table 1.

No requirement is imposed on conduction at distinct sites. The separate MATCH Question 2 asks for isomorphism to the conduction graph. We make no inference about that question.

## A small certificate and further seeds

For an explicit proof of existence take the undirected graph given by the following upper-triangular adjacency list. Omitted rows have no larger neighbours.

```
0 11 20 41
1 9 13 24
2 30 43
3 5 7 15
4 16 17 32
5 7 23
6 10 22 25
7 27
8 20 26 33
9 48
10 22 39
11 12
12 14 36
13 14
14 36
15 16
16 45
17 18
18 19 21
19 20
21 22
23 24
24 44
25 26
26 42
27 28
28 29 31
29 30
30 38
31 32
32 40
33 34
34 35 37
35 36
37 38
38 47
39 40
40 46
41 42
43 44
45 46
47 48
```

The accompanying table **odd49.table** is a short integer proof. Each line has a vertex, its full neighbour list, and one row of $`C`$ in columns 0 through 48, using consecutive lower-case letters from a to q for the integers from −8 through 8 (i means zero). Check the lists against the edges. For each vertex $`v`$, the letter at position $`v`$ of its own row is i. Adding the two or three rows indexed by its neighbours gives 4 at position $`v`$ and zero everywhere else. This is exactly $`AC=4I`$, so $`A^{-1}=C/4`$. The tests require just integer additions. **verify.py** performs them all. The separate Lean proof uses the same graph renumbered by breadth-first traversal and independently checks the scaled product, diagonal and graph conditions.

Here are additional finite data. The third column counts vertices of degree two. P indicates an included sphere embedding. A dash means nonplanar according to NetworkX; no certificate is included.

|Order|Edges|Twos|Determinant|Girth|Embedding|
|---:|---:|---:|---:|---:|:---:|
|49|61|25|−32|3|–|
|51|65|23|32|3|–|
|59|75|27|512|7|–|
|61 (girth seed)|78|27|−512|7|–|
|61|79|25|−32|3|P|
|63|81|27|32|3|P|
|71|89|35|32|4|P|
|73|91|37|−32|4|P|
|97 (first example)|122|47|512|4|–|

All rows satisfy (1). For each of the first eight rows, deleting any vertex leaves a connected graph. The certificates consist of two-column edge lists with vertices numbered from zero, plus cyclic orders for rows marked P. For each order the checker constructs the graph, checks simplicity, degree and connectedness, and for the new seeds checks connectivity after each deletion. It finds girth by removing each edge and measuring the shortest remaining path between its endpoints. Banning just the forward direction suffices since a shortest path to the second endpoint cannot leave it before arriving. For a rotation it checks each list is a permutation of the neighbours. It counts the cycles of the permutation taking a dart $`(u,v)`$ to $`(v,w)`$ for $`w`$ the cyclic predecessor of $`u`$ at $`v`$. Gluing oriented vertex discs by untwisted edge bands gives an orientable surface with these boundary cycles. Capping them gives a closed connected surface. The checked Euler characteristic $`n-m+f=2`$ makes it a sphere.

For the arithmetic, **check.py** performs fraction-free elimination on $`[A\mid I]`$, clearing above and below each pivot. With row swaps counted separately, the last pivot is the determinant up to their sign. This follows by the bordered-minor identity described below, applied to the active lower block. As a safeguard independent of that computation, for the resulting integer right block $`M`$ and last pivot $`d`$ the checker explicitly requires $`d\ne0`$, $`AM=dI`$ and $`M_{ii}=0`$ for all $`i`$. These identities alone certify (1).

### Provenance and construction

The 97-vertex graph was the first example found in this project. Its starting point is the 15-vertex example cited by MATCH Fig. 2 ([House of Graphs 35457](https://houseofgraphs.org/graphs/35457)). A dependency-free script records the reconstruction. At each old vertex its neighbours are arranged in three groups. Send each nonsingleton group through a fresh two-edge path and repeat recursively at the far end. Connect the resulting ports by the old edges, inserting two vertices on each edge where the recorded endpoint parities disagree. These parities are depths in the group tree modulo two, optionally reversed throughout one tree. **rebuild.py** contains the trees and reversals and compares the full output with the stored edge list. The proof uses the resulting graph directly.

The smaller examples started from the 11-vertex graphs of **Fig. 2 of the 2016 paper**. During discovery we also allowed signs. An elementary basis change adding a multiple of coordinate vector $`j`$ to basis vector $`i`$ performs the corresponding simultaneous row and column operation on a symmetric form. Its inverse undergoes the inverse change on the other index. For instance if $`A_{ij}=(A^{-1})_{ij}=0`$ and both diagonals vanish, both still vanish after this change. We tried more general combinations, seeking sparse signed forms. We split high-degree vertices using trees as above and represented sign changes by paths. The 49-vertex graph can be reproduced from the signed word specified in the discovery scripts. No completeness or optimality of these heuristics is used.

For context, here is the planar crossing construction. Suppose $`ab,cd`$ are disjoint edges and $`B=A^{-1}`$ has $`B_{ac}=B_{bd}=0`$. Delete the edges and give $`a,b,c,d`$ new neighbours $`u,v,w,x`$, respectively. Add two more vertices $`p,q`$ and the edges
```math
up,wp,pq,vq,xq,ux,vw.
```
The perimeter is $`u,p,w,v,q,x,u`$ with chord $`pq`$, giving the required alternating order. Eliminate $`p,q`$ by a Schur complement. This subtracts one on each pair joining $`\{u,w\}`$ to $`\{v,x\}`$, leaving only the edges $`uv,wx`$ of weight −1 among the four terminals. Eliminating those two pairs restores the original matrix. Both pivot blocks are invertible. In solving the expanded system with input supported on old vertices, the terminal outputs equal the old outputs at $`b,a,d,c`$, respectively, and the outputs at $`p,q`$ are minus the sums at $`a,c`$ and $`b,d`$, respectively. The isolated six-vertex block is nonsingular by the same pivots, and bipartite, so its inverse diagonal is zero. By block inversion the correction to this diagonal consists of the quadratic forms of $`B`$ on the just-described transfer rows. They all vanish. This proves (1) survives the replacement. The rotation certificates check the actual planar results independently of the drawing search.

## Infinite families

**Four subdivisions lemma.** Replace any edge $`ab`$ by $`a,u,v,w,x,b`$, using four new internal vertices. Condition (1) holds after replacement if and only if it held before. Indeed the block $`D`$ on the four new vertices is the path matrix with
```math
D^{-1}=\begin{pmatrix}
0&1&0&-1\\1&0&0&0\\0&0&0&1\\-1&0&1&0
\end{pmatrix}.
```
Write the upper right block as $`U=[e_a,0,0,e_b]`$. Subtracting $`UD^{-1}U^T`$ from the old-vertex block exactly restores $`A`$. Thus nonsingularity is equivalent, and the upper left inverse block is $`A^{-1}`$. The bottom right inverse block is
```math
D^{-1}+D^{-1}U^T A^{-1} U D^{-1}.
```
Every column of $`UD^{-1}`$ is a signed unit vector, giving the required zero diagonal. The determinant is unchanged since $`\det D=1`$. This argument is for four new vertices. The two-vertex rule in the 2016 Transformation 4 has special hypotheses.

Subdivision preserves subcubicity, simplicity, connectedness and planarity. In a 2-connected graph it preserves 2-connectivity, since deleting an old vertex leaves the remaining graph connected with at most pendant path remnants, and deleting a new one leaves the old endpoints connected by an alternative route. It cannot decrease girth, since each cycle using a replacement traverses the entire path.

Consequently there are **2-connected** chemical ipso omni-insulators of every odd order
* from **49** on, using 49 and 51,
* from **59** on with girth at least seven, using 59 and the girth-61 seed,
* from **61** on in the plane, using the planar seeds 61 and 63,
* from **71** on in the plane without triangles, using 71 and 73.

In each pair the orders represent the two odd classes modulo four, so any required increment is a nonnegative multiple of four. Also, for any prescribed girth bound $`g`$, take an integer $`t\ge0`$ with $`4(4t+1)\ge g`$. Apply the lemma $`t`$ times along each original edge of the last pair. Every cycle length multiplies by $`4t+1`$. The orders become $`71+356t`$ and $`73+364t`$, still in opposite odd residue classes. Thus every odd order at least $`73+364t`$ works for planar 2-connected examples of girth at least $`g`$.

## A sharp divisibility constraint

For **any** odd-order integral symmetric matrix with zero diagonal satisfying (1), $`32\mid\det A`$. Indeed reduction modulo two is alternating, of even rank, hence has positive odd nullity $`r`$. Write $`e`$ for the largest exponent of 2 in the Smith invariant factors. Over the rationals with odd denominator the matrix $`2^e A^{-1}`$ is integral at 2, and its rank modulo two is precisely the number $`s`$ of factors attaining $`e`$, by inverting the Smith decomposition. Its diagonal is zero and it is symmetric, so $`s`$ is positive even. Therefore $`r\ge3`$ and $`e\ge2`$, since otherwise $`s=r`$. Summing exponents gives at least $`r+s(e-1)\ge5`$. The 49-vertex graph attains equality, as do both basic planar seeds. This proof makes no graph degree assumption.

## Excluding small orders

We describe exactly what the exhaustive verifier must cover. The search concerns a **smallest** odd example, if one exists in the tested range. All reductions in this section are necessary conditions on such a minimum.

### Bridges and paths

Suppose a bridge joins $`x`$ of $`X`$ to $`y`$ of $`Y`$. Write $`a,b,c,d`$ for the determinants of $`X,X-x,Y,Y-y`$ respectively, with empty determinant one. Expansion over permutations gives $`ac-bd`$, since a term using the bridge must use the transposition. Deleting $`x`$ and $`y`$ separately gives $`bc=ad=0`$.

* If $`ac\ne0`$, then $`b=d=0`$. Deleting any vertex of $`X`$ shows that its card determinant times $`c`$ vanishes (the bridge term is zero). Similarly for $`Y`$. Both halves are NSSD.
* Otherwise $`bd\ne0`$, so $`a=c=0`$. Deleting any vertex of $`X-x`$ now shows that its card determinant times $`d`$ vanishes. Similarly for $`Y-y`$. The two root-deleted halves are nonsingular with singular cards.

In either case the combined remaining order is odd. A component of odd order exists and is NSSD, by factorization of determinants across components. It is a smaller connected subcubic example. Thus the minimum has no bridge, in particular no leaf. (Fowler et al. (2014), p. 054115-9, already state that a smallest odd example has no pendant edge.) Order one is singular. An odd cycle is impossible because deleting a vertex gives an even path with determinant $`\pm1`$, by expanding at successive leaves.

Now every degree is two or three and the number $`k`$ of threes is positive even. Suppress maximal chains of degree-two vertices, keeping parallel edges. The result is a connected bridgeless cubic multigraph. A loop would consume two of the three incidences and make the remaining edge a bridge. Conversely we need only consider subdivisions of such loopless kernels. Sort the counts of new vertices within each parallel class. At most one count in each class may be zero. A count of five or more can be reduced by four, leaving a simple graph satisfying (1) by the lemma. A count of four can likewise be reduced unless another path in the class is a direct edge. Thus the first count is at most three and later counts are at most four. These bounds are deliberately inclusive.

### Certifying all kernels without trusting the generator

Each kernel line encodes a sequence of pairs of letters A, B, … for vertices 0, 1, … in increasing order *within* each pair. The generator starts at three parallel edges and extends by inserting two vertices on a pair of edges (possibly the same edge) and joining the new vertices. **No generation theorem is needed.** The separate verifier checks membership, excludes duplicates, then compares the exact total number of labelled configurations represented against a counting identity.

In **cover.cpp** the format and degrees imply cubicity. Deleting any vertex is checked to leave a connected graph. In a connected loopless cubic graph a cut vertex forces a bridge, since at least one component gets just one incident edge. Conversely a bridge in a loopless cubic graph gives a cut vertex. Connectivity itself follows from the deletion tests for $`k>2`$, and is automatic at two. For isomorphism testing the checker starts with distance and edge multiplicity invariants at each root and refines by symmetric neighbour sums using unsigned arithmetic. This gives the same colours under every isomorphism, regardless of collisions. Only graphs with equal sums of colours need comparison. The backtracking routine tries every unused target of the same colour consistent with adjacency multiplicities to already mapped vertices in both directions. Ordering by the number of already mapped neighbours and testing one required adjacency first changes no answers. Thus equal hash values never suffice to discard a graph. Comparing each graph with itself counts its vertex automorphisms.

Let $`B_k`$ count pairings of three distinguishable stubs at each of $`k`$ labelled vertices giving a connected bridgeless cubic graph. An isomorphism class $`K`$ contributes
```math
\frac{k!\,6^k}{|\mathrm{Aut}_V(K)|\prod_{i<j} m_{ij}!},
```
by assigning labels and then assigning the three stubs at each vertex to its incidences, allowing for simultaneous permutations of copies of parallel edges. Here $`m_{ij}`$ is the multiplicity. Loops are impossible as above. Even the product in the denominator fits a signed 32-bit integer for the orders checked. It counts incidence automorphisms, bounded by $`6k2^{k-1}`$ by mapping a root and its stubs and propagating over a spanning tree, with at most two choices at each new vertex. The class counts and histogram sizes are also below that integer limit. Configuration totals use arbitrary precision.

Here is an independent derivation of $`B_k`$, implemented over exact fractions in **mass.py**. All series are exponential in the labelled vertices, with ordinary coefficient notation. Allow loops in unrestricted configurations. Set
```math
F=\sum_{n\text{ even}}(3n-1)!!\,x^n/n!,\qquad C=\log F,\qquad
R=\frac{\sum_{n\text{ odd}}(3n)!!\,x^n/n!}{F}.
```
Here $`(-1)!!=1`$. The first series counts all pairings, hence $`C`$ counts connected ones by component decomposition. The numerator for $`R`$ chooses one free stub and pairs all the others. Extracting the component containing the free stub gives the division by $`F`$. In particular $`R`$ counts connected structures with one free stub. The program computes $`C`$ by $`C'F=F'`$.

Mark an undirected nonbridge edge in a connected configuration. The series is $`3xC'/2-R^2/2`$, since a marked bridge cuts into an unordered pair of connected free-stub structures. Equivalently remove all bridges and take the component containing the marked edge. Each edge retained lies on a cycle, so the component has degrees two and three. Every degree-two vertex in it has one hanging bridge with an arbitrary free-stub structure beyond it. Distinct hanging parts cannot meet because the bridges would lie on a cycle. Along an oriented traversal such a vertex has six assignments of its incoming, outgoing and bridge stubs. Put $`T=6xR`$ and $`H=(1-T)^{-1}`$.

If this component is a cycle, the marked edge and a direction give a nonempty sequence of these vertices. Forgetting direction divides by two even for a loop or a double-edge cycle, as stubs are distinguished. The term is $`(H-1)/2`$. Otherwise suppress its degree-two vertices. The resulting kernel has $`m=3k/2`$ edges with distinguished stub ends, so each can be oriented by a deterministic convention on its ends and expanded by a sequence. A marked segment on an expanded edge splits that sequence into two, giving $`H^2`$ in place of $`H`$. This decomposition is reversible, proving
```math
\frac{3xC'-R^2}{2}=\frac{H-1}{2}+
\sum_{k\ge2\text{ even}}\frac{B_k}{k!}x^k m H^{m+1},\qquad m=3k/2.
```
Since $`H(0)=1`$, successive even coefficients determine the totals uniquely. Equality with the represented mass proves coverage since all contributions are positive and distinct. The verified numbers of classes are

|k|2|4|6|8|10|12|14|16|18|20|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|Classes|1|2|5|16|66|365|2602|23811|264993|3449683|

### Subdivision verifier

**exclude.cpp** reads the same kernels. It sorts the pairs, then recursively assigns all subdivision counts within the stated bounds and the total order limit. It builds each path by extending a prefix one edge at a time on fresh labels. Toggling the last edge to the endpoint closes it for the recursive call and undoes that step afterwards. At the end the prefix is undone. Sorted counts lose no case because parallel copies can be permuted. No isomorphism filter is used here. Only odd totals are tested.

A high binary rank discards a graph. Indeed an odd alternating matrix has even rank, and at rank $`n-1`$ the adjugate would be nonzero symmetric of rank one, hence have some nonzero diagonal entry, contrary to the card condition. Row elimination stops this filter after two dependencies. Next, finding any of three tested cards invertible modulo three suffices to reject. Ternary rows are encoded by two disjoint bit masks for +1 and −1. Pivots are normalized to +1 by swapping masks as needed. For addition the positive cases are (+,0), (0,+), (−,−), and similarly with signs reversed for negative. Thus the low-bit elimination is ordinary field elimination.

The remaining test uses exact determinants. It first tries one further card and tests the whole graph, then checks cards until it finds a nonsingular one. A zero row certifies singularity. Stripping a leaf together with its neighbour preserves nonsingularity by determinant expansion, and the empty matrix is nonsingular. For the remaining matrix use fraction-free Gaussian elimination with row pivoting. If the current pivot is $`p`$ and the preceding one $`q`$ (initially one), an active entry $`a_{uv}`$ beyond pivot index $`i`$ becomes
```math
(p a_{uv}-a_{ui}a_{iv})/q.
```
These entries are bordered minors in the current row order. Indeed after fixing a nonsingular leading block of determinant $`q`$, each one-row border is $`q`$ times the corresponding Schur complement entry. A two-row border is $`q`$ times the corresponding two-by-two Schur determinant, giving the displayed recurrence. Thus division is exact, and failure to find a pivot is exactly singularity. Hadamard bounds every minor by $`3^{21/2}`$, so even the numerator is bounded by $`2\cdot3^{21}`$, safely within signed 64 bits. All masks fit 32 bits.

The successful terminal condition is that **every** candidate is discarded. A survivor raises an error and prints its adjacency masks. The transcript counts assignments, including possible repeats under automorphisms, then assignments reaching the ternary filter and those reaching exact elimination. These are not counts of all subcubic graphs. The resulting exclusion concerns all odd orders through the verified limit, by taking a smallest exception and applying the reductions above.

## A second lower bound independent of order

Every odd chemical example has **at least 14 vertices of degree three**. In particular even replacing edges by arbitrarily long paths cannot give an example with fewer. This claim uses a second, smaller exhaustive computation. Suppose there were an example with at most twelve threes and choose one of least order subject to that constraint. The bridge reduction still works, since taking subgraphs cannot increase the number of threes. The cycle case is already excluded.

Fix its cubic kernel of order $`k\le12`$. Eliminate pairs of consecutive internal degree-two vertices along each path by Schur complements. The pivot is a signed edge with zero diagonal and off-diagonal entries $`\pm1`$, its own inverse. This transfers an edge with sign equal to minus the product of the three successive signs, without touching the diagonal. If edges coincide, their weights add. Nonsingularity and zero inverse diagonal on the remaining vertices follow from the upper left block of the inverse. A path with an odd internal count leaves one middle vertex, otherwise it leaves an edge. Write $`r`$ for the number of paths retaining a middle vertex, necessarily odd. We allow all signs, a relaxation.

The reduced matrix has the form
```math
L=\begin{pmatrix}F&D\\D^T&0\end{pmatrix},
```
where $`F`$ sums the direct signed edges and each column of $`D`$ has two entries equal to $`\pm1`$ on the endpoints of a marked kernel edge. Its columns must be independent. On the graph of marked edges each component is therefore a tree (including isolated vertices) or unicyclic, since edges cannot outnumber vertices in any component. Switching signs simultaneously on rows and corresponding columns preserves (1). Along each spanning tree switch old and middle vertices so each column has signs $`(1,-1)`$, possible by propagation from a root. On an extra edge the two signs must now be equal, since a difference column is already in the tree span. Switch its middle vertex to make both positive.

The kernel of $`D^T`$ consists of vectors constant on each tree and zero on unicyclic components. Let $`P`$ have as columns the indicator vectors of the tree components. Their number is $`d=k-r`$, positive odd. Set $`C=P^TFP`$. If $`Cz=0`$, then $`FPz`$ lies in the image of $`D`$, so $`Pz`$ extends to a vector in the kernel of $`L`$. Thus $`C`$ is nonsingular. Solving $`L(x,y)^T=(b,0)^T`$ gives $`x=PC^{-1}P^Tb`$, by multiplying the top equation by $`P^T`$. In particular $`C^{-1}`$ has zero diagonal, excluding $`d=1`$. Although $`C`$ may have nonzero diagonal, its diagonal is even, so it is alternating modulo two. The binary rank filter applies as before.

The verifier **degree.cpp** iterates every subset of marked edges with $`r`$ odd and $`d\ge3`$. A first union operation identifies spanning trees and extra edges. The remaining freedom to switch a whole marked component (including all its middle vertices) lets us set the signs of a spanning tree connecting the components to positive. A second union operation picks those direct edges. All other direct signs are enumerated in reflected binary Gray order, starting positive and toggling the bit of the least significant one in each successive positive counter. The formula follows from consecutive values of $`u\mathbin{\mathrm{xor}}\lfloor u/2\rfloor`$, a bijection on fixed-length bit strings by recovery from the high bit. Each toggle updates the corresponding two entries of $`C`$, twice on the diagonal for an internal direct edge. Modulo two this matrix is unchanged by sign flips.

After the rank filter we test nonsingularity and every diagonal cofactor of $`C`$ exactly. For each survivor we build $`L`$ and require at least one nonsingular middle-vertex card, or else fail the exclusion. The total absolute entry sum of either matrix is at most $`2(3k/2+r)\le54`$ by counting signed edges before cancellation. Every minor of order $`t>0`$ has absolute value at most $`(54/t)^t\le e^{54/e}<5\cdot10^8`$ by Hadamard and arithmetic-geometric means. This keeps the fraction-free updates safe in signed 64 bits.

The following counts give marked subsets before the component tests, sign assignments reaching exact tests on $`C`$, and survivors tested on $`L`$. No assignment passed the last test.

|k|Subsets|Exact tests|Survivors for middle tests|
|---:|---:|---:|---:|
|2|0|0|0|
|4|12|0|0|
|6|465|496|0|
|8|16384|32872|0|
|10|653928|3199208|0|
|12|32793790|369692656|20056|

Together with the 24 degree-three vertices of the 49-vertex seed, this places the minimum number of threes in $`[14,24]`$, independently of the order bound.

## Computational conclusion

The order run has 55 rows, one for every even $`2\le k\le20`$ and odd $`k<n\le21`$. Summed over the rows, the three counters are **1,882,391,298**, **385,428,968** and **185,190,227**. Every row completed without a survivor. Consequently the minimum odd order is at least **23** and at most **49**. There is no exclusion assertion here for any of the intervening odd orders. The degree bound is independent of this census.

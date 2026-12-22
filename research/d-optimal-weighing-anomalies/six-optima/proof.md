# Proof: six eventual maximum determinants for one-pan weighing

> **Checking status:** AI-generated, read by two AI referees, no human review. The proof depends on published design theorems, on an exhaustive computer count and on paper arguments. Lean checks only the parts listed in [lean/faithfulness.md](lean/faithfulness.md).

## Statement

Write $`G(m,n)=\max_X\det(X^{\mathsf T}X)`$, over all binary matrices of size $`m\times n`$. For $`n=4p-1`$ and $`0\le r<n`$, let $`P(n,r,t)`$ be the polynomial agreeing with $`G(nt+r,n)`$ for every sufficiently large integer $`t`$.

Ábrego, Fernández-Merchant, Neubauer and Watkins, [§5.3, manuscript p. 32](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=32), exclude “$`r = n − 10, n − 11, n − 14, n − 15`$” and say “We have not analyzed these cases.” The question answered here takes six instances of the first two exceptions. The choice of the six is ours. No assertion about an onset is needed.

**Theorem.** Put $`d=p-3,\ x=pt+d,\ u=x^2,\ L=pt+2d`$. Then
```math
\begin{aligned}
P(4p-1,4p-11,t)&=4p^2(t+1)L^2 Q_{2p}(u)^2
 && (p=17,18,19,20),\\
P(4p-1,4p-12,t)&=4pL Q_{4p}(u)
 && (p=9,10).
\end{aligned}
```
Here the four polynomials are
```math
\begin{aligned}
Q_{34}(u)&=u(u-4)^2(u^2-5u+1)^2(u^3-8u^2+16u-1)^2(u^3-8u^2+16u-4),\\
Q_{36}(u)&=u^2(u-1)(u-4)^2(u^6-18u^5+123u^4-388u^3+531u^2-207u+9)^2,\\
Q_{38}(u)&=u^2(u-2)(u-3)(u-5)^4(u^2-4u+1)^2(u^2-5u+2)^3,\\
Q_{40}(u)&=(u-1)(u-5)^2(u^4-10u^3+28u^2-15u+1)^2(u^4-10u^3+30u^2-25u+5)^2 .
\end{aligned}
```

## Reduction to four sparse graph problems

All graphs are finite, simple and undirected. Compare regular graphs of fixed order $`v`$ and degree by the lexicographic order of the traces of powers $`3,\ldots,v`$ of the adjacency matrix. The first two traces are fixed. Newton's identities imply that ties have the same characteristic polynomial. A bipartite minimum restricts the competitors to bipartite graphs.

We invoke [Theorems 1.1, 1.2 and 1.5, pp. 3–5](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=3), also [Theorems 5 and 8 of the earlier design paper](https://www.csun.edu/~ba70714/publications/Doptimal.pdf). With $`\chi`$ the monic adjacency characteristic polynomial, their relevant conclusions are
```math
\begin{array}{ll}
 r=4d+1:&P=4(t+1)\chi(x)^2/t^2,\quad
 \text{minimum at order }2p\text{ and degree }d,\\[2pt]
 r=4d,\ p/2<d<p:&P=4L\chi(x)/[(t-1)(p(t+1)+2d)],\quad
 \text{bipartite minimum at order }4p\text{ and degree }p+d.
\end{array}
```
These are equations (3) and (8). For $`d=p-3`$ the remainders are $`n-10`$ and $`n-11`$, respectively. The second inequality holds for every $`p\ge7`$.

**Why the unrestricted minimum is bipartite.** For $`p\ge16`$, $`5(p-3)>4p`$. There are bipartite $`(p-3)`$-regular graphs on $`2p`$ vertices, for instance by deleting three distinct cyclic perfect matchings from $`K_{p,p}`$. The third trace counts six times the number of triangles, so every minimizer is triangle-free.

We give the triangle-free case of the Andrásfai–Erdős–Sós bound directly. Suppose every vertex of a triangle-free graph on $`N`$ vertices has degree greater than $`2N/5`$. There is no closed walk of length five. Indeed, a vertex can be adjacent to at most two of the five positions of such a walk, since consecutive positions have disjoint neighborhoods, including across the wrap. Summing the degrees over the positions gives at most $`2N`$, a contradiction. Fix an edge $`ab`$ (an edgeless graph is already bipartite). The vertices sharing a neighbor with $`a`$ form an independent set, since an edge inside would make a closed walk of length five through $`a`$. Likewise for $`b`$. These two sets cover the vertices, since otherwise the neighborhoods of $`a,b`$ and an uncovered vertex are pairwise disjoint and their total size exceeds $`N`$. Two independent sets covering the graph give a bipartition. Apply this with $`N=2p`$. The positive regular degree forces equal part sizes by counting edges.

**Complementation.** In either problem let $`v=2s`$ be the order. The dense degree is $`s-3`$. Given a cubic bipartite graph with biadjacency matrix $`M`$, replace $`M`$ by $`J-M`$ where $`J`$ is all ones. This operation is involutive with the parts fixed. Every candidate of dense degree arises this way, regardless of how a bipartition was selected. On the two-dimensional span of the part indicators the eigenvalues change from $`\pm3`$ to $`\pm(s-3)`$. On the orthogonal complement the adjacency operator changes sign. This subspace has sign-symmetric spectrum since negating the coordinates on one side conjugates adjacency to its negative and preserves the subspace. Thus every even trace changes by a constant depending only on order and exponent, and odd traces vanish. In particular the entire ranking is preserved, as in [Lemma 3.1 and (9)](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=7). Writing the minimizing cubic characteristic polynomial as
```math
 (z^2-9)Q_v(z^2)
```
gives the desired dense polynomial $`(z^2-(s-3)^2)Q_v(z^2)`$. Only one copy of the distinguished eigenvalue pair was removed.

This actually reduces the two offsets for every $`p\ge16`$ and $`p\ge7`$, respectively, to the indicated cubic bipartite minimization. The explicit evaluations here concern only the four displayed orders.

## Restricting the census and comparing candidates

For a cubic graph and a starting vertex, form the tree of nonbacktracking walks starting there. Each walk is linked to the walk with its final step deleted. This is the infinite cubic tree, and projection to the final vertex gives a bijection on neighbors. Each walk therefore lifts uniquely from the root. Those returning to the root upstairs give a common lower bound for the number of closed walks downstairs. If a closed walk downstairs lifts to a different endpoint, the tree path from the root to that endpoint projects to a nonempty, closed, nonbacktracking walk of no greater length, hence contains a cycle. At girth $`g`$ the additional walks of length $`g`$ are exactly the oriented, based simple $`g`$-cycles, since any backtrack would shorten the lift distance. This proves the required initial trace comparison directly.

The certificates below exhibit bipartite graphs of girth at least eight in every order. Thus a shorter cycle loses at its length. For girth at least eight all traces through seven agree, and
```math
 {\rm tr}\,(A^8)=543v+16c_8,
```
where $`c_8`$ counts unoriented eight-cycles. For the tree baseline start with mass one at distance zero. Send the mass at zero entirely to distance one with multiplier three. At each positive distance send it once inward and twice outward. At steps $`2,4,6,8`$ the mass at zero is $`3,15,87,543`$.

Grow two depth-three binary trees from the two ends of an edge, excluding that edge in both trees. Any identification within or across the trees gives a cycle of length at most seven. Each component thus contains at least $`2(1+2+4+8)=30`$ vertices. Two components cannot fit. This handles disconnected competitors before imposing connectedness in the computer check.

The independent enumeration gives the following table. The last trace column is the runner-up **among bipartite graphs**. Each minimum occurs once up to isomorphism.

| $`v`$ | All cubic, girth $`\ge8`$ | Bipartite | Minimum $`{\rm tr}\,A^8`$ | Next | $`c_8`$ | Winner in certificate within order | Row in House of Graphs file |
|---:|---:|---:|---:|---:|---:|---:|---:|
|34|1|1|19710|—|78|1|1|
|36|3|3|20700|20764|72|2|3|
|38|13|10|21690|21722|66|12|13|
|40|155|101|22600|22616|55|140|153|

As an extra check at 40, from any vertex there are 24 nonbacktracking four-step paths ending among at most $`20-1-6=13`$ vertices in its part. The excluded vertices are itself and its six distance-two neighbors, by girth. Equal-endpoint pairs of paths correspond to eight-cycles through the starting vertex, since a shared interior vertex would give a shorter cycle. With endpoint multiplicities $`m_i`$, there are at least $`\sum_i(m_i-1)=11`$ pairs by $`\binom m2\ge m-1`$. Hence $`c_8\ge40\cdot11/8=55`$. The enumeration also decides uniqueness.

## Certificate of exhaustive coverage

The search and verification programs are separate. Only the latter are needed for the proof. Here is the counting argument implemented in [count.cpp](count.cpp) and [check.py](check.py).

Fix labels for the 30-vertex tree around an oriented edge. Its left and right leaves are $`0,\ldots,7`$ and $`8,\ldots,15`$, respectively. Vertex $`i<28`$ has parent $`16+\lfloor i/2\rfloor`$, and roots 28 and 29 are joined. The remaining $`v-30`$ vertices have distinct labels. Let $`T_{v,e}`$ count all labelled completions with $`e`$ extra edges between opposite sets of leaves. Such edges correspond exactly to eight-cycles through the oriented root edge, by following the two three-step branches of a cycle. An extra edge on the same side would close a cycle of length at most seven. Interior vertices are saturated.

### Counting without using the list of representatives

1. Encode the cross edges as an eight-row binary matrix, one byte per row. The group $`H`$ of rooted symmetries of each binary tree has $`2^7=128`$ elements from choosing whether to swap the children at each internal vertex. Independent row and column actions have group size $`16384`$. The checker generates the column permutations by successive swaps of blocks of size 1, 2 and 4 at their respective sibling positions. This gives every permutation once by the recursive decomposition into the two subtrees and a root swap.
2. Generate the rows from first to last, with at most two ones per row. For an assigned prefix, divide it left to right into complete aligned subtrees of sizes given by the descending binary expansion of the prefix length. Keep only a prefix maximal as a byte string under all column actions and independent row symmetries within those subtrees. Any improvement extends to an improvement of the full matrix since these row symmetries fix later indices. Therefore every maximal full representative survives. At length eight this compares the full orbit. Each labelled byte string has just one generation path.
3. For a fixed column permutation the greatest word of a subtree is the concatenation of its two greatest child words, larger first. Count the ways recursively by multiplying the child counts, doubling exactly when the words tie. This is the routine **maxword**. At full depth summing these multiplicities over column actions achieving the retained word gives its stabilizer size $`h`$. The number of distinct labelled matrices it represents is $`16384/h`$. Completions are equinumerous by relabelling. Multiply by this orbit size. No division by a possible exchange of the two trees occurs.
4. Reject an edge if either endpoint would exceed degree three or their current distance is at most six. This is exactly the short-cycle test for adding a single edge. At the end of the matrix, the leaves require $`32-2e`$ further incidences, all to extra vertices. Discard if $`32-2e>3(v-30)`$.
5. Now fill the remaining degrees. An open vertex is below degree three. Fresh vertices have no edges yet and are kept at the end of the label range. Choose one open nonfresh vertex $`w`$ deterministically, minimizing the number of possible neighbors minus remaining demand. Its demand is one or two. Its candidates are open vertices outside its radius-six ball, restricted to extra vertices if $`w`$ is a leaf. Negative slack anywhere precludes a solution. Enumerate all unordered subsets of the required size. Two old candidates must also have mutual distance greater than five before adding the edges, since a cycle using both edges adds two steps to a path between them. These tests cover every possible new short cycle.
6. If $`f`$ of the selected vertices are fresh among $`b`$ fresh labels, take the first $`f`$ and multiply the recursive count by $`\binom bf`$. Permuting fresh labels gives a bijection of continuations, including when both choices are fresh. Old pairs occur once by iterating the second choice only over the remaining pool. Mark $`w`$ and any other newly saturated vertices closed. Recurse and restore the edges. Every completion has exactly one neighbor subset at this node, and each step adds an edge. An empty open set counts one. If only fresh vertices are open, a second component would be necessary, which was excluded above.

Thus this recursion counts all labelled completions exactly. The checker stores sets of vertices in 64-bit words. All indices are below 40, and the eight-byte concatenations are unsigned with no shift by 64. The partial sums of completion counts have checked multiplication and addition. Orbit factors are at most 16384 and the fresh-label binomials use at most ten labels.

### Accounting for the listed graphs

Each line of [cert/graphs](cert/graphs) gives the order then unordered edges as consecutive pairs of zero-based endpoints. The verifier checks simplicity, cubic degrees, connectivity and girth by breadth-first search from every vertex. A nontree edge joining levels $`i,j`$ with $`i+j+1<8`$ is forbidden. A shortest cycle of length below eight is detected from a vertex on it, since its two arcs to opposite positions are shortest paths up to the midpoint and some cycle edge must be outside the tree.

The sorted multiset of vectors $`((A^k)_{ii})_{1\le k\le11}`$ separates all listed graphs at each order. This proves distinctness by invariance alone. For each graph $`F`$, compute $`|\mathrm{Aut}(F)|`$ by enumerating distance-preserving bijections. Each step chooses a remaining source vertex with fewest possible images and tries each image. For all other vertices intersect their possible images with the sphere of the prescribed distance from that image. Positive distances enforce injectivity. The surviving complete maps are exactly automorphisms, since distance one detects edges. The optional comparison with the four House of Graphs files uses the same test between two graphs, stopping at the first isomorphism, and requires a bijection of the two lists.

Let $`a_e(F)`$ count directed edges of $`F`$ on exactly $`e`$ eight-cycles. Count them via the opposite leaf sets, recognized by distances $`(3,4)`$ and $`(4,3)`$ to the endpoints. The contribution of $`F`$ to $`T_{v,e}`$ is
```math
 \frac{a_e(F)\,16384\,(v-30)!}{|\mathrm{Aut}(F)|}.
```
Indeed choose the directed edge, order the two children at all fourteen internal vertices, then assign the remaining labels freely. This enumerates all label assignments yielding the prescribed tree. Two assignments yield the same labelled graph precisely when related by an automorphism. The action is free. The verifier sums these exact fractions and requires equality with the independent count in **every** bin $`0\le e\le16`$. The sums over bins are

| $`v`$ | $`\sum_e T_{v,e}`$ |
|---:|---:|
|34|1,671,168|
|36|247,726,080|
|38|147,479,592,960|
|40|707,386,775,961,600|

The individual counts are recorded in [cert/mass.txt](cert/mass.txt), with the order followed by bins 0 through 16. Every omitted isomorphism class would contribute positively in at least one bin. This proves completeness independently of any published list and of the method used to find representatives.

### Numerical checks

The verifier tests bipartiteness by distance parity and forms the entire eighth-trace histogram in that class. It sums closed walks by propagating a unit vector from each vertex, using integer neighbor sums. For each winner it also checks all even traces through the graph order via $`(A^{2k})_{ii}=\|A^k e_i\|^2`$.

In [cert/results.json](cert/results.json) the field **Q** gives descending coefficients and **first** and **second** give ascending coefficients of the asserted design polynomials in their respective branches. The program that produced the file uses Newton identities on $`MM^{\mathsf T}`$. The verifier instead evaluates $`\det(zI-A)`$ by fraction-free elimination at $`v/2+1`$ distinct positive integers $`z=4,\ldots,4+v/2`$, checking both the coefficients and the factors displayed above. Bipartiteness makes this an identity between polynomials in $`z^2`$ of degree at most $`v/2`$. All pivots are positive by positive definiteness, since $`z`$ exceeds the degree. Divisions are checked for exactness.

The verifier also constructs each dense complement and checks both the displayed answer and the original design equation after clearing denominators for $`t=2,\ldots,n+4`$. These are $`n+3`$ points, more than the degree bound $`n+2`$ on both cleared sides. They test polynomial identities only. They do not test actual optimality at those budgets.

## Substitution and conclusion

For the first family $`s=p`$, so $`x^2-(s-3)^2=ptL`$. Equation (3) therefore gives $`4p^2(t+1)L^2Q_{2p}(u)^2`$. For the second $`s=2p`$, so
```math
 x^2-(s-3)^2=p(t-1)(p(t+1)+2d).
```
Equation (8) gives $`4pLQ_{4p}(u)`$. Each $`Q_v`$ is monic of degree $`v/2-1`$, so both answers have degree $`4p-1`$. Cancellation is a polynomial identity. The eventual equality to the optimum follows from the cited design theorems, with no inference at small $`t`$. This proves the theorem.

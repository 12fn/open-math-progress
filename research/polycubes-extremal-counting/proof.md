# Counting maximum-hull polycubes by a dependency order on tree edges

The question is problem 1 of [S. Kurz, *Polyominoes with maximum convex hull*, arXiv:2612.18485v1, Part II, §II.11, printed p. 123](https://arxiv.org/pdf/2612.18485v1#page=127).

> 1. A counting theorem for extremal polycubes for $d\ge 3$ and $n>d+1$ (Section II.5).

**Prior solution.** [Pragyaan Gaur, *A tree criterion and a counting formula for polycubes of maximum convex hull volume*](https://github.com/pragyaangaur/discrete-geometry/blob/0c83dae395c22f03e85eedb2fbdf314782a9fcfd/preprints/perfect-polycubes/paper.pdf) (15 December 2026, [collection](https://doi.org/10.5281/zenodo.25339314)) already gives the classification, the perfectness criterion and formula (1) below in Theorem 1 and Corollaries 6 and 8. Lemma 4 there gives the exact cycle volume, stronger than the strict loss needed here. We give a self-contained proof, then develop a formula with bounded tree size, a quasipolynomial theorem, a rotation variant and explicit coefficients for dimension three. See also [the prior-work log](PRIOR.md).

Use the convention of the small-$`n`$ proposition on p. 56 and the unparenthesized counts on p. 125. An object has the form $P=C+[0,1]^d$ with $C\subset\mathbb Z^d$ of cardinality $n$, connected by unit coordinate steps. We maximize the $d$-volume of its convex hull. Translations, coordinate permutations and independent reflections are allowed. On lower corners these act by translations and signed permutations. Write $N_d(n)$ for the number of classes of maximizers.

## 1. Counting theorem

Partition the edges of a finite tree into nonempty **colours**. A colour is a set of edges, with no order or sign specified.

* Require that all edges of each colour $i$ lie on one simple path. Denote by $P_i$ the minimal such path, from the outer end of the first to the outer end of the last edge.
* Draw $i\to j$ for distinct colours if $P_i$ contains an edge of colour $j$.
* Call the partition admissible if the path requirement holds and this directed graph is acyclic.

**Theorem.** Let $d\ge 3$ and $n-1=dq+r$ with $q\ge 1$ and $`0\le r<d`$. The extremal classes correspond bijectively to the unlabelled trees on $n$ vertices with an admissible edge partition of sizes $q$ and $q+1$, with $r$ of the latter and $d-r$ of the former. In particular, writing $\mathcal A_{q,r,d}(T)$ for those partitions and taking one tree of each isomorphism type,

```math
N_d(n)=\sum_{T}\frac1{|\operatorname{Aut} T|}
\sum_{\sigma\in\operatorname{Aut}T}
\#\{A\in\mathcal A_{q,r,d}(T):\sigma A=A\}. \tag{1}
```

Here the blocks may be permuted. Equivalently one can construct exactly the desired trees by successive vertex expansions to monochromatic paths, in all orders, reattaching each incident edge anywhere on the new path, then taking isomorphism classes. Section 5 gives a second formula on trees with at most $4d-3$ edges **independent of $`n`$**. For each $`r`$ and parity of $`q`$ the answer is a polynomial in $`q`$ of degree exactly $3d-3$, valid starting at the first positive $`q`$ of the chosen parity. Section 6 gives these polynomials for $`d=3`$ with a finite certificate. The general formulas and degree statement use no computations.

## 2. Volume and the tree model

We include the relevant geometry from Kurz, Sections II.4–5 in a form that also handles edge contractions. In $k$ dimensions let $V$ be $k!$ times the volume of the convex hull of the points in question, with $V=1$ in dimension zero. We allow an abstract tree drawn by coordinate steps of specified nonnegative lengths and specified signs, including zeros, with total length $a_i$ in direction $i$.

**Volume bound.** In dimension $k$,
```math
V\le \prod_{i=1}^k a_i. \tag{2}
```

Indeed, adding an edge of length $s$ to a point $z$ of an old convex polytope $K$ gives a volume increment in normalized units of at most $s$ times the normalized volume of its projection perpendicular to the edge. For $k=1$ use intervals. For full-dimensional $K$ in higher dimensions, let $u$ be the unit direction and $p=z+su$. The added region decomposes, up to boundaries, into pyramids from $p$ over the facets visible from $p$. This follows by following each ray from $p$ to its first intersection with $K$. A facet with outward unit normal $\nu$ and supporting equation $\nu\cdot x=b$ contributes
```math
(k-1)!\operatorname{area}(F)\,(\nu\cdot p-b)_+
\ \le\ s (k-1)!\operatorname{area}(F)\,(\nu\cdot u)_+ .
```
The right sides sum to the projection bound. Indeed the positive-facing facets project with area factors $\nu\cdot u$ and tile the projection up to null sets, by taking the top of each fibre. In particular the bound is **strict** for $s>0$ if even one positive-facing facet misses $z$. For $\dim K=k-1$ the increment is the volume of a single pyramid with the corresponding projected-base formula, and in smaller dimension it vanishes.

Delete a leaf, applying this increment estimate on adding it back. Induction on dimension and then edge count bounds the old hull by the product with $a_i$ decreased by $s$, and its projection by the product omitting $i$. The projected drawing is again a tree drawing with some zero lengths. This proves (2), starting with one point in positive dimension.

**The equality criterion.** Choose any spanning tree of the unit adjacencies of $C$, and use its edge counts for $a_i$. Write $\pi_I$ for coordinate projection onto $I\subseteq[d]$. Convexification gives $\operatorname{conv}P=\operatorname{conv}(C)+[0,1]^d$. Adding a unit segment to a compact convex set increases volume by the volume of the perpendicular projection, by integrating lengths of fibres. Applying this successively, also to the projections, gives
```math
\operatorname{vol}_d\operatorname{conv}P
=\sum_{I\subseteq[d]} \frac{V(\pi_I C)}{|I|!}
\le \sum_{I\subseteq[d]} \frac{\prod_{i\in I}a_i}{|I|!}.
```
At fixed $\sum a_i=n-1$, a transfer of one from a larger to a smaller entry when they differ by at least two strictly increases the right side. The terms involving just one of those indices combine to a constant times their sum, and the coefficient of their product is positive. Balanced entries maximize, and a star of $d$ straight coordinate arms of the prescribed lengths attains all projection bounds by the simplex volume formula. Thus extremality is equivalent to balance and equality in (2) on **every** coordinate subset.

In particular the width $w_i=\max_{x\in C}x_i-\min_{x\in C}x_i$ equals $a_i$, since $`V(\pi_{\{i\}} C)=w_i`$. As in Kurz, call a set tight when $\sum w_i=n-1$ and perfect when tight with all projected equalities. Tightness alone forces $w_i=a_i$ since every width is at most its edge count. We allow zero widths by ignoring unused axes, on which volume equalities are automatic.

In a tight drawing a path from a minimum to a maximum of coordinate $i$ must use every $i$-edge, all in the same sense. Conversely, given the path requirement, orient the $i$-edges consistently along $P_i$, assign a positive unit $i$-step in that orientation, and integrate the steps from any root. The intersection of two paths in a tree is connected when nonempty. Hence along **any** path the steps of each colour have constant sign. Tree distance equals lattice $\ell_1$ distance, giving an injection with no extra unit adjacencies. The endpoints of $P_i$ realize the entire width. Thus the adjacency graph is precisely the tree, also for any tight input. The choices of orientation differ by axis reflections and the root by translation. This proves the orbit correspondence at the level of tight sets. Projecting away colours contracts their edges, keeps all other edges and preserves the path property. The remaining minimal paths are the images of their original paths, so the dependency graph just restricts to the remaining colours.

## 3. The acyclicity criterion for perfection

The key point is to detect a failure using **some** projection, then shorten selected edges within that projection.

**A sink can be contracted.** A sink colour $i$ occupies a single uninterrupted path, possibly with branches attached. Its segment of length $a_i$ is contained in the hull. In dimension $k$ the normalized hull volume is at least $a_i$ times the normalized volume of the projection omitting $i$. To see this, let $B$ be that projected hull, and let $y_0$ be the projection of the segment. Fibres over $(1-t)y_0+tB$ have length at least $(1-t)a_i$ by convexity. Integrating the measures of these superlevel sets gives at least $`a_i\operatorname{vol}_{k-1}(B)\int_0^1 t^{k-1}\,dt`$ in ordinary volume. This works also for $k=1$. Thus if the projection attains (2), so does the full drawing. Every nonempty induced subgraph of a finite acyclic digraph has a sink. Induction applied to each coordinate subset now proves perfection.

**Equality survives shortening.** Fix one axis $i$ in a $k$-dimensional tree drawing and vary just the vector $x$ of lengths of its edges, keeping their signs. The normalized volume $V(x)$ is convex in $x$. Indeed all vertex positions perpendicular to $i$ are fixed and the heights are linear in $x$ after fixing the root. Above each projected point, the possible convex combinations of vertices projecting there have a fixed compact set of barycentric coefficients. The top height is the maximum of linear functions of $x$, the bottom the minimum. The difference is convex and integration preserves convexity. Moreover $V$ is positively homogeneous in $x$ by scaling one coordinate. Consequently, for $0\le y\le x$ componentwise,
```math
V(x)\le V(y)+V(x-y)\le
V(y)+\Big(\sum_e(x_e-y_e)\Big)\prod_{j\ne i}a_j .
```
By (2), equality in (2) at $x$ forces equality at $y$. Repeat one colour at a time. In particular we may contract arbitrary edges **while keeping the dimension fixed**. We will retain two edges per selected colour. Projection to the selected colours must come first, since contracting an entire colour in fixed dimension would give no information.

**Cycle reduction.** Suppose a directed cycle exists, and choose a shortest one with colours $1,\ldots,k$ in cyclic order, $k\ge2$. Among them the only arrows go to the immediate successor, since any other arrow shortens the cycle. Project to these $k$ colours. Choose for each $i$ an edge $e_i$ of colour $i$ in $P_{i-1}$. On $P_i$, the edge $e_{i+1}$ is internal since its colour is different. Choose an edge $f_i$ of colour $i$ beyond $e_{i+1}$ as seen from $e_i$, possible because both end edges have colour $i$. Contract all except the $2k$ chosen edges.

In the contracted tree the subpath from $e_i$ to $f_i$, inclusive, consists of
```math
e_i,\ e_{i+1},\ f_i. \tag{3}
```
Indeed only the two colours $i,i+1$ can occur there. For $k\ge3$, if $f_{i+1}$ occurred there then so would $e_{i+2}$, between $e_{i+1}$ and $f_{i+1}$, a forbidden arrow. For $k=2$, $e_i$ separates $e_{i+1}$ from $f_{i+1}$, so the latter is on the other side of $e_i$ from $e_{i+1}$ and $f_i$. Contraction retains exactly the uncontracted edges of any connecting path. This proves (3).

The consecutive $e_i$ meet pairwise in cyclic order. They all meet at one vertex. Indeed if $v_i$ is the meeting of $e_i,e_{i+1}$, we can go from $v_{i-1}$ to $v_i$ either by staying put or using $e_i$. A closed walk in a tree cannot traverse any edge just once. Thus all $v_i$ coincide. By (3), $f_i$ attaches at the other end of $e_{i+1}$. Setting the centre to zero and reflecting axes to make the inner steps positive gives the following drawing, with $u_i$ the coordinate unit vectors,
```math
0,\qquad u_i,\qquad u_{i+1}-u_i\qquad(1\le i\le k).
```

**Strict loss.** Delete the last outer point $p=u_1-u_k$, leaving a full-dimensional hull $K$ since the coordinate simplex remains. The hyperplane $\sum x_j=0$ supports a facet of $K$. It contains zero and the $k-1$ independent successive differences $u_{i+1}-u_i$ for $`1\le i<k`$ (independence follows by reading coordinates from the first). All $u_i$ have sum one. This facet faces in the direction $-u_k$ and misses the attachment point $u_1$. The strict increment estimate of §2 applies on adding $p$. The two terms bounding the old normalized volume and its perpendicular projection are each at most $2^{k-1}$ by (2). Hence the normalized volume is strictly below $2^k$. This contradicts perfection by the shortening lemma and the required equality on the cycle projection.

We have proved that a tight set is perfect exactly when its dependency graph is acyclic. This is also a purely combinatorial description without balance, as asked in §II.5.

**Another proof of strict loss, matching the Lean development.** Split the last coordinate into the sum of the contribution $h$ from its inner edge and $g$ from its outer edge. Keep the same vertex index set in both drawings and the same first $k-1$ coordinates. Write $H_h,H_g,H_{h+g}$ for the three convex hulls. Over every base point add the two vertical intervals of $H_h,H_g$ as sets of real numbers. Their union over the base, with base coordinates restored, is a convex set $J$, since two representations as fibre sums can be combined with the same convex weights. It contains $H_{h+g}$. Each interval in the sum has length equal to the sum of the two original lengths, so any measurable subset of $J$ has volume at most the sum of the two hull volumes.

In $H_g$ average the $k$ outer vertices. The base coordinates telescope to zero. The last coordinate is $-1/k$ since just the last outer edge contributes. The origin belongs to $H_h$, so $(0,-1/k)$ belongs to $J$, outside the closed hull $H_{h+g}$ by the coordinate-sum inequality. The latter hull contains the unit simplex, so $J$ has interior. A convex set with interior lies in the closure of its interior (take segments towards an interior point). Thus a nonempty open subset of $J$ misses $H_{h+g}$, proving strictness on applying the preceding bound to their disjoint union. The two separate normalized volumes are each at most $2^{k-1}$ by (2), as required.

## 4. Orbits, construction and small excess

The equality criterion, the correspondence of §2 and the cycle proof give the bijection of §1. For a fixed underlying tree, sum the stabilizer sizes over all admissible partitions of the target sizes. Each orbit contributes its size times its stabilizer size, hence the full group order. Counting the same pairs by group elements proves (1).

For a recursive implementation, contract a sink path to a vertex and forget its colour. This leaves an admissible tree. Conversely, replace any vertex of an admissible tree by a new path and distribute the incident edges arbitrarily to its vertices. Any old simple path lifts to a simple path, inserting the connecting interval when it went through the vertex, so each old colour still lies on a path. The only possible new dependencies go to the new colour, a sink. This proves the construction, starting with one vertex. Deduplication at each stage is valid because isomorphisms transport all possible expansions.

For $n=d+2$ the unique repeated size is two. Any pair of edges is allowed, since only one colour can have outgoing arrows. Send the pair to the unordered pair of outer endpoints of their minimal path. This bijects with nonadjacent vertex pairs, by taking the first and last edge on the way back, and commutes with tree isomorphisms. Thus the answer counts trees with one distinguished nonedge, the interpretation of [OEIS A304067](https://oeis.org/A304067). For $n=d+3$ take two unordered, disjoint pairs of edges. Exclude just the case where the two pairs alternate on one path, since (3) for $k=2$ gives precisely that pattern after suppressing all other edges, and an alternating pattern forces both arrows. Equivalently, apply (1) to these markings.

## 5. A finite formula in fixed dimension

Suppress every vertex of degree two with incident edges of the same colour, merging the two edges. Equivalently replace each maximal chain with homogeneous degree-two interior by one edge of the same colour bearing its positive integer length. The result without lengths is called a **scheme**. It satisfies the path requirement and has the same dependency graph. In fact a path between edges of another colour either traverses the whole merged chain or misses its edges. Subdivision reverses this compression, so the scheme and lengths up to scheme isomorphism determine the original object exactly.

Let $L,M,B$ be the numbers of leaves, degree-two vertices and branching vertices in a scheme. Each leaf is a path endpoint of its colour. At each degree-two vertex the two incident colours are distinct, and at least one of their paths ends there. Otherwise each path would use the other's incident edge, a 2-cycle. Counting endpoints gives $L+M\le 2d$. The degree sum gives $B\le L-2$. Thus the number of edges is
```math
E=L+M+B-1\le 4d-3.
```

Let $\mathcal S_d$ contain one copy of each admissible scheme with $d$ colours. It can be found by finite enumeration up to this bound. Give the colours arbitrary names $1,\ldots,d$ in each representative. In a reduced tree every suppressed chain can be independently restored with any positive integer length, since subdivision changes neither admissibility nor the reduced tree. The group $G_S$ consists of tree automorphisms preserving the partition, allowing permutation of its blocks. Write $c(e)$ for the colour of edge $e$. For an edge orbit $O$ of the cyclic group generated by $g\in G_S$ put $X_O=\prod_{e\in O}x_{c(e)}$. Then
```math
N_d(dq+r+1)=\sum_{S\in\mathcal S_d}\frac{1}{|G_S|}
\sum_{g\in G_S}
\sum_{\substack{D\subseteq [d]\\ |D|=r}}
[x^{q\mathbf 1+\mathbf 1_D}]
\prod_{O}\frac{X_O}{1-X_O}. \tag{4}
```
Indeed the choice of a common positive length on each orbit is exactly a fixed length assignment. Summing the indicated coefficients counts such assignments with the correct multiset of totals, each once. Orbit counting as in §4 proves (4).

**Polynomial form.** For a cycle $C$ of $t$ colours under $g$, an edge orbit above $C$ meets each colour of $C$ in the same number $w$, the length of an orbit under $g^t$ in one colour. Since $g^t$ preserves the minimal path of this colour setwise, it acts there by identity or reversal. Hence $w=1$ or $2$. All totals in this colour cycle must coincide, say at $a=q$ or $q+1$. For each assignment of the larger total to colour cycles of combined size $r$, multiply over cycles the factors
```math
[z^a]\,\prod_{\ell=1}^m\frac{z^{w_\ell}}{1-z^{w_\ell}},
\qquad w_\ell\in\{1,2\},
```
where $m$ is the number of edge orbits over that cycle. These products sum to the fixed count in (4).

Use denominator $(1-z^2)^m$, with each numerator factor either $z+z^2$ or $z^2$. A monomial $z^h$ in the new numerator contributes zero for parity mismatch and otherwise
```math
\binom{(a-h)/2+m-1}{m-1}.
```
This polynomial formula holds for **every** $a\ge1$ of matching parity. Indeed $h\le2m$ implies $(a-h)/2\ge 1-m$ when integral, so a negative difference gives an upper index between zero and $m-2$. Thus each cycle contributes degree at most $m-1$ on a fixed parity.

If each colour in the cycle has $s$ edges, $m\le s$. The degree contribution is at most $m-1\le t(s-1)$, so total degree is at most $E-d\le 3d-3$. To see sharpness, start with one edge, subdivide it once and replace the new vertex by a path of three edges of a second colour. Attach the two old incident edges separately to its two internal vertices. This gives five edges, four leaves and two trivalent vertices. Thereafter replace a trivalent vertex by a path of four edges of a fresh colour, attaching the three old edges at the three distinct internal vertices. The expansion argument proves admissibility (the initial subdivision preserves admissibility), no compression is needed and the size reaches $4d-3$. For the identity symmetry, a colour with $s$ edges contributes $\binom{a-1}{s-1}$ by positive compositions. This yields a positive leading coefficient in degree $3d-3$ for any $r$ and either parity. No other term can cancel it, since each fixed count is nonnegative on its entire infinite progression and so any nonzero polynomial there has positive leading coefficient. This proves the degree assertion.

**Variant for proper rotations and translations.** Orient each colour path of a scheme once. An element $g$ of $G_S$ permutes the colours and preserves or reverses each path relative to the chosen orientations. Let $\chi(g)$ be the sign of the permutation times the product of those orientation signs. This is the determinant of the resulting signed permutation, independent of orientation choices by conjugacy. In (4) multiply each $g$-summand by $1+\chi(g)$ to count up to translations and rotations only.

To justify this modification, fix a length assignment and its stabilizer $H$ in $G_S$. A symmetry of the subdivided object descends to the scheme preserving the lengths. Conversely each element of $H$ lifts uniquely by mapping each subdivided path in the specified endpoint order. Integrating the edge displacements realizes this lift by a signed permutation and translation, of determinant $\chi(g)$. All axes occur, so these determinant signs are determined by the subdivided object. The free orbit splits in two under proper motions exactly when there is no improper symmetry, by the index-two subgroup decomposition. Its contribution to the modified sum is $|H|^{-1}\sum_{g\in H}(1+\chi(g))$, which is two if all signs are positive and one otherwise, since a negative element pairs the signs. The same polynomial proof works, with the identity term doubled and no negative weights.

**Leading term and symmetry.** In fact, with $s_i$ the number of edges of colour $i$ in $S$, the coefficient of $q^{3d-3}$ in the free count on either parity is
```math
\binom{d}{r}
\sum_{\substack{S\in\mathcal S_d\\ |E(S)|=4d-3}}
\frac{1}{|G_S|}\prod_{i=1}^d\frac{1}{(s_i-1)!}.
```
The rotation-only count has twice this coefficient. To prove both statements, equality in the size bound forces $L=2d$ and $M=0$. Every colour path therefore has both endpoints at leaves. A singleton colour would give adjacent leaves, impossible in a tree with more than two vertices. Hence $s_i\ge2$ for every colour. In the degree estimate, any colour cycle of length $t>1$ now gives the strict inequality $`m-1\le s-1<t(s-1)`$. If every colour is fixed but an edge moves, some $`m<s`$, again giving strictness. Fixing every edge fixes the whole tree, since each vertex of degree at least two is determined by two incident edges, and then the leaves are fixed as well. Only the identity remains in top degree. Its positive-composition factors give the displayed coefficient. In particular the fraction of free classes admitting an improper symmetry tends to zero for fixed $d$ as $n$ grows, since their number equals twice the free count minus the rotation-only count.

## 6. Explicit answer in dimension three

Write $n=3q+r+1$, $`0\le r<3`$, $q=b+2m$ with $`b\in\{1,2\}`$ and $m\ge0$. Then
```math
N_3(n)=\sum_{j=0}^6 h_j\binom{m}{j}.
```

| $r$ | $b$ | $h_0$ | $h_1$ | $h_2$ | $h_3$ | $h_4$ | $h_5$ | $h_6$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|0|1|2|379|7182|36829|76344|69360|23040|
|0|2|48|2141|19717|68023|108240|80880|23040|
|1|1|9|2026|30550|136893|258840|219600|69120|
|1|2|260|9832|78000|243483|360096|254160|69120|
|2|1|31|3621|42797|167943|290736|231120|69120|
|2|2|532|14994|101952|288489|397560|265680|69120|

This corollary uses finite arithmetic in `certificates/d3.json`. The standalone `check_schemes.py` verifies the table at $m=0,\ldots,6$ for each row. These evaluations prove the polynomial identities by §5 and uniqueness in degree at most six. The following details justify the finite reduction and verification.

1. For $d=3$ all schemes have 3 through 9 edges. Generate uncoloured trees from a point by adding a leaf at every vertex. This covers each layer by removing any leaf for induction. A rooted tree is determined by the multiset of rooted child trees, recursively, so taking the least nested sorted tuple over all roots deduplicates precisely by isomorphism.
2. For each nonempty subset of edges lying on a simple path, intersect all simple paths containing the subset. This gives exactly its minimal path, since any such path includes both extreme edges and the unique connection, and that minimal path is itself listed. Use edge bit masks, exclude blocks that use both incident edges of a degree-two vertex, and take triples of disjoint allowed blocks covering the tree in increasing mask order. Successively remove blocks with no outgoing arrow to another remaining block. All are removed exactly in the acyclic case, since a directed cycle cannot lose its first vertex and following arrows in any finite graph with no sink finds a cycle.
3. Enumerate the automorphisms of the uncoloured tree by choosing the root image and successively mapping each new vertex to an unused neighbour of its parent's image. Equality of rooted types is a necessary filter. Every resulting bijection preserves all edges and hence is an automorphism. For each automorphism and each preserved partition take the trivariate monomial of each edge orbit. Give this list of monomials weight one divided by the uncoloured group order. This uses Burnside directly on pairs (partition, lengths), equivalent to (4). The sum of the weights counts the schemes and is 149.
4. Multiply the positive geometric series for these orbit monomials by direct integer convolution, discarding any exponent over 15. All exponents are nondecreasing and the largest needed total per colour is $2+2\cdot6+1=15$. Collect balanced totals and compare the rationally weighted sums with all 42 claimed values. No interpolation or data from the search is needed to compute these sums.

## 7. Independent geometric verification of the sample counts

The numbers in `certificates/counts.json` are evaluated by vertex expansion. The standalone `check_counts.py` instead enumerates lattice point sets by adding one point, and checks the exact geometry of §2. Here is its justification.

* Suppress axes of width zero. Use all sorted width profiles that can be obtained by reducing the target widths independently and deleting zeros. Start with a single point. From each perfect set append one point adjacent along an axis at either extreme, extending the width by one, or along a new axis (one sign suffices). The new set is connected and tight since total width increases by one. To see completeness, in a tight tree the single edge incident to a leaf crosses a level of its coordinate that no other edge crosses. Indeed each level must be crossed and widths equal edge counts. Thus the leaf is alone beyond the level and its removal reduces that width by one. The remaining tree is perfect if the original is, by the shortening lemma on every projection containing that coordinate, shrinking that leaf edge to zero. Projections omitting the coordinate are unchanged. The smaller profile is included. This proves coverage inductively.
* Regard points as rows. The multiset of sorted vectors of absolute component differences from a row to all rows is invariant under the allowed symmetries. Sort rows by this invariant, trying all ties. For each order normalize each column by subtracting its minimum, take the lesser of that column and its reversal in value about its midrange, and sort the columns. The minimum over orders is invariant and is a representative of the orbit. Hence equality of keys is equivalent to congruence.
* For every candidate check that each projection omitting one axis, with duplicate points removed, occurs in the already verified layer of that smaller profile. Projections contract precisely the omitted edges by §2, so this tests all proper projections, including tightness there. The zero-dimensional case is automatic.
* For the full test on $k$-dimensional point sets in row order, lift row $j$ by $\epsilon^j$ for sufficiently small positive $\epsilon$. An affinely independent $(k+1)$-subset gives a lower simplex exactly if every other row is above its interpolated affine height. For an ordered $(k+2)$-subset the signed minors obtained by deleting row $j$ from the matrix with rows $(1,x)$, with signs alternating in **local** order, give an affine dependence by determinant expansion. Its sum against heights has the sign of the first nonzero coefficient since the powers increase strictly. If the omitted row has nonzero coefficient, this sum equals its coefficient times its height above the interpolant. Reject the complementary basis exactly on a sign disagreement. All tests hold simultaneously for a sufficiently small $\epsilon$, as there are finitely many. The surviving bases project to a triangulation up to boundaries. Indeed the lowest point over each interior point is on the lower hull, and no full projected facet can have an extra lifted row coplanar by the same sign test. Different lower facets have disjoint projected interiors. With exactly $k+1$ independent rows use that simplex directly. Sum the absolute determinants of surviving bases for normalized volume, using integer elimination. Tight sets here span the active coordinates since their differences include every unit direction.
* Compare this integer with the product of widths. Induction now proves that the retained sets are exactly the perfect ones. On target profiles these are precisely the required maximizers. Neither the acyclicity criterion nor any compressed-tree formula is used in this check.


For the rotation-only check in dimensions three and four, the geometric checker tests permutations of the points preserving each row's multiset of squared distances to the others. Every symmetry gives such a permutation. For a proposed permutation compare the original canonical matrix with the permuted matrix after independently normalizing column signs and sorting columns (no further row reorder). Equality is precisely realizability by a signed permutation and translation. The sign of the determinant on any fixed affine basis compared with its image detects improper motions. Apply the splitting rule of §5. The generator uses a direct search through signed axis permutations instead.

# Tight fullerenes of every admissible order

Michel Deza and Mathieu Dutour, [*Zigzag Structures of Simple Two-faced Polyhedra*, arXiv:math/0212352v2, §7, p. 29](https://arxiv.org/pdf/math/0212352v2#page=29), write (math typeset here)

> It was conjectured in [DDF02] that for any even $`n\ge 20`$, $`n\ne 22`$, there exists a tight $`5_n`$.

**Theorem.** This conjecture holds. In fact the set of orders of tight fullerenes is
```math
\{20\}\ \cup\ \{2m:m\ge12,\ m\in\mathbb Z\}.
```

A fullerene $`5_n`$ is a simple convex 3-polytope with $`n`$ vertices and face sizes in $`\{5,6\}`$, or its embedded graph. Here *simple* for a 3-polytope means trivalent. The paper includes the dodecahedron. By [§3, p. 10](https://arxiv.org/pdf/math/0212352v2#page=10), a railroad is a circuit of hexagons in which each entry and exit use opposite edges. Tightness excludes even self-intersecting railroads. There is no simplicity assumption on zigzags.

We work in the dual. Every finite simplicial triangulation of the 2-sphere is the boundary complex of a convex 3-polytope by [Steinitz's theorem in dimension three](https://arxiv.org/abs/1311.0558). Taking its polar after moving the origin inside gives a simple convex 3-polytope. The triangles become its vertices and a vertex of degree $`d`$ becomes a $`d`$-gon. Its edge order is the order in the link, up to reversal. Thus we want $`n`$ triangles, degrees 5 and 6 only, and no closed walk through degree-six vertices that at every visit uses neighbors three places apart in the cyclic link.

## 1. A disc that grows by two triangles

Put $`n=2m`$, where $`m=10`$ or $`m\ge12`$, and put $`p=m+1`$. Use vertices $`0,1,\ldots,p`$. Write $`\rho(x)=p-x`$. The two poles are $`0,p`$.

Start with a fan from 0 to the pentagon $`1,2,3,4,5`$ and put an ear on edge $`1,5`$ with tip 6. More explicitly the left disc has triangles
```math
(0,j+1,j)\quad (1\le j\le4),\qquad (0,1,5),\qquad (1,6,5).
```
Its boundary is the cycle $`1,2,3,4,5,6`$.

For $`i=1,\ldots,m-6`$, in this order, add a fresh vertex $`i+6`$ and triangles
```math
(i,i+1,i+6),\qquad (i,i+6,i+5).
```
Before step $`i`$ the boundary in cyclic order is $`i,i+1,\ldots,i+5`$. The two new triangles make a disc attached along the two-edge arc $`i+5,i,i+1`$, replacing its middle vertex on the boundary by $`i+6`$. The result is a simplicial disc with boundary $`i+1,\ldots,i+6`$. All new edges touch the fresh vertex.

Finally glue in the image of the left disc under $`\rho`$. Its boundary $`m,m-1,\ldots,m-5`$ runs around precisely the final boundary in reverse. Its pole is new. Its only extra edge between boundary vertices is $`\{m,m-4\}`$. The old edges off the first pole have differences 1, 5 or 6 except for $`\{1,5\}`$. The latter differs from $`\{m-4,m\}`$ even at $`m=10`$. Thus the discs meet exactly in their common boundary as simplicial complexes. In particular no triangle can be duplicated, since each new triangle includes the new pole or the new chord. The resulting simplicial sphere has
```math
6+2(m-6)+6=2m
```
triangles.

## 2. Links and the obstruction to a railroad

Reflection of labels by $`\rho`$ interchanges the two end discs and takes the two triangles of step $`i`$ to those of step $`m-5-i`$, interchanging the types. For $`m\ge12`$ the following table and its reflection give all links. Reflection applies to every entry of a row, including its central vertex.

| Vertex | Neighbors in cyclic order |
|---|---|
| $`0`$ | $`5,4,3,2,1`$ |
| $`1`$ | $`2,7,6,5,0`$ |
| $`2\le i\le4`$ | $`i+1,i+6,i+5,i-1,0`$ |
| $`5`$ | $`6,11,10,4,0,1`$ |
| $`6`$ | $`7,12,11,5,1`$ |
| $`7\le i\le m-6`$ | $`i+1,i+6,i+5,i-1,i-6,i-5`$ |

For clarity, an incident step at vertex $`i`$ contributes the following consecutive pieces of its link, omitting step numbers outside $`1,\ldots,m-6`$.

| Step | Piece |
|---|---|
| $`i`$ | $`i+1,i+6,i+5`$ |
| $`i-5`$ | $`i-5,i+1`$ |
| $`i-6`$ | $`i-1,i-6,i-5`$ |
| $`i-1`$ | $`i+5,i-1`$ |

These are exactly the possible steps, since the offsets in step $`j`$ from $`j`$ are $`0,1,5,6`$. They give the middle link directly. At the left end the fan closes the link at 2 through 4 via 0. At 1 the ear and fan give the path $`6,5,0,2`$, at 5 they give $`4,0,1,6`$, and at 6 the ear gives $`5,1`$. This yields the displayed links, with the other end obtained by reflection. The middle range may be empty.

For $`m=10`$ use only the rows through 5 and their reflections, deleting 11 in the row for 5 before reflecting. Indeed step 5 is absent and the reflected ear gives $`5,6,10`$ as an unordered triangle. Every link now has length five, so there is no railroad.

For $`m\ge12`$, the only degree-six vertices are
```math
5,\qquad 7,8,\ldots,m-6,\qquad p-5.
```
At 5 only 10 and 11 could have degree six among its neighbors, and these are consecutive. Hence 5 cannot lie on a railroad. The reflected argument excludes $`p-5`$. At every remaining degree-six vertex $`i`$, the three opposite pairs are
```math
\{i-1,i+1\},\qquad \{i-5,i+5\},\qquad \{i-6,i+6\}.
```
Take a least label visited on a putative railroad. Its predecessor or successor has smaller label, a contradiction. This argument applies at every occurrence, irrespective of repeated vertices or crossings. Dualizing proves the conjecture.

## 3. Necessity, including the exception at 22

The order restrictions are classical: that a fullerene with $`k`$ hexagons exists for every $`k\ne1`$ is credited to B. Grünbaum and T. S. Motzkin, [*The number of hexagons and the simplicity of geodesics on certain polyhedra*, Canad. J. Math. 15 (1963), 744–751](https://doi.org/10.4153/CJM-1963-071-3) (see Buchstaber and Erokhovets, p. 908). Here is a self-contained verification of the part we need. Cubicity makes $`n`$ even. In the dual sphere, $`3n=2E`$ and Euler's formula gives $`V=n/2+2`$. Since $`\sum_v(6-\deg v)=12`$, exactly twelve vertices have degree five. This implies $`n\ge20`$.

If $`n=22`$, there are thirteen dual vertices, one of degree six and twelve of degree five. Every 3-cycle bounds a face. Otherwise its smaller side has $`1\le t\le5`$ interior vertices. The triangulated disc on this side has $`3t`$ edges besides its three boundary edges by Euler's formula. If $`e`$ edges join two interior vertices, the sum of interior degrees is $`3t+e`$, so $`e\ge2t`$. For $`t=1,2`$ this violates simplicity and for $`3\le t\le5`$ it violates the planar bound $`e\le3t-6`$.

Let $`h`$ have degree six and let $`b_0,\ldots,b_5`$ be its cyclic link (indices modulo 6). The link has no chord since such a chord with $`h`$ gives a nonfacial 3-cycle. On the side opposite $`h`$, the triangle on $`b_i b_{i+1}`$ has third vertex $`x_i`$ off the link. At $`b_i`$, the neighbors $`h,b_{i-1},b_{i+1}`$ leave exactly two slots. They are filled by the distinct consecutive neighbors $`x_{i-1},x_i`$, which therefore share an edge.

Also $`x_{i-1}\ne x_{i+1}`$, since equality would give a third common neighbor besides $`h,x_i`$ for $`b_i,b_{i+1}`$, contrary to faciality of all 3-cycles. If $`x_i=x_j`$ for different indices, the two corresponding link edges must be disjoint. Their four endpoints together with $`x_{i-1},x_{i+1}`$ give six neighbors of $`x_i`$, impossible. Thus $`x_0,\ldots,x_5`$ are a cycle using all six remaining vertices. The triangles just described fill the annulus between the $`b`$- and $`x`$-cycles. The disc beyond the $`x`$-cycle must triangulate a hexagon with no interior vertices. Every $`x_i`$ already has exactly four neighbors in the annulus, so it needs one diagonal. This is impossible since a polygon triangulation has an ear. Indeed its triangle adjacency graph across diagonals is connected and here has four vertices and three edges, so a leaf triangle has an ear tip with no diagonal. This excludes 22 and proves the spectrum. $`\square`$

## 4. Relation to the literature

The one-hexagon growth pattern already appears in Buchstaber and Erokhovets, [*Constructions of families of three-dimensional polytopes, characteristic patches of fullerenes, and Pogorelov polytopes*, Construction 2.12.3, p. 936](https://doi.org/10.1070/IM8665). Compare their family $`\mathfrak F_3`$, with $`r=m-12`$ added hexagons for $`m\ge12`$. In our primal graph the faces labeled 0 through 6 form a pentagon with its five neighbors plus a pentagon across the adjacent pair 1 and 5. Their boundary faces in order $`1,6,5,4,3,2`$ expose $`1,3,2,2,2,2`$ edges respectively. Each next face $`i+6`$ in the middle attaches to $`i,i+1,i+5`$ along the three-edge arc centered on the single exposed edge of face $`i`$. The other end is a second copy of the same patch, placed by $`\rho`$. The cited construction already notes the opposite edges along the sequence of added hexagons. The proof here uses **all three** opposite pairs and treats the end faces. We make no claim of novelty for the underlying fullerene family.

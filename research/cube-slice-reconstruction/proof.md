# Two four-dimensional sections with the same graph

## Statement and conventions

Brandenburg, Curtis, Giardino, Meroni and Padrol, [*Reconstruction of slices of cubes*, arXiv:2610.09939v1, Question 7.3, p. 27](https://arxiv.org/pdf/2610.09939v1#page=27), ask

> Can slices of the cube of codimension two and three be recovered from their graphs?

**Theorem.** The answer is **no for each codimension**. For each $c\in\{2,3\}$ there are two four-dimensional sections of $[0,1]^{4+c}$ by affine four-flats having isomorphic vertex-edge graphs and different numbers of facets. In particular, even supplying both dimensions does not suffice.

We use the paper's class reconstruction convention (§1). Graph isomorphism must imply isomorphism of face lattices ordered by inclusion. Dimension is normally unknown. Labeled reconstruction would require *every* graph isomorphism to extend. Theorem 1.1 proves class reconstruction for the hyperplane slices of §2.3, and Example 6.9 explains the labeling distinction. We use the standard cube of §3 and the extension in §7.1 to affine subspaces of the stated codimension, with the section of the expected dimension. No centrality condition is imposed.

## The affine flats

Write $p=(x,y,z,w)$. Define maps on **all** of $\mathbb R^4$ by
$$
 A(p)=\left(p,\ y-z+w,\ \frac{1+x+z-w}{2}\right),
 \qquad
 B(p)=\left(p,\ \frac{x+2y+z}{2},\ x+z+w-1\right).
$$
Their images are affine four-flats since projection to the first four coordinates is a left inverse. Intersect the images with the unit six-cube. In the first four coordinates the resulting polytopes are
$$
\begin{aligned}
P &= \{p\in[0,1]^4 : 0\le y-z+w\le1,\quad -1\le x+z-w\le1\},\\
Q &= \{p\in[0,1]^4 : 0\le x+2y+z\le2,\quad 1\le x+z+w\le2\}.
\end{aligned}
$$
Both contain $(1/4,1/4,1/2,1/2)$ with all inequalities strict, so each has dimension four. For codimension three append the coordinate $1/2$ to both maps. This gives four-flats in $\mathbb R^7$ meeting the open cube, exactly as allowed by fixed-coordinate stabilization in §7.1. Each projected description stays the same. The affine bijections and their inverses preserve faces, since supporting affine functions pull back, and functions of the first four coordinates extend by ignoring the others.

## Vertices and bijection

Here $h=1/2$. Each four-character string gives the four coordinates in order. Match entries in the same row, then apply the indicated affine maps. The last column lists the common neighbors with strictly larger labels.

```text
 i   P      Q      larger neighbors
 0   0000   0010   1 2 3 4 6
 1   0001   0001   2 3 5 7
 2   0011   0011   4 5 8
 3   0100   1000   4 5 9
 4   0110   1010   5 6 8 9 10
 5   0111   1001   10
 6   1000   0h10   7 8 9
 7   1001   0101   8 9 10
 8   1011   0h11   10
 9   1100   1h00   10
10   1111   1h01   -
```

To prove completeness, use a simple observation. Suppose that in affine coordinates one parameter ranges over a closed interval and the remaining variables independently range over intervals with endpoints affine in the parameter. Then this region is the convex hull of the box corners at the two parameter endpoints. In fact, at any fixed parameter the box is the convex hull of its corners by successive interpolation in each variable. Each corner, with lower or upper endpoint choices fixed, interpolates linearly between the corresponding endpoint corners. This also works for collapsed intervals. The reverse containment follows from the linear inequalities.

For $P$ split at $w=z$.

* If $t=w-z\ge0$, then $0\le t\le1$, $0\le x\le1$, $0\le y,z\le1-t$ and $w=z+t$. The bound on $x-t$ is automatic.
* If $t=z-w\ge0$, then $0\le t\le1$, $0\le x,w\le1-t$, $t\le y\le1$ and $z=w+t$.

At $t=0$ the corners have $x,y,z$ binary and $w=z$. At $t=1$ the first case contributes labels 1 and 7, the second contributes 4. This gives the entire $P$ column. All are vertices since each is fixed by four tight box bounds.

For $Q$ put $s=x+z$, so $z=s-x$. Always $0\le y\le1-s/2$. The other independent bounds are
$$
\begin{array}{c|cc}
 & x & w\\ \hline
0\le s\le1 &[0,s]&[1-s,1]\\
1\le s\le2 &[s-1,1]&[0,2-s].
\end{array}
$$
The corners at $s=0$ have labels 1 and 7, those at $s=1$ have $x,w$ binary, $z=1-x$ and $y\in\{0,h\}$, and $s=2$ gives label 4. This gives the entire $Q$ column. Each point has $x,z,w$ fixed by tight box bounds and $y$ fixed by either $y=0$ or $x+2y+z=2$. Thus each is the unique feasible point satisfying its tight equalities and is a vertex. Indeed both endpoints of a segment containing it in its relative interior would have to satisfy the same equalities. Convexity of $P,Q$ and the box observation prove that no vertices have been missed.

## Faces and graph

For clarity, we give the face rule being used. Let a polytope be the convex hull of its listed vertices and also be given by affine inequalities $L_r\ge0$ in its affine hull. A row trace is the set of labels on which $L_r=0$. Intersections of row traces are face vertex sets, by taking the zero set of the sum of the corresponding slacks. Include the whole polytope for an empty intersection of rows.

Conversely, let $F$ be a nonempty face exposed by $f\ge0$ at zero, allowing $f=0$ for the whole polytope. It is the convex hull of its vertices since only zero-valued vertices can occur with positive weight in a convex representation of a point of $F$. At their average $m$ the tight rows are precisely those tight throughout $F$. If a feasible point $b$ satisfies them, then $m+\epsilon(m-b)$ is feasible for sufficiently small $\epsilon>0$. The tight rows stay zero and all other slacks are strictly positive at $m$. Nonnegativity of $f$ gives $-\epsilon f(b)\ge0$, hence $b\in F$. This proves the converse.

It follows that maximal proper faces are exactly the inclusion-maximal proper row traces. Also, two distinct vertices form an edge if and only if the intersection of the rows containing both consists of just that pair. Indeed this is the vertex set of the smallest face containing them. A face with exactly two vertices is their segment, and a one-dimensional polytope has just its two endpoints as vertices.

Number the six coordinates of $A$ or $B$ from 0 to 5. Rows $2j$ and $2j+1$ mean that coordinate $j$ equals 0 and 1 respectively. Direct substitution gives the following traces. A dash means there is no corresponding row on that side.

```text
P row   Q row   labels
    0       2   0 1 2 3 4 5
    2       0   0 1 2 6 7 8
    3       1   3 4 5 9 10
    4      10   0 1 3 6 7 9
    5      11   2 4 5 8 10
    6       6   0 3 4 6 9
    7       7   1 2 5 7 8 10
    8       5   0 2 4 6 8
    9       4   1 3 5 7 9 10
    1       -   6 7 8 9 10
   11       -   4 6 8 9 10
    -       9   4 6 7 8 9 10
   10       8   1
    -       3   7
```

On each side the nonsingleton sets are distinct and incomparable. To check inclusion it suffices to compare each five-element set with the six-element sets on its own side. Each singleton is contained in a larger set. Thus $P$ has **11** maximal proper faces and $Q$ has **10**. This already precludes any order isomorphism.

Here is why the change leaves the graph intact. Put
$$
 C=\{6,8,9,10\},\qquad D=C\cup\{4,7\}.
$$
Ignore the singleton rows, which never contain a pair. The first nine traces are common. The two further traces $C\cup\{7\}$ and $C\cup\{4\}$ on the left are replaced by $D$ on the right. Pairs with a label outside $D$ therefore have the same smallest face vertex set. Within $D$ consider the three pairs
$$
 \{4,7\},\quad\{6,10\},\quad\{8,9\}.
$$
The first common trace meets $D$ in $\{4\}$. The next eight meet it in exactly the eight ways to choose one label from each pair.

* For labels from two different pairs, the two common triples containing them intersect within $D$ in precisely those labels. On either side there is at least one additional trace contained in $D$ containing both. Thus they are adjacent on both sides.
* For either of the pairs within $C$, no common trace contains both. The intersection of all containing traces is $C$ on the left and $D$ on the right. For $\{4,7\}$ it is the full vertex set on the left and $D$ on the right. None of these pairs are edges.

This proves the graph isomorphism without requiring a search for one. For reproducibility the neighbor column above is obtained by starting each pair with all labels and intersecting with every trace containing the pair, retaining it exactly when two labels survive. There are 29 edges. The unequal facet counts finish the proof in both codimensions. $\square$

## Independent arithmetic verification

The file [check.py](check.py) uses a different vertex calculation. For each codimension $c$ it works in $n=4+c$ ambient coordinates $u$ with the equations $Mu=b$ read off from the displayed maps. The last $c$ columns form an invertible matrix. At a feasible $u$, let $J$ be the coordinates strictly between their bounds. A nonzero kernel vector of $M_J$ gives small feasible motions in both signs, ruling out a vertex. Conversely, when the columns indexed by $J$ are independent, fixing all bound coordinates leaves a unique solution, hence a vertex. Extend the independent columns to a basis of $c$ columns of $M$. It therefore suffices to loop over all such bases, fix the complementary four coordinates at every binary assignment, solve by Cramer's rule, filter and deduplicate. Every retained solution is a vertex by the same uniqueness argument.

For any nonempty list of feasible points, take their average. Its free coordinates $J$ are precisely the coordinates without a common bound. The smallest face containing the list has dimension $|J|-\operatorname{rank}M_J$. Indeed its common-bound equations leave this many degrees of freedom, and the average has a relative neighborhood in that affine space satisfying all remaining bounds. The checker uses this dimension on each pair and each coordinate face, additionally checking the maximal-trace criterion. All arithmetic uses integer minors and exact rational numbers.

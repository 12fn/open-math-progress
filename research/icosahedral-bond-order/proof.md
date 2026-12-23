# Proofs

This page proves the statements of the [README](README.md). Theorems 1 and 3 are proved by hand. Theorem 2 also uses a finite classification, which is a known result that two programs here check again. Theorem 4 is a short corollary of published theorems. Theorem 5 relies on a theorem of Shinohara (from a PhD thesis and an arXiv preprint). Theorem 1, with its uniqueness statement, is also proved in Lean 4 (see [lean/faithfulness.md](lean/faithfulness.md)). Theorems 2 to 5 are not.

## 0. Setting and statements

A *spherical bond set* is a set $`X`$ of $`k>2`$ vectors of equal length in $`\mathbb R^3`$ (Çamkıran, Parsch and Hibbard, [arXiv:2602.10779](https://arxiv.org/abs/2602.10779), Definition 9). Scale the length to 1, so that $`X`$ is a set of $`k`$ distinct points of the unit sphere. No lower bound on the angles is assumed. Let $`\nu=k(k-1)/2`$. Let $`n_1\ge n_2\ge\dots\ge n_m`$ be the numbers of pairs that make each occurring angle, so $`\sum n_i=\nu`$. The parameter is (equation (15) of the paper)

```math
E(X)=\frac1\nu\sum_i n_i\log_2 n_i .
```

Write $`f(n)=n\log_2 n`$, $`f(0)=0`$ and $`S(X)=\sum f(n_i)=\nu E(X)`$. For the icosahedron the multiplicities are $`(30,30,6)`$, and

```math
E_{\rm ico}=\frac{2f(30)+f(6)}{66}=\log_2 6+\tfrac{10}{11}\log_2 5=4.69580\ldots
```

**Theorem 1.** If $`2<k\le12`$, then $`E(X)\le E_{\rm ico}`$. Equality holds only if $`X`$ is the vertex set of a regular icosahedron.

**Theorem 2.** For $`4\le k\le12`$ the maximum of $`E`$ over all $`k`$-point sets is given by this table.

| $`k`$ | multiplicities at the maximum | max $`E`$ | all maximisers, up to rotation and reflection |
|---|---|---|---|
| 4 | 6 | 2.5850 | regular tetrahedron |
| 5 | 8, 2 | 2.6000 | octahedron minus a vertex |
| 6 | 12, 3 | 3.1850 | octahedron |
| 7 | 12, 8, 1 | 3.1914 | two 7-point subsets of the icosahedron |
| 8 | 15, 11, 2 | 3.5235 | two 8-point subsets |
| 9 | 18, 15, 3 | 3.8449 | two 9-point subsets |
| 10 | 21, 20, 4 | 4.1484 | two 10-point subsets (remove two vertices that are not opposite) |
| 11 | 25, 25, 5 | 4.4328 | icosahedron minus a vertex |
| 12 | 30, 30, 6 | 4.6958 | icosahedron |

A 12-point set that is not a regular icosahedron has $`E\le(f(30)+f(29)+f(7))/66<4.6628`$.

**Theorem 3 (points on one circle).** Among $`k\ge3`$ points on a circle, $`E`$ is maximised exactly by the regular $`k`$-gon.

**Theorem 4 (many points).** In space, the maximum of $`E`$ over $`k`$ points is $`\log_2 k+O(\log\log k)`$. For every $`k`$ it is at most $`\log_2\bigl[k(1+\sqrt{2k-1})/2\bigr]`$.

**Theorem 5.** Theorem 1 remains true for $`2<k\le13`$. It fails if 16 points are allowed.

## 1. How often one angle can occur

These are lemmas by a standard counting method. We do not claim them as new, and we do not claim that the bounds are attained, except where an example is named: 8 and 12 right angles for 5 and 6 points (octahedron, with and without one vertex) and 30 equal angles for 12 points (icosahedron).

Fix an angle $`\theta`$ in $`(0°,180°)`$. Let $`G`$ be the graph on $`X`$ that joins pairs at angle $`\theta`$, let $`e`$ be its number of edges and $`d(x)`$ its degrees. The *codegree* of $`x,y`$ is the number of their common neighbours. Write $`C(d,2)=d(d-1)/2`$.

**Lemma 1.** Suppose $`y\ne\pm x`$. Then $`x`$ and $`y`$ have at most 2 common neighbours. If $`\theta=90°`$ and $`x,y`$ have two common neighbours, those are opposite points. If $`y=-x`$ and $`x,y`$ have a common neighbour, then $`\theta=90°`$, and $`x`$ and $`-x`$ have the same neighbours.

*Proof.* Common neighbours $`z`$ satisfy $`z\cdot x=z\cdot y=\cos\theta`$. For $`y\ne\pm x`$ this is a line, which meets the sphere in at most two points. For $`\theta=90°`$ the line passes through the origin. If $`y=-x`$, then $`\cos\theta=-\cos\theta`$. ∎

Counting paths of length two by their middle point gives

```math
\sum_x C(d(x),2)=\sum_{\text{pairs}}\text{codegree}.\qquad\text{(1)}
```

**Lemma 2 (oblique angles).** Let $`\theta\ne90°`$. Then $`e\le8,11,14,17,20,23,27`$ for $`k=5,\dots,11`$, and $`e\le30`$ for $`k=12`$.

*Proof.* By Lemma 1 every codegree is at most 2, so (1) gives $`\sum C(d,2)\le k(k-1)`$. For a given number of edges, $`\sum C(d,2)`$ is smallest when the degrees differ by at most 1. One more edge than claimed (two more for $`k=12`$) would give these minima.

| $`k`$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|
| edges | 9 | 12 | 15 | 18 | 21 | 24 | 28 | 32 |
| least $`\sum C(d,2)`$ | 24 | 36 | 50 | 64 | 78 | 92 | 115 | 140 |
| $`k(k-1)`$ | 20 | 30 | 42 | 56 | 72 | 90 | 110 | 132 |

More edges reduce to these cases by deleting edges. So everything is proved except that 31 edges are impossible for $`k=12`$.

Suppose $`k=12`$ and $`e=31`$. Let $`\delta(x,y)=2-\text{codegree}\ge0`$, and let $`\Delta`$ be the sum of $`\delta`$ over all pairs. The degree sum is 62, so $`\sum C(d,2)\ge10\cdot10+2\cdot15=130`$ and $`\Delta=132-\sum C(d,2)\le2`$. Each triangle is counted three times in the sum of codegrees over edges, so 62 minus the sum of $`\delta`$ over edges is a multiple of 3. Hence that sum is 2, so $`\Delta=2`$ and $`\sum C(d,2)=130`$. Equality forces ten degrees 5 and two degrees 6. Let $`x`$ have degree 6. Counting paths of length two from $`x`$ gives

```math
\sum_{w\sim x}(d(w)-1)=\sum_{y\ne x}\text{codegree}(x,y)\le22,
```

so $`\sum_{w\sim x}d(w)\le28`$. But $`x`$ has six neighbours of degree at least 5, a contradiction. ∎

**Lemma 3 (right angles).** Let $`\theta=90°`$. Then $`e\le8,12,14,17,21,25,27,29`$ for $`k=5,\dots,12`$.

*Proof for $`k=5,6,7`$.* Let $`X`$ contain $`a`$ pairs of opposite points. Codegrees are at most 2 except on these pairs, where the codegree is the common degree. So (1) gives

```math
\sum_x C(d(x),2)\le2(\nu-a)+\sum_{\text{opposite pairs}}d .
```

Move the last sum and the $`-2a`$ to the left. Each point of an opposite pair then costs $`g(d)=(d^2-2d+2)/2`$, each other point (a *single*) costs $`h(d)=(d^2-d)/2`$, and the total cost is at most $`2\nu=k(k-1)`$.

* For all integers $`d\ge0`$: $`g(d)\ge(5d-10)/2`$ and $`h(d)>(5d-10)/2`$, also $`g(d)\ge(7d-18)/2`$ and $`h(d)>(7d-18)/2`$. The first two say $`(d-3)(d-4)\ge0`$ and $`d^2-6d+10>0`$, the others $`(d-4)(d-5)\ge0`$ and $`d^2-8d+18>0`$.
* $`k=5`$, $`e\ge9`$: $`k`$ is odd, so a single exists and the cost exceeds $`(5\cdot18-50)/2=20`$, a contradiction.
* $`k=7`$, $`e\ge15`$: likewise the cost exceeds $`(7\cdot30-126)/2=42`$, a contradiction.
* $`k=6`$, $`e\ge13`$: the cost is at least $`(7\cdot26-108)/2=37>30`$, a contradiction.

*Proof for $`k\ge8`$. Pairing up.* If $`X`$ has two singles $`s,t`$, name them so that $`d(s)\ge d(t)`$, and replace $`t`$ by $`-s`$. The new set again has $`k`$ points and one more opposite pair. The number of right angles changes by $`-d(t)+d(s)`$ if $`s,t`$ are not orthogonal, and by $`-d(t)+d(s)-1`$ if they are. So it drops by at most 1, and only when $`s\perp t`$. Four unit vectors in $`\mathbb R^3`$ cannot be pairwise orthogonal. So while there are at least 4 singles we may choose $`s,t`$ not orthogonal and lose nothing. Continue until at most one single is left. At most one step, the last, loses 1.

*Fully paired sets.* Now $`X`$ consists of $`\lfloor k/2\rfloor`$ opposite pairs and $`k\bmod2`$ singles. Let $`L`$ be the $`\lceil k/2\rceil`$ lines spanned by them, with the orthogonality graph $`Q`$ on $`L`$. Two distinct lines have at most one common perpendicular, so every codegree in $`Q`$ is at most 1 and $`\sum C(d_Q,2)\le C(|L|,2)`$.

* 4 lines: 5 edges would need $`\sum C(d,2)\ge3+3+1+1=8>6`$, so $`Q`$ has at most 4 edges.
* 5 lines: 7 edges would need $`4\cdot3+1=13>10`$, so at most 6.
* 6 lines: at most 7. With 8 edges, $`\sum C(d,2)\ge4\cdot3+2\cdot1=14`$ out of at most 15, so the sum of codegrees over the 8 edges is 8 or 7. Yet it is three times the number of triangles.

For even $`k`$ the number of right angles in $`X`$ is $`4|E(Q)|`$, at most 16, 24, 28 for $`k=8,10,12`$. For odd $`k`$ let the line of the single have degree $`q`$ in $`Q`$. The number is $`4(|E(Q)|-q)+2q=2|E(Q)|+2(|E(Q)|-q)`$. Here $`|E(Q)|-q`$ counts edges on the $`\lfloor k/2\rfloor`$ paired lines. For $`k=9`$ this gives at most $`2\cdot6+2\cdot4=20`$, for $`k=11`$ at most $`2\cdot7+2\cdot6=26`$.

Adding the possible loss of 1 gives 17, 21, 25, 27, 29. ∎

## 2. Convexity

**Lemma 4.** (i) If all $`n_i\le C`$ and $`\nu=qC+r`$ with $`0\le r<C`$, then $`S\le qf(C)+f(r)`$, with equality only for the multiplicities $`(C,\dots,C,r)`$.
(ii) If $`n_1\le C`$ and $`n_1+n_2\le T`$, where $`C\ge T-C\ge\nu-T\ge0`$, then $`S\le f(C)+f(T-C)+f(\nu-T)`$.

*Proof.* $`f`$ is strictly convex on $`[0,\infty)`$. In both cases the ordered multiplicities are majorised by the stated ones (compare partial sums). So this is Karamata's inequality, with its equality case for strictly convex $`f`$. ∎

## 3. The smallest and the largest angle

**Lemma 5.** Let $`\delta`$ be the smallest angle in $`X`$ and $`k\ge4`$. At most $`3k-6`$ pairs have angle $`\delta`$. If exactly 30 pairs of a 12-point set have the smallest angle, $`X`$ is a regular icosahedron.

*Proof.* Here $`0<\delta<180°`$. Join each pair at angle $`\delta`$ by its great-circle arc. We claim that two different arcs meet only in common endpoints. A point $`z`$ of $`X`$ inside an arc $`xy`$ would have angle less than $`\delta`$ to $`x`$. Two different arcs from the same endpoint have no other common point, because $`\delta<180°`$. Finally suppose arcs $`xy`$ and $`zw`$ with four different endpoints have a common interior point $`p`$. Write $`|\cdot|`$ for angular distance. Then $`|xz|+|yw|\le|xp|+|pz|+|yp|+|pw|=2\delta`$, and also $`|xw|+|yz|\le2\delta`$. All four distances on the left are at least $`\delta`$, so all these triangle inequalities are equalities. So $`p`$ lies on the arcs $`xz`$ and $`xw`$, and seen from $`p`$ both $`z`$ and $`w`$ lie in the direction opposite to $`x`$. But $`p`$ lies between $`z`$ and $`w`$, a contradiction.

So the graph is drawn on the sphere without crossings, and it has at most $`3k-6`$ edges. Now let $`k=12`$ with $`30=3\cdot12-6`$ edges. Every face is then bounded by a triangle, so neighbours of $`x`$ that are consecutive around $`x`$ are themselves at angle $`\delta`$. The spherical cosine rule gives the angle $`A`$ at $`x`$ between such consecutive arcs:

```math
\cos A=\frac{\cos\delta-\cos^2\delta}{\sin^2\delta}=\frac{\cos\delta}{1+\cos\delta}<\frac12,
```

so $`A>60°`$. The turning gap between consecutive arcs is $`A`$ or $`360°-A`$, in any case more than $`60°`$, so $`d(x)\le5`$. The degree sum is 60, so every degree is 5. The five gaps at $`x`$ add up to $`360°`$, and a gap of $`360°-A`$ together with four gaps of at least $`A`$ would exceed that. So all gaps are $`72°`$, and $`\cos\delta=\cos72°/(1-\cos72°)=1/\sqrt5`$, the edge angle of the regular icosahedron.

Choose adjacent $`x,y`$ in $`X`$ and place a regular icosahedron $`I`$ with $`x,y`$ as adjacent vertices. The five neighbours of a point are determined by the point and one of its neighbours, by the same rule in $`X`$ and in $`I`$. Moving along edges, the connected graph of $`I`$ shows $`I\subseteq X`$. Both have 12 points, so $`X=I`$. ∎

**Lemma 6.** At most $`2k-2`$ pairs have the largest angle $`M`$ of $`X`$ ($`k\ge3`$).

*Proof.* If $`M=180°`$ there are at most $`k/2`$ pairs. Let $`M<180°`$ and $`\mu=180°-M`$. Then $`X`$ and $`-X`$ are disjoint. For $`x,y`$ in $`X`$ we have $`|x,-y|=180°-|xy|\ge\mu`$ (also for $`x=y`$). For every pair at angle $`M`$ draw the two arcs of length $`\mu`$ from $`x`$ to $`-y`$ and from $`y`$ to $`-x`$. As before, no vertex lies inside an arc: a point $`z`$ of $`X`$ there would have $`|z,-y|<\mu`$, and a point $`-w`$ there would have $`|x,-w|<\mu`$. Two different arcs with a common endpoint meet only there. If arcs $`x`$ to $`-y`$ and $`z`$ to $`-w`$ with $`x\ne z`$, $`y\ne w`$ had a common interior point $`p`$, then $`|x,-w|+|z,-y|\le2\mu`$, so equality holds throughout. So $`p`$ lies between $`x`$ and $`-w`$ and also between $`x`$ and $`-y`$, and $`|p,-w|=\mu-|xp|=|p,-y|`$. Hence $`-w=-y`$, a contradiction. This is a drawing without crossings of a simple bipartite graph on $`2k`$ vertices, so twice the number of pairs is at most $`2(2k)-4`$. ∎

(That the diameter of $`k`$ points in $`\mathbb R^3`$ occurs at most $`2k-2`$ times is a classical theorem of Grünbaum, Heppes and Straszewicz. The argument above is a short proof for points on a sphere.)

## 4. Proof of Theorem 1

* **$`k\le7`$.** $`E\le\log_2\nu\le\log_2 21<4.40`$.
* **$`8\le k\le10`$.** By Lemmas 2 and 3 every $`n_i\le25`$, so $`E\le\log_2 25<4.65`$. (An angle of $`180°`$ occurs at most $`k/2`$ times.)
* **$`k=11`$.** Every $`n_i\le27`$, and Lemma 4(i) gives $`E\le(2f(27)+f(1))/55<4.669`$.
* **$`k=12`$.** Every $`n_i\le30`$, and Lemma 4(i) gives $`S\le2f(30)+f(6)`$, which is the value of the icosahedron.

Suppose equality holds. Then $`k=12`$ and the multiplicities are exactly $`(30,30,6)`$. The largest angle occurs at most 22 times by Lemma 6, so it is the one that occurs 6 times. The smallest angle therefore occurs 30 times, and Lemma 5 shows that $`X`$ is a regular icosahedron. ∎

No computer is needed for Theorem 1.

## 5. Proof of Theorem 2

**$`k=4`$.** $`E\le\log_2 6`$, with equality only if all six angles are equal, which is the regular tetrahedron.

**$`k=5`$.** All $`n_i\le8`$, so $`S\le f(8)+f(2)`$. Equality needs an angle graph $`G`$ with 8 edges, that is, the complete graph on 5 points minus two edges. If the missing edges are $`ab`$ and $`ac`$, the adjacent points $`d,e`$ have three common neighbours $`a,b,c`$, which contradicts Lemma 1 (they would have to be opposite and also at the angle $`90°`$). So the missing edges are disjoint, say $`ac`$ and $`bd`$. Then $`a`$ and $`c`$ have three common neighbours, so $`c=-a`$ and $`\theta=90°`$, and similarly $`d=-b`$. The fifth point is orthogonal to $`a`$ and $`b`$. This is the octahedron minus a vertex.

**$`k=6`$.** All $`n_i\le12`$, so $`S\le f(12)+f(3)`$. Equality needs 12 equal angles, which are right angles by Lemma 2. The cost in the proof of Lemma 3 is then at least $`(7\cdot24-108)/2=30=k(k-1)`$, and strictly more if there is a single. So $`X`$ is three opposite pairs with $`4\cdot3`$ right angles, the octahedron.

**$`7\le k\le11`$ (and again $`k=12`$).**

**Lemma 7 (known: six points, two inner products).** Up to rotation and reflection, exactly six 6-point subsets of the unit sphere have exactly two inner products $`a>b`$: the octahedron ($`a,b=0,-1`$), the triangular prism with square sides ($`a,b=1/7,-5/7`$), and four sets with $`a,b=\pm1/\sqrt5`$, each consisting of one vertex from each of the six diagonals of a regular icosahedron. The numbers of pairs with inner product $`a`$ are 12, 9 and 5, 6, 9, 10.

*Source and new check.* The count is due to Einhorn and Schoenberg (1966), who classified the two-distance sets of $`\mathbb R^3`$. We read their result in Szöllősi, [arXiv:1806.07861](https://arxiv.org/abs/1806.07861), Proposition 5, not in the original. It is only checked again here. For each of the 156 graphs on six vertices the matrix of inner products has 1 on the diagonal, $`a`$ on edges, $`b`$ on non-edges, and must be positive semidefinite of rank at most 3. Two programs written separately solve the equations exactly for every graph, one through eigenvalues of the adjacency matrix and one by eliminating $`a`$ and $`b`$ from the $`4\times4`$ principal minors. The candidates are then sorted with decimals of at least 30 digits: whether they are positive semidefinite and, in the second program, which roots belong together and whether they lie in the right range. For the six sets that remain, `check_all.py` repeats the test exactly. The first program rejects no candidate at the decimal step. The second rejects three, all with $`a=1/3`$, $`b=-1/3`$, where the least eigenvalue is exactly $`-2/3`$. So no rejection is close. Both return the same six sets (`checks/compare_sets.py`). ∎

The eigenvalue route in words: the matrix is $`(1-b)I+bJ+(a-b)A`$ with $`A`$ the adjacency matrix. Its kernel has dimension at least 3, so at least 2 inside the vectors with coordinate sum 0, and there $`A`$ acts as $`\lambda=-(1-b)/(a-b)<-1`$. So $`\lambda`$ is an at least double eigenvalue of $`A`$, which leaves few graphs. For each of them the rank condition is linear in $`b/(1-b)`$.

**Lemma 8 (extension).** Let $`Y`$ be one of the six sets and $`p`$ a unit vector, not in $`Y`$, whose inner products with at least five points of $`Y`$ lie in $`\{a,b\}`$. Then $`Y`$ is one of the four icosahedral sets and $`p=-y`$ for some $`y`$ in $`Y`$. In that case $`p\cdot y=-1`$ for this $`y`$, and the other five inner products are $`\pm1/\sqrt5`$.

*Proof.*

* *Octahedron.* For at least two of the three axes $`\pm u`$, both $`p\cdot u`$ and $`-p\cdot u`$ lie in $`\{0,-1\}`$, so $`p\cdot u=0`$. For the third axis one of its points $`u`$ has $`p\cdot u`$ in $`\{0,-1\}`$. As $`p\ne0`$, $`p=-u`$, which is in $`Y`$.
* *Prism.* Write the points as $`u_i=\tau_i+h/2`$ and $`w_i=\tau_i-h/2`$ with $`\tau_1+\tau_2+\tau_3=0`$ and $`h`$ orthogonal to all $`\tau_i`$. Put $`t=p\cdot h`$, so $`p\cdot u_i-p\cdot w_i=t`$. The missing point lies in one triangle. By symmetry (reflect in the plane orthogonal to $`h`$) let it be $`w_3`$, so $`p\cdot u_1,p\cdot u_2,p\cdot u_3,p\cdot w_1,p\cdot w_2`$ are in $`\{1/7,-5/7\}`$. Then $`t`$ is 0 or $`\pm6/7`$, and $`p\cdot u_1+p\cdot u_2+p\cdot u_3=3t/2`$. If $`t=0`$, three numbers from $`\{1,-5\}`$ add up to 0, impossible. If $`t=6/7`$, the sum is $`9/7`$, more than the maximum $`3/7`$. If $`t=-6/7`$, then $`p\cdot u_1=p\cdot u_2=-5/7`$, so $`p\cdot u_3=-9/7+10/7=1/7`$ and $`p\cdot w_3=1/7+6/7=1`$. So $`p=w_3`$, which is in $`Y`$.
* *Icosahedral sets.* Let $`\pm v_0,\dots,\pm v_5`$ be the endpoints of the diagonals. The symmetry group acts transitively on diagonals, so let the omitted point be $`\pm v_0`$ and take $`v_j`$, $`1\le j\le5`$, to be the neighbours of $`v_0`$. With $`v_0=(0,0,1)`$ they are $`v_j=(2\cos(72°j),2\sin(72°j),1)/\sqrt5`$. For $`\omega=e^{4\pi i/5}`$ we have $`\sum_j\omega^jv_j=0`$, since the third coordinates sum to 0 and the first two involve only $`\sum_je^{\pm2\pi ij/5}e^{4\pi ij/5}=0`$. If $`p\cdot v_j=\varepsilon_j/\sqrt5`$ with signs $`\varepsilon_j`$, then $`\sum\varepsilon_j\omega^j=0`$. The minimal polynomial of $`\omega`$ over the rationals is $`1+x+x^2+x^3+x^4`$, so all $`\varepsilon_j`$ are equal. The $`v_j`$ span $`\mathbb R^3`$, so $`p=v_0`$ or $`-v_0`$. One of these is in $`Y`$, and $`p`$ is the other. ∎

**Consequence (known).** *Every subset of the sphere with at most two angles has at most 6 points.* This is due to Croft (1962), who proved it for all of $`\mathbb R^3`$. It is only checked again here. Suppose the set had 7 points. At most 4 points of the sphere are at equal mutual angles. So six of the points form a set $`Y`$ from Lemma 7, and the seventh point contradicts Lemma 8, because $`-1`$ is not one of the two inner products of an icosahedral set.

**Lemma 9.** Let $`7\le k\le12`$. Then $`n_1+n_2\le\nu-(k-6)`$, with equality only if $`X`$ is contained in the vertex set of a regular icosahedron and contains exactly $`k-6`$ opposite pairs, all other angles having inner product $`\pm1/\sqrt5`$.

*Proof.* Let $`R`$ be the graph on $`X`$ of all pairs that belong to neither of the two most frequent angles. Any set of points without an $`R`$-edge has at most two angles, so at most 6 points. Deleting one endpoint of each edge of $`R`$ leaves such a set, so $`k-|R|\le6`$. If $`|R|=k-6`$ and two edges of $`R`$ shared a point, deleting that point first would leave at least 7 points, a contradiction. So $`R`$ is a matching. Let $`Y`$ be a set obtained by deleting one endpoint of every edge of $`R`$. It has 6 points and exactly two angles, so it is one of the six sets. Each deleted point $`p`$ has only its partner $`y`$ as an $`R`$-neighbour in $`Y`$, so its inner products with the other five points of $`Y`$ lie in $`\{a,b\}`$. Such points exist because $`k\ge7`$. By Lemma 8, $`Y`$ is icosahedral and $`p`$ is the opposite of a point of $`Y`$. That point is $`y`$, because $`-1`$ is not in $`\{a,b\}`$. ∎

**End of the proof of Theorem 2.** Put $`T=\nu-(k-5)`$ and let $`C`$ be the common bound of Lemmas 2 and 3. If $`n_1+n_2\le T`$, Lemma 4(ii) gives $`S\le f(C)+f(T-C)+f(k-5)`$.

| $`k`$ | $`C`$, $`T-C`$, $`k-5`$ | bound for $`S`$ | $`S`$ claimed in Theorem 2 |
|---|---|---|---|
| 7 | 14, 5, 2 | 66.913 | 67.020 |
| 8 | 17, 8, 3 | 98.242 | 98.657 |
| 9 | 21, 11, 4 | 138.293 | 138.417 |
| 10 | 25, 15, 5 | 186.310 | 186.677 |
| 11 | 27, 22, 6 | 242.000 | 243.802 |
| 12 | 30, 29, 7 | 307.740 | 309.923 |

So a maximiser has $`n_1+n_2=\nu-(k-6)`$, and by Lemma 9 it is a subset of the icosahedron that contains $`k-6`$ full diagonals and one endpoint of each of the other $`12-k`$. Let $`H`$ be these $`12-k`$ single points. Between a full diagonal and any point off it, there is one pair with inner product $`1/\sqrt5`$ and one with $`-1/\sqrt5`$. So the two large multiplicities differ by $`|s-l|`$, where $`s`$ and $`l`$ count the two kinds of pairs inside $`H`$. Since $`s+l`$ is fixed, $`S`$ grows with $`|s-l|`$.

* $`|H|=0`$ or 1: the difference is 0. $`|H|=2`$: it is 1. $`|H|=3`$: it is at most 3, attained by a face and by three vertices that are pairwise at the obtuse angle.
* $`|H|=4`$: six equal angles would be a regular tetrahedron, with inner product $`-1/3`$, so at most 5 pairs agree and the difference is at most 4. This is attained by two adjacent faces.
* $`|H|=5`$: by the argument for $`k=5`$, 8 equal angles force $`\theta=90°`$, so at most 7 pairs agree and the difference is at most 4. It is attained by a vertex and four of its neighbours.

This gives the multiplicities in the table. That the maximisers fall into 2, 2, 2, 2, 1, 1 classes for $`k=7,\dots,12`$ was found by listing all subsets of the icosahedron (`checks/check_all.py`, step 4). For $`k=7,\dots,10`$ the two classes are exchanged by swapping the angles $`63.4°`$ and $`116.6°`$. The bound for 12-point sets that are not icosahedra is the last row of the table divided by 66. ∎

## 6. Points on one circle

**Proof of Theorem 3.** We measure angles from the centre of the circle. If it is not a great circle, the angle between two bonds is a strictly increasing function of this one, so the classes are the same. On a circle each point has at most two partners at a given angle $`\theta<180°`$ and at most one at $`180°`$. So every multiplicity is at most $`k`$. Write $`\nu=k\cdot(k-1)/2`$ for odd $`k`$ and $`\nu=k(k/2-1)+k/2`$ for even $`k`$. Lemma 4(i) bounds $`S`$ by the values at multiplicities $`(k,\dots,k)`$ and $`(k,\dots,k,k/2)`$, which are those of the regular $`k`$-gon.

Conversely let these multiplicities occur. A class with $`k`$ pairs has $`\theta<180°`$ and every point has both partners, so $`X`$ is invariant under rotation by $`\theta`$. Let $`\Gamma`$ be the finite group of rotations that preserve $`X`$. Then $`X`$ is a union of $`t`$ orbits of $`\Gamma`$ of equal size $`k/t`$, and two points in different orbits do not differ by an element of $`\Gamma`$, so their pair is not in a class with $`k`$ pairs. For odd $`k`$ this forces $`t=1`$. For even $`k\ge4`$, $`t\ge2`$ would give at least $`k^2/4>k/2`$ pairs outside the full classes, a contradiction. So $`X`$ is one orbit, a regular $`k`$-gon. ∎

This is close to known results. The equality case largely follows from theorems of Altman (1963) and Fishburn (1995) on convex polygons with few distances, see [PRIOR_WORK.md](PRIOR_WORK.md). The statement is about points on one circle. For general or convex sets in the plane the question is a different one.

## 7. Many points in space

**Proof of Theorem 4.** *Lower bound.* For odd $`k`$ the regular $`k`$-gon on a great circle has $`E=\log_2 k`$. For even $`k`$ it has $`E=[(k-2)\log_2 k+\log_2(k/2)]/(k-1)=\log_2 k-1/(k-1)`$.

*Upper bound.* By concavity of the logarithm $`E=\sum(n_i/\nu)\log_2 n_i\le\log_2(\sum n_i^2/\nu)`$. The number of ordered quadruples $`(p,p',q,q')`$ in $`X`$ with $`p\cdot p'=q\cdot q'\ne1`$ is $`4\sum n_i^2`$. The method of [Guth and Katz](https://doi.org/10.4007/annals.2015.181.1.2) bounds it by $`O(k^3\log k)`$ on the sphere too: see Rudnev and Selig, *On the use of the Klein quadric for geometric incidence problems in two dimensions*, [arXiv:1412.2909](https://arxiv.org/abs/1412.2909) (proof of their Theorem 2), who credit the observation to T. Tao. If $`X`$ contains antipodal points, the pairs $`(p,q)`$ and $`(-p,-q)`$ give the same line there. Every line then arises from at most two pairs, so the bound changes by at most a constant factor. Hence $`E\le\log_2(O(k\log k))`$.

*Explicit bound.* In the notation of Lemmas 2 and 3 every point costs at least $`(d^2-2d)/2`$, with total cost at most $`k(k-1)`$, at any angle below $`180°`$. So the average degree $`D`$ satisfies $`D^2-2D\le2(k-1)`$, that is $`D\le1+\sqrt{2k-1}`$, and $`n_i=kD/2`$. At $`180°`$ we have $`n_i\le k/2`$. Finally $`E\le\log_2\max n_i`$. ∎

## 8. A second proof of uniqueness, and thirteen points

**Lemma 10 (union bound).** Let $`a,b`$ be two inner products, and let $`R`$ be the graph on $`X`$ of all pairs with any other inner product. Write $`N(x)`$ for the $`R`$-neighbours of $`x`$ and $`\rho(x)=|N(x)|`$. If $`x\ne\pm y`$, then at least $`k-10`$ points $`z`$ other than $`x,y`$ lie in $`N(x)\cup N(y)`$.

*Proof.* For any other $`z`$ the pair $`(z\cdot x,z\cdot y)`$ is one of $`(a,a),(a,b),(b,a),(b,b)`$. Each of these fixes $`z\cdot x`$ and $`z\cdot y`$, so $`z`$ lies on a line, which contains at most two points of the sphere. So there are at most 8 such $`z`$, among the $`k-2`$ points other than $`x,y`$. ∎

**Second proof of uniqueness in Theorem 1.** Let $`k=12`$ with multiplicities 30, 30, 6, and let $`R`$ be the class with 6 pairs, so $`\sum\rho=12`$. If $`\rho(x)=0`$, Lemma 10 gives $`\rho(y)\ge2`$ for the at least 10 points $`y\ne\pm x`$, too many. So $`\rho(x)=1`$ for all $`x`$. If $`xy`$ is an $`R`$-edge with $`y\ne-x`$, then $`N(x)\cup N(y)=\{x,y\}`$, which contradicts Lemma 10. So $`R`$ consists of six opposite pairs, $`X=-X`$, and the other two inner products are $`a`$ and $`-a`$ with $`a>0`$. Each $`x`$ has exactly five points at inner product $`a`$ and five at $`-a`$. Lemma 10 holds with equality 8, so a pair $`x\ne\pm y`$ has exactly 2 points $`z`$ with $`z\cdot x=z\cdot y=a`$. Hence each of the five neighbours of $`x`$ in the graph of inner product $`a`$ has exactly two neighbours among the other four. So they form a 5-cycle, in a plane orthogonal to $`x`$, with equal steps $`\alpha`$ and $`\cos\alpha=(a-a^2)/(1-a^2)>0`$. So $`\alpha=72°`$ and the neighbours form a regular pentagon, with $`a=\cos72°/(1-\cos72°)=1/\sqrt5`$. These five points, $`x`$ and the opposite points are the vertices of a regular icosahedron. ∎

This proof uses neither planarity nor Lemmas 5 and 6. It is the one formalised in Lean.

**Theorem 5, precise form.** If $`X`$ has 13 points, then

```math
E(X)\le\frac{f(35)+f(29)+f(12)+f(2)}{78}<4.685<E_{\rm ico}.
```

So Theorem 1 holds with 13 in place of 12.

This uses a theorem of Shinohara: a 12-point subset of the sphere in $`\mathbb R^3`$ with exactly three distances is the vertex set of a regular icosahedron (Theorem 1.1(ii) of [arXiv:1309.2047](https://arxiv.org/abs/1309.2047), quoted there from the author's PhD thesis, reference [14]; it also follows from Theorem 1.2 of the same preprint, whose proof uses computer calculations). Theorem 1.2 is stronger: it says the same for 12 points anywhere in space. Szöllősi and Östergård obtained it independently by computer ([arXiv:1804.06040](https://arxiv.org/abs/1804.06040), Theorem 4.5). We did not prove it again. By Lemma 10, 12 points have at least three distances: with only two, $`N(x)\cup N(y)`$ would be empty, but it has at least 2 points.

*Step 1: every $`n_i\le35`$.* For oblique angles, 36 pairs would need $`\sum C(d,2)\ge7\cdot15+6\cdot10=165>13\cdot12`$. For right angles, pair up as in Lemma 3 until one single is left. Its line and the six others carry an orthogonality graph with at most 10 edges, since 11 edges on 7 lines would need $`\sum C(d,2)\ge6\cdot3+6=24>21`$ (one line of degree 4, six of degree 3). The six paired lines carry at most 7. So the number is at most $`2\cdot10+2\cdot7+1=35`$. An angle of $`180°`$ occurs at most 6 times.

*Step 2: $`n_1+n_2\le64`$.* If one of the two is the angle $`180°`$, the sum is at most 41. Otherwise let $`a,b`$ be the two inner products and $`R`$ as in Lemma 10. We show $`\sum\rho\ge28`$, that is, $`|R|\ge14`$. Lemma 10 says that $`N(x)\cup N(y)`$ has at least 3 points other than $`x,y`$ if $`x\ne\pm y`$. So, for $`x\ne\pm y`$:

* (A) $`\rho(x)+\rho(y)\ge3`$;
* (B) if $`xy`$ is an $`R`$-edge, $`\rho(x)+\rho(y)\ge5`$;
* (C) if $`x`$ and $`y`$ have a common $`R`$-neighbour, $`\rho(x)+\rho(y)\ge4`$.

Suppose $`\sum\rho\le27`$, so $`\sum\rho\le26`$, as it is even.

* Some $`\rho(x)=0`$. By (A) at least 11 points have $`\rho\ge3`$, and $`\sum\rho\ge33`$.
* All $`\rho\ge2`$. Then all $`\rho=2`$, and every $`x`$ has an $`R`$-neighbour other than $`-x`$, against (B).
* Some $`\rho(x)=1`$, with $`R`$-neighbour $`p\ne-x`$. By (B) $`\rho(p)\ge4`$. By (A) all points except $`x,-x,p`$ have $`\rho\ge2`$. By (C) the at least two $`R`$-neighbours of $`p`$ other than $`\pm x`$ have $`\rho\ge3`$. If $`-x`$ is in $`X`$, then $`\rho(-x)\ge1`$ by the first case, and $`\sum\rho\ge1+1+4+10\cdot2+2=28`$. If $`-x`$ is not in $`X`$, there are 11 other points and the sum is larger still.
* Some $`\rho(x)=1`$, with $`R`$-neighbour $`p=-x`$. Let $`W`$ be the other 11 points and $`j=\rho(p)-1`$. By (A) and (C) all of $`W`$ has $`\rho\ge2`$, and the $`j`$ neighbours of $`p`$ in $`W`$ have $`\rho\ge3`$. So $`\sum\rho\ge1+(1+j)+22+j`$ and $`j\le1`$. Let $`H`$ be the points of $`W`$ with $`\rho\ge3`$. The sum over $`W`$ is at most $`24-j`$, so $`|H|\le2-j`$ and the sum of $`\rho`$ over $`H`$ is at most $`2|H|+2-j\le6-3j`$. Every point $`y`$ of $`W`$ outside $`H`$ has $`\rho(y)=2`$ and an $`R`$-neighbour other than $`-y`$. That neighbour has $`\rho\ge3`$ by (B), so it is not $`x`$. It is not $`p`$ either, because the neighbours of $`p`$ in $`W`$ have $`\rho\ge3`$. So it lies in $`H`$. Hence $`11-|H|\le6-3j`$. But $`11-|H|\ge9+j`$, a contradiction.

*Step 3: $`n_1+n_2+n_3\le76`$, or $`X`$ is an icosahedron with one more point.* Let $`R_3`$ be the graph of pairs in none of the three largest classes. If all edges of $`R_3`$ can be covered by deleting one point $`p`$ (in particular if $`R_3`$ has at most one edge), the other 12 points have at most three angles. By Shinohara's theorem they form an icosahedron $`I`$, and $`X=I\cup\{p\}`$. Otherwise $`R_3`$ has at least two edges.

*Step 4, first case.* $`X=I\cup\{p\}`$. The inner products of $`p`$ with $`v`$ and $`-v`$ are opposite. Let $`j`$ be the number of the six diagonals $`\pm v`$ with $`p\cdot v=\pm1/\sqrt5`$. The angles of $`I`$ then occur $`30+j`$, $`30+j`$ and 6 times ($`p`$ is not in $`I`$, so no new opposite pair arises), and there are $`12-2j`$ other pairs. Step 2 gives $`60+2j\le64`$, so $`j\le2`$. Then $`S\le2f(30+j)+f(6)+f(12-2j)\le359.6`$.

*Step 4, second case.* $`n_1\le35`$, $`n_1+n_2\le64`$, $`n_1+n_2+n_3\le76`$ and $`\sum n_i=78`$. All such sequences are majorised by $`(35,29,12,2)`$, so $`S\le f(35)+f(29)+f(12)+f(2)=365.4`$. The value of the icosahedron is $`78E_{\rm ico}=366.27`$. ∎

**Beyond 13.** Sixteen vertices of the regular dodecahedron can be chosen with multiplicities $`(42,36,18,18,6)`$, which gives $`E=4.8185>4.6958`$ (`checks/check_dodecahedron.py`, exact). So the icosahedron is no longer optimal once $`k=16`$ is allowed. Whether it is optimal for $`k\le14`$ or $`k\le15`$ is [open here](CONJECTURES.md).

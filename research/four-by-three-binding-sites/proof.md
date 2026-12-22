# The generic four-by-three binding count

This is the first proof. The AI referee read it and found no gap. A second proof of the lower bound, by the referee, is in [second-proof.md](second-proof.md). The [README](README.md) explains the terms in plain words.

## Statement and conventions

Ren, Martini and Torres, [*Decoupled molecules with binding polynomials of bidegree (n, 2)*](https://doi.org/10.1007/s00285-018-1295-x), Question 6.1 ([p. 15 of the arXiv version](https://arxiv.org/pdf/1711.06865#page=15)), write

> The smallest interesting example is the case (4, 3) for which we conjecture that the number equals 162432.

**Theorem.** On a nonempty Zariski open subset of the complex coefficient space of bidegree $`(4,3)`$ with constant coefficient 1, fixing any one ordering of the two sets of single-site constants gives exactly **162432 distinct torus solutions**, all simple. Equivalently this is the number of orbits under relabeling. For each assignment of the two sets of opposite-edge factors there are **1128** solutions.

We use the rectangle rule of the paper's Definitions 2.4–2.5 and §5, with empty subsets included for the axes and interactions running over the cross pairs, as in the explicit example in §5.1. This spells out the indexing where the preprint has misprints. Use zero-based indices $`R=\{0,1,2,3\}`$ and $`C=\{0,1,2\}`$. Write $`g_i,h_j`$ for the two types of site constants and $`w_{ij}`$ for the cross interactions, all nonzero complex numbers. For a list $`g`$ let $`g_I=\prod_{i\in I}g_i`$ and similarly for $`h`$. The coefficient of degree $`(a,b)`$ is

```math
A_{ab}=\sum_{|I|=a,\ |J|=b} g_I h_J\prod_{i\in I,j\in J} w_{ij}.
```

## 1. The parameter space and the reduced system

The axis polynomials are $`\prod_i(1+g_i X)`$ and $`\prod_j(1+h_j Y)`$. Their generic factors are distinct within each type. Fix a labeling. Put
```math
r_i=\prod_j w_{ij},\qquad c_j=\prod_i w_{ij},\qquad
 u_i=g_i r_i,\quad v_j=h_j c_j.
```
The coefficient of $`Y^3`$ as a polynomial in $`X`$ is $`h_C\prod_i(1+u_iX)`$, and the coefficient of $`X^4`$ is $`g_R\prod_j(1+v_jY)`$. Thus the other two edges specify unordered $`u,v`$. Their common corner says exactly $`\prod r_i=\prod c_j`$. Generically the factors are again distinct and nonzero, giving $`4!3!=144`$ disjoint assignments.

For fixed margins let $`W`$ have upper left $`3\times 2`$ block all ones, $`W_{i2}=r_i`$ for $`i<3`$, $`W_{3j}=c_j`$ for $`j<2`$, and $`W_{32}=r_3/(c_0c_1)`$. Its margins are correct. Introduce the six coordinates $`x_{ij}`$ for $`i<3,j<2`$, in row-major order. Write $`e_{ij}`$ for the vector with component at $`(s,t)`$ equal to
```math
(\mathbf 1_{i=s}-\mathbf 1_{i=3})(\mathbf 1_{j=t}-\mathbf 1_{j=2}).
```
Then $`w_{ij}=W_{ij}x^{e_{ij}}`$ is a torus isomorphism onto the given margin fiber, with inverse reading off the upper left entries. Indeed the sums of the $`e_{ij}`$ along every row and column vanish, and the other six entries of $`w`$ are forced successively. The six free entries of $`W`$ outside the block parametrize all compatible margins isomorphically.

Let $`B`$ be the torus of $`g,h`$ and these six free entries of $`W`$. For the moment take a generic point of $`B`$. The six remaining target coefficients $`y_{ab}`$, $`1\le a\le3`$, $`1\le b\le 2`$, are independent. Denote by $`F_{ab}(x)`$ the corresponding sums after substitution. Solve $`F_{ab}-y_{ab}=0`$.

## 2. Faces and the root-count theorem

Write
```math
E(I,J)=\sum_{i\in I,j\in J} e_{ij},\qquad
 B(I,J)=g_I h_J\prod_{i\in I,j\in J}W_{ij}.
```
Complementing both subsets preserves $`E`$ by the zero sums. Pair each equation with its double complement. For the first member take $`J=\{j\}`$ and the following choices of $`I`$. Each index carries the coefficient column $`(B(I,J), B(R\setminus I,C\setminus J))^t`$.

| Name | Degrees in order | Index before the column $`j`$ | Exponent |
|---|---|---|---|
| $`P`$ | $`(1,1),(3,2)`$ | row $`i`$ | $`e_{ij}`$ |
| $`N`$ | $`(3,1),(1,2)`$ | omitted row $`i`$ | $`-e_{ij}`$ |
| $`Q`$ | $`(2,1),(2,2)`$ | pair $`i<k`$ | $`e_{ij}+e_{kj}`$ |

Use the same letters for the convex hulls. Order rows or row pairs lexicographically, then columns, starting at 0. The verifier checks that the lists have 12, 12 and 18 distinct points respectively, each spanning six dimensions with sum zero. Thus zero is strictly interior to each hull (a supporting functional through the average would be constant). The right sides never enter a proper initial system.

We apply D. N. Bernstein, *The number of roots of a system of equations*, Functional Analysis and Its Applications **9** (1975), 183–185, [Theorem 2](https://doi.org/10.1007/BF01075595). The sufficient direction used here is that if for every nonzero weight the maximizing terms of the equations have no common torus zero, the torus roots are isolated and their number with multiplicity is the mixed volume. Reversing weights interchanges maximizing and minimizing. The convention for mixed volume is the coefficient of $`t_1\cdots t_6`$ in ordinary volume of the weighted sum of the six Newton polytopes, with unit lattice cube of volume 1. In particular we must verify the boundary condition for the **constrained** coefficient family.

The maximizing sets of indices form a tuple $`T=(T_P,T_N,T_Q)`$, equivalently a face of $`S=P+N+Q`$. Indeed the maximum of a sum is the sum of the maxima, and the maximizing face is the sum of the three exposed faces. The tuple can be recovered from this face by recording all indices that can participate in a sum lying in it. Intersecting faces amounts to intersecting corresponding index sets, with emptiness if any one intersection is empty. To see this, every decomposition of a point in both faces must attain both maxima componentwise. A nonempty common component face contains a vertex of the corresponding polytope. This argument also works for any strictly positive scaling of the summands.

Row and column permutations act by lattice automorphisms. In fact the $`e_{ij}`$ are tensor products of two lists consisting each of a standard basis followed by minus its sum. Every permutation of such a list is unimodular since any sublist omitting one element is an integral basis. The symmetry acts on the three ordered index sets as in the table. It also preserves generic solvability of a face system. Permute $`g,h,w`$ together and re-express the permuted margins in our chart. The permuted $`W`$ and the new canonical $`W`$ have the same margins, so their ratio gives just a translation in the six-dimensional torus. Together with the lattice automorphism this is an invertible change of variables identifying the corresponding face sums. The induced map on $`B`$ is invertible. Hence a nonempty open condition proved for one representative gives one for every translate, possibly on different opens. A finite intersection is still nonempty by irreducibility.

## 3. Certifying the faces and volume

The first array in [certificates/certificate.json](certificates/certificate.json) contains one outward weight per proposed facet orbit. The following describes the independent verification algorithm in [check.py](check.py). It needs only integer and rational arithmetic. No part of the search that produced the certificate is assumed correct.

**Completeness test.** For each weight take the maximizing tuple directly. The dimension of a tuple is the rank of all within-component differences from one chosen index per component. These span its direction space since the other two summands can be held fixed. Require dimension five and disjoint orbits. This gives genuine facets. To certify completeness, use the following elementary criterion for a $`d`$-polytope. A nonempty collection of true facets containing both incident facets of every ridge on the collection is complete. Indeed every ridge belongs to exactly two facets, and facet adjacency through ridges is connected. These standard polytope facts follow by polarity in the affine hull after centering at an interior point. Ridges dualize to edges with two endpoints, and the graph of a polytope is connected by ascending a generic linear functional along edges to its unique maximum (the edge rays generate the tangent cone).

To obtain **all** ridges of each proposed facet, intersect it with the other proposed facets and retain dimension four. Recursively use the same prescription one dimension down, always intersecting with candidate siblings. Each retained intersection is a true facet of the face under consideration. A point has no facets, and a segment must have two distinct ends. In higher dimension require at least $`d+1`$ candidates and, after recursion, require every recorded ridge to occur exactly twice. Induction proves completeness at each successful return, independent of whether the siblings were initially complete. Previously certified lists can be reused. At the top, transfer the verified lists from representatives by permutations, checking agreement, then check the same ridge condition. This proves the enumeration without trusting a hull or triangulation routine.

**Volume recursion.** For a tuple $`T`$ and positive weights $`s=(a,b,c)`$, let $`T(s)`$ be the sum of the three scaled component faces. Take a basis $`D_T`$ of its direction space from the differences above, using the standard basis at the top. Compute $`V_T(s)`$, the dimension factorial times volume in these basis coordinates, with $`V=1`$ for points. Pick as apex the sum of arbitrary scaled component points $`p_i(T)`$, using zero in every component at the top. For a facet $`U`$ of $`T`$ use its own corresponding $`p_i(U)`$. The pyramid formula gives

```math
V_T(s)=\sum_{U\text{ facet of }T} V_U(s)
 \sum_{i=1}^3 s_i\,\big|\det_{D_T}\big(D_U, p_i(U)-p_i(T)\big)\big|.
```

Indeed one may cone a triangulation of each facet to the apex, allowing flat simplices. The determinant for the extra vector converts the normalized simplex volume from the facet frame to the parent frame. The three individual determinants have the same weak sign because a supporting functional of $`U`$ on $`T`$ maximizes separately on each component of $`U`$ and annihilates the facet directions. Thus the absolute value distributes for positive weights. To evaluate a determinant in the parent frame, restrict both matrices to any invertible coordinate minor of $`D_T`$ and divide determinants. Symmetry preserves the top contributions since the top apex is zero and the action is unimodular. Discard powers above two in any variable since the recursion only multiplies by linear forms.

The checker finds 1218 facets in 19 orbits. The contributions to $`[a^2 b^2 c^2] V_S`$ in certificate order, including orbit sizes, are

```math
(0,0,0,0,0,0,0,19440,17280,0,0,8640,0,17280,0,0,19440,6480,12960).
```

Their sum is 101520. Replacing each variable by the sum of two separate equation weights gives the mixed volume

```math
\frac{(2!)^3}{6!}\,101520=1128.
```

## 4. Excluding all proper face solutions

All coefficients are Laurent monomials on $`B`$. For each of the three supports, every two distinct coefficient columns are generically independent. For this and the later rational-function tests the verifier uses the same evaluation

```math
g=(2,3,5,7),\qquad h=(11,13,17),\qquad
 W=\begin{pmatrix}1&1&19\\1&1&23\\1&1&29\\31&37&41\end{pmatrix}.
```

All $`2\binom{12}{2}+\binom{18}{2}=285`$ two-column determinants are nonzero at this point. Thus if any component has size one or two, its pair of equations cannot vanish, since the vector of torus monomials has no zero entry.

It remains to check tuples with at least three indices per component. Every proper face is the intersection of facets containing it. Starting with the verified facets and closing under intersection with facets, discard tuples failing the size test, as intersections can only shrink sets. There are 192 surviving proper faces. Here is the full orbit table. The final column records the residue of an exact rational determinant modulo 1000003.

| $`T_P`$ | $`T_N`$ | $`T_Q`$ | Orbit | Dimension | $`m`$ | Matrix size | Residue |
|---|---|---|---:|---:|---:|---:|---:|
| 0,1,3,5,7,8 | 2,4,6 | 0,4,11 | 24 | 5 | 3 | 6 | 540089 |
| 0,4,8 | 1,2,3,5,6,7 | 6,13,17 | 24 | 5 | 3 | 6 | 707355 |
| 0,4,8 | 1,5,6 | 0,5,6,10,13,17 | 48 | 5 | 1 | 2 | 863612 |
| 0,4,8 | 1,5,6 | 0,5,10 | 48 | 4 | 1 | 1 | 397320 |
| 0,4,8 | 1,5,6 | 6,13,17 | 48 | 4 | 1 | 1 | 79406 |

The five types are three up to one more symmetry, as the referee noticed. Replacing $`g_i`$ by $`g_i^{-1}`$, $`h_j`$ by $`h_jc_j`$ and $`w_{ij}`$ by $`w_{ij}^{-1}`$ sends degree $`(a,b)`$ to $`(4-a,b)`$ up to a constant factor. It swaps rows 1 and 2 of the table, swaps rows 4 and 5, and fixes row 3. The proof does not use this.

**Four forced ratios.** Sort the components by increasing size, breaking ties by $`P,N,Q`$. Each of the first two has three terms. In increasing index order write their coefficient columns as $`A,B',C'`$ and exponents as $`e_0,e_1,e_2`$. The kernel of the two rows is spanned by
```math
(z_0,z_1,z_2)=(\det(B',C'),\det(C',A),\det(A,B')).
```
All entries are generically nonzero. Any common root must therefore satisfy $`x^{e_i-e_0}=z_i/z_0`$ for $`i=1,2`$. Concatenate these two pairs in order to get four exponents $`D_j`$ and four values $`q_j`$. Write $`Dv=\sum_j v_jD_j`$ and $`q^v=\prod_j q_j^{v_j}`$ for integral $`v`$. The $`q_j`$ are rational functions of the parameters. No assumption about saturation of the lattice of differences is needed.

**Final obstruction.** The second array of the certificate has a record
```math
[T,\ (b_a)_{0\le a<l},\ t,\ L,\ ((a_i,k_i,v_i))_i,\ \text{residue}]
```
per table row. Use $`m=1`$ for $`t=0`$ and $`m=3`$ otherwise. The remaining component has exponents $`f_i`$ and coefficients $`C_{ri}`$ in increasing index order with $`r=0,1`$. The checker verifies $`l\in\{1,2\}`$ and the following **integer vector identities** for every term:
```math
mt=DL,\qquad f_i=b_{a_i}+k_it+Dv_i,\qquad
 0\le a_i<l,\quad 0\le k_i<m.
```
Hence $`Z=x^t`$ must satisfy $`Z^m=q^L`$. Use the first $`l`$ equations of the remaining pair and multiply each by $`Z^h`$ for $`0\le h<m`$. These equations are linear in the $`lm`$ entries $`x^{b_a} Z^k`$, ordered by $`(a,k)`$ with $`k`$ fastest. In row $`(r,h)`$, term $`i`$ adds
```math
C_{ri}\,q^{v_i}(q^L)^{\lfloor(h+k_i)/m\rfloor}
 \qquad\text{to column }(a_i,(h+k_i)\bmod m).
```
This explains why possible cube roots must be retained. It also explains why dropping the second equation when $`l=1`$ is valid. Even the smaller subsystem is impossible if its matrix is nonsingular.

For example, in the first row of the table $`D`$ comes from $`N,Q`$. Here $`t=(1,0,1,1,0,0)`$, $`L=(-2,1,-1,-1)`$, and the two base monomials are $`x_{00},x_{01}`$. The six terms with indices $`0,1,3,5,7,8`$ reduce in order to
```math
x_{00},\quad x_{01},\quad x_{01}Z q_1,\quad
 x_{00}Z^2 q_1^2 q_2^{-1}q_3 q_4,\quad
 x_{00}Z q_1 q_3,\quad x_{01}Z q_1 q_4,
```
where $`q_1,\ldots,q_4`$ are numbered from 1. The other cases use the same rule.

After clearing denominators row by row, the checker computes each determinant by exact integer elimination and verifies nonvanishing over $`\mathbb Q`$ before comparing the residue. This calculation at one parameter point witnesses that the corresponding rational functions are nonzero in the function field of $`B`$. On their common domain of definition and nonvanishing, a torus solution would give a vector with all entries nonzero in the kernel of an invertible matrix. That contradiction excludes all five representatives. By the symmetry argument and finite intersection of opens it excludes every proper face generically. This use of specialization requires no lifting of isolated roots and makes no assertion that the displayed sample works simultaneously for every relabeling.

## 5. Generic fibers, simplicity and descent

For every parameter in the resulting nonempty open of $`B`$, the face test is independent of $`y`$. Bernstein's theorem gives 1128 torus roots with multiplicity for each interior target. In particular the map
```math
B\times(\mathbb C^*)^6\longrightarrow B\times\mathbb A^6,
 \qquad (b,x)\longmapsto(b,F_b(x))
```
is dominant. Both varieties are smooth irreducible of dimension 19. For clarity, the map has full differential on a dense open because the extension of function fields is algebraic and separable in characteristic zero. Indeed the pullbacks of the 19 target coordinates form a transcendence basis and their differentials form a basis over the source field, by differentiating separable minimal polynomials. The critical locus is therefore proper and the closure of its image has dimension at most 18. Off that closure every root has invertible differential in the six fiber coordinates, by the identity block on $`B`$. Thus all 1128 roots are simple on a nonempty open of the ordered target.

To pass to polynomial coefficients, use the coordinates $`g,h,u,v,y`$ with the single equality $`h_C\prod_i u_i=g_R\prod_j v_j`$, equivalent to the margin chart. The four lists may be permuted independently, preserving this relation. Require pairwise distinct entries within each list, an open dense condition (the equality only fixes one product). Intersect the successful open with all its translates by the four permutation groups. This still leaves a nonempty open in the irreducible ordered target. The map to the 19 coefficients sends each list to its elementary symmetric functions, with the stated nonzero scalar multipliers on the opposite edges. It covers the open where the three extreme coefficients $`A_{40},A_{03},A_{43}`$ are nonzero by polynomial factorization, and has finite fibers. The discarded closed subset has dimension at most 18, hence so does the closure of its image. Removing it gives the desired generic coefficient set. This proves simultaneous genericity even when only the opposite-edge assignments change.

On distinct lists the edge-coordinate changes are locally invertible on each ordering. Indeed the differential of a product of distinct linear factors detects each individual variation by evaluation at its own root. Scaling by the axis products is invertible once the axes are known, and the equality of the two corner coordinates simply restricts these local inverses to the same hypersurface. Equivalently, with $`g,h`$ fixed one may use the four $`u_i`$ and the first two $`v_j`$ as coordinates, recovering $`v_2`$ by the product. The margin chart for $`w`$ is an isomorphism before taking edge symmetric functions. Consequently the reduced simple roots are simple also for the twelve fixed-label coefficient equations.

Every solution determines its assignment uniquely, so the disjoint sum is
```math
4!\,3!\cdot1128=162432.
```
Allowing zero coordinates adds nothing. We have $`A_{40}=\prod_i g_i`$, $`A_{03}=\prod_j h_j`$ and $`A_{43}=\prod_i g_i\prod_j h_j\prod_{i,j}w_{ij}`$. These are nonzero for generic coefficients, so every complex solution of the coefficient equations already lies in the torus. This matches Definition 2.4 of the paper, where all energies are nonzero.

Distinct axis constants ensure exactly one representative of each relabeling orbit with the prescribed ordering. This proves the theorem. No positivity or reality restriction has been imposed.

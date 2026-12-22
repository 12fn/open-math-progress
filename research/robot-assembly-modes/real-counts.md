# All possible real counts on generic data

**Theorem 4.** Among real positive parameters satisfying the generic conclusions of [Theorem 1](proof.md), the possible numbers of real solutions are exactly
```math
0,2,4,\ldots,2^{n+1}-4.
```
One can realize every count by changing just one spoke length with the other data fixed. Each count occurs on a Euclidean open set in the full parameter space.

Open regions with 2, 4 and 6 real assemblies of one orientation were known for a related triangular robot, see [PRIOR_WORK.md](PRIOR_WORK.md).

Conjugation pairs the nonreal solutions, so only even counts occur. We prove attainability. Start with the open all-real region of Theorem 2. The idea is to increase $`r_n`$ until there are no real configurations. We show that a generic such line crosses only ordinary folds and only one at a time, as far as real solutions are concerned.

## 1. The critical locus

In Cartesian coordinates consider the polynomial map
```math
F:(C,X)\longmapsto (C,r,t),\qquad r_i=D(X_i-C_i),\quad t_i=D(X_i-X_{i+1})
```
between affine spaces of dimension $`m=4n`$. Write $`q=(C,r_1,\ldots,r_{n-1},t)`$, $`Q=q\circ F`$ where q also denotes the projection, so that the last output coordinate omitted from Q is $`r_n`$. Work over the complex numbers to find exceptional algebraic sets. Restrict to nonzero squared lengths and to t for which no choice of signed square roots sums to zero. The latter excludes a proper algebraic set by multiplying the linear expressions over all signs. In particular the nonzero edge vectors $`e_i=X_i-X_{i+1}`$ cannot all be parallel, because their sum is zero.

Write $`p_i=X_i-C_i`$, and let J rotate by 90 degrees. Apart from the common row factors 2 the Jacobian determinant of F is, up to sign,
```math
\Delta=\prod_i \alpha_i-\prod_i \beta_i,\qquad
\alpha_i=e_i^T Jp_i,\quad \beta_i=e_{i-1}^T Jp_i.           \tag{12}
```
Indeed the pin output fixes the pin differentials. In each moving plane take the basis $`(p_i/D(p_i),Jp_i)`$, of determinant one. The spoke rows select the first components and the remaining cyclic matrix has row entries $`\alpha_i,-\beta_{i+1}`$ at columns $`i,i+1`$.

On the critical set $`\Delta=0`$ the following exceptions have dimension at most $`m-2`$.

* Suppose at least one neighboring pair $`e_{i-1},e_i`$ is dependent. The X data are in a proper hypersurface union. For each such X there is still some independent pair by the exclusion of total parallelism. With X fixed the $`p_i`$ vary independently. At the independent pair one can make $`\alpha_i=0,\ \beta_i\ne0`$, keeping every other $`\beta_j\ne0`$. Thus (12) imposes another dimension drop on the pins. This reasoning also covers triangles, where total parallelism has already been excluded.
* For all pairs independent, each $`(\alpha_i,\beta_i)`$ is an invertible linear change of the coordinates of $`p_i`$ with X fixed. On (12) vanishing of any factor forces a factor of each product to vanish, giving codimension at least two.

On the remaining critical set Z all factors are nonzero, so (12) has nonzero differential, and the Jacobian of F has rank $`m-1`$ (the cyclic matrix has nullity one). Thus Z is a smooth open part of a reduced hypersurface.

A nonzero covector annihilating the image of the differential of F has components $`(u_i,\lambda_i,\mu_i)`$ on the pin coordinates, spoke squares and side squares, respectively. Its equations are
```math
u_i=2\lambda_i p_i,\qquad
\lambda_i p_i+\mu_i e_i-\mu_{i-1}e_{i-1}=0.                  \tag{13}
```
All $`\lambda_i\ne0`$. Indeed taking dot products with $`Jp_i`$ gives $`\mu_i\alpha_i=\mu_{i-1}\beta_i`$, so all $`\mu_i`$ are nonzero (or the whole covector would be zero). Independence of consecutive edges then forces the claim. In particular the image hyperplane determines the entire configuration for given pins, via $`X_i=C_i+u_i/(2\lambda_i)`$.

## 2. A generic line

Exclude from q-space the closures of the Q-images of the two small exceptional sets. On each irreducible component of Z, the map to q-space has equal source and target dimensions. If nondominant, exclude its image closure. Otherwise exclude a further proper closed subset so that the fibers there are finite and the differential restricted to Z is an isomorphism at each point of the fiber. This follows from separability in characteristic zero, as in §3 of the main proof (equivalently, the generic differential has full rank, and the rank-drop locus has smaller dimension). Smooth hypersurface charts are open subsets of affine varieties and there are only finitely many components.

For each such dominant component take the closure of its F-image. This is an irreducible hypersurface, since projection to q is dominant. Exclude the projections to q-space of the singular loci of these **reduced** hypersurfaces and of intersections of distinct hypersurfaces, always taking closures. Each has dimension at most $`m-2`$ in characteristic zero. At a remaining critical value there is a unique tangent hyperplane to this union. The differential of F on Z has rank $`m-1`$ and its image is contained in this tangent space, so the image of the full differential of F is exactly that hyperplane. Two critical preimages over the same value would therefore have identical projective covectors (13), forcing the same X. This proves uniqueness.

At a remaining real critical point Q is a submersion, and its one-dimensional kernel is transverse to Z by the isomorphism on Z. Use local real analytic coordinates $`(q,w)`$ in the source. In these coordinates $`F=(q,f(q,w))`$. Up to an analytic unit, $`\partial f/\partial w`$ is the Jacobian determinant (12). Transversality and the nonzero differential of (12) imply $`\partial^2 f/\partial w^2\ne0`$ there. Along the line of fixed q the critical point is an ordinary strict extremum, changing the count by two.

## 3. Completing the path

Choose a positive all-real parameter in the open set of Theorem 2 with q outside all the excluded sets. Also choose it in the Zariski open of Theorem 1, so the fixed-q line lies in that open except at finitely many values. This is possible by density. Only finitely many critical points occur on this line with positive lengths. For bounded closed intervals of positive $`r_n`$ the real preimages are compact because each X is confined to its real spoke circle with bounded radius. Thus regular counts are locally constant by the implicit function theorem and compactness, and at a critical value only the unique real fold, if present, changes them. No points can disappear at infinity. For
```math
\sqrt{r_n}>|C_n-C_1|+\sqrt{r_1}+\sqrt{t_n}
```
there are no real solutions by the triangle inequality. Starting at the maximum and ending at zero with steps of size two visits every even value on an open interval. Each interval contains points of the generic open. At those points the simple solutions persist and the conjugate nonreal pairs remain nonreal locally. This proves the theorem.

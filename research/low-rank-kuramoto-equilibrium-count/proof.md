# Counting complex Kuramoto equilibria by rank

This is the first proof of the formula in [README.md](README.md). The second is [intersection.md](intersection.md).

## Theorem

Let $`n\ge2`$ and let $`r\ge 0`$ be an integer. Take a generic pair consisting of a complex symmetric $`n\times n`$ matrix of rank at most $`r`$ and a frequency vector of sum zero. Modulo common rotation, the complex equilibrium scheme is finite and reduced, of cardinality

```math
\boxed{\displaystyle
C(n,r)=\sum_{p=1}^{n-1}\binom np\,D_r(p,n-p),
\qquad D_r(p,q)=\sum_{j=0}^{r-1}\binom{p-1}{j}\binom{q-1}{j}.}
\tag{1}
```

Binomials with nonnegative upper argument vanish outside their usual range. Generic means on a nonempty Zariski open subset. The same result holds for generic real input data with the solutions still counted over $`\mathbb C`$. For a single oscillator the quotient consists of one point, including at rank zero. For $`n\ge2`$, rank zero gives the empty generic fiber, as in (1). In the proof assume $`1\le r\le n`$. Larger bounds are equivalent to $`r=n`$, both for the data and in (1).

The proof counts simple branches in a large-frequency limit. Each ordered bipartition into sets of sizes $`p,q`$ contributes exactly $`D_r(p,q)`$ branches. A separate [intersection calculation](intersection.md) describes the boundary scheme and gives another formula for the losses.

The large-frequency degeneration was used earlier, for generic coefficients, by T. Chen ([arXiv:1903.04492](https://arxiv.org/abs/1903.04492)). Low-rank coupling is not generic in that sense, so §2 proves directly that no solution escapes to another limit. The number $`D_r(p,q)`$ for a single bipartition also follows from a published theorem in algebraic statistics, see [PRIOR_WORK.md](PRIOR_WORK.md).

## 1. Equations and data

Use the scaling $`b_i=2\mathrm i n\omega_i`$ from [Coss, Hauenstein, Hong and Molzahn, equation (5)](https://arxiv.org/pdf/1705.06568v2#page=3). With $`z_i\in\mathbb C^*`$ the equations are

```math
F_i(z)=\sum_j K_{ij}(z_i/z_j-z_j/z_i)=b_i,\qquad
b\in W=\{b:\textstyle\sum_i b_i=0\}.
\tag{2}
```

Indeed the complex circle $`c_i^2+s_i^2=1`$ has coordinate $`z_i=c_i+\mathrm i s_i`$ with inverse $`c_i-\mathrm i s_i`$ in its coordinate ring. The complexified common rotation acts freely by scalar multiplication. Fixing any one coordinate to 1 gives its geometric quotient, a torus of dimension $`n-1`$. Symmetry makes the sum of the left sides identically zero, so we may drop any one equation. All simplicity assertions use the square system on this quotient.

Section 4.2 of [the same paper](https://arxiv.org/pdf/1705.06568v2#page=19) speaks of the rank of the symmetric coupling matrix. It does not mention the diagonal, and we take the rank of the full matrix, as in its rank-one model $`kk^t`$. The diagonal cancels from (2).

Write $`R_r`$ for the variety of such matrices of rank at most $`r`$. It is irreducible since every such matrix is $`VV^t`$ for some complex $`n\times r`$ matrix $`V`$, by congruence diagonalization and taking square roots. The exact rank $`r`$ locus is dense open. The convention for generic off-diagonal data admitting **some** diagonal completion of rank at most $`r`$ is equivalent, as justified in §5. Prescribing zero diagonal before taking rank would be a different parameter space.

We initially work with real $`K=VV^t`$, with $`V`$ real and every square minor of $`K`$ of order at most $`r`$ nonzero. This is a nonempty open condition on the real factors. For example take $`V_{ia}=i^{a-1}`$ for $`1\le i\le n,\ 1\le a\le r`$. For any fixed increasing list of $`k`$ exponents, the evaluation determinant at $`k`$ increasing positive inputs is nonzero. A nonzero polynomial with at most $`k`$ monomials has at most $`k-1`$ distinct positive zeros, by dividing out its lowest power and applying Rolle's theorem to the derivative inductively. Hence the determinant has constant sign on the connected set of increasing positive inputs. Cauchy–Binet then writes each minor of $`K`$ in increasing row and column order as a sum of strictly positive products. In particular every rectangular submatrix has rank the minimum of its two sizes and $`r`$, and any $`r`$ rows of $`V`$ are independent.

Fix an index $`h`$ and real $`a\in W`$ with $`a_i>0`$ for all $`i\ne h`$. Every nonempty proper subsum of $`a`$ is nonzero. Set $`b=a/\varepsilon`$, where $`\varepsilon`$ tends to zero through nonzero complex values.

## 2. All limiting solutions lie on full bipartitions

Use homogeneous coordinates $`([x],[y])=([z],[z^{-1}])`$ in $`\mathbb P^{n-1}\times\mathbb P^{n-1}`$, with inversion coordinatewise. Write
```math
x_i y_i=t=\varepsilon s,\qquad
x_i(Ky)_i-y_i(Kx)_i=a_i s.                    \tag{3}
```
For representatives $`x,y`$, the scalars $`t,s`$ rescale by the product of the two scalings. For $`\varepsilon s\ne0`$ these equations are precisely (2) in these coordinates.

Consider any sequence of solutions with $`\varepsilon\to0`$. Normalize both representatives to norm one and pass to a converging subsequence. By (3), $`s`$ is bounded and also converges after further extraction. Thus $`t\to0`$. The limiting supports $`S=\mathrm{supp}x^0`$ and $`T=\mathrm{supp}y^0`$ are disjoint and nonempty.

**Claim.** The limit of $`s`$ is nonzero.

Suppose it were zero. On $`S,T`$, the limiting equations read
```math
K_{S,T}y_T^0=0,\qquad K_{S,T}^t x_S^0=0.
```
Both vectors have full support in their indicated sets. The block rank property forces $`|S|,|T|\ge r+1`$. Put $`u=V^t x,\ v=V^t y`$, and write $`V_i`$ for row $`i`$. For $`i\in S`$, $`x_i`$ is bounded away from zero, $`y_i=O(|\varepsilon s|)`$ and
```math
x_i V_i v = a_i s+y_i V_i u=O(|s|).
```
Since $`V_S`$ has column rank $`r`$, $`v=O(|s|)`$. Interchanging the roles on $`T`$ yields $`u=O(|s|)`$. Now $`V_S^t x_S=u-V_{S^c}^t x_{S^c}=o(1)`$. Therefore
```math
s\sum_{i\in S}a_i=(V_S^t x_S)^t v-(V_S^t y_S)^t u=o(|s|).
```
Division by $`s\ne0`$ along the sequence contradicts the subsum condition. This proves the claim, even if there were indices outside both supports.

Since each $`a_i\ne0`$, (3) now precludes an index outside $`S\cup T`$. Thus **every** limit belongs to an ordered bipartition $`(S,T)`$ of the full index set.

## 3. The equations on one bipartition

First suppose $`h\in S`$. Because $`x_h`$ and $`s`$ are nonzero at the limit, rescale uniquely to $`x_h=s=1`$. Explicitly, replace $`x`$ by $`x/x_h`$ and $`y`$ by $`x_h y/s`$. Locally solve the product equations by setting $`y_i=\varepsilon/x_i`$ for $`i\in S`$ and $`x_j=\varepsilon/y_j`$ for $`j\in T`$. The remaining variables are $`x_i`$ for $`i\in S\setminus\{h\}`$ and $`y_j`$ for $`j\in T`$, all nonzero. They are coordinates on the quotient for $`\varepsilon\ne0`$, via $`z=x,\ z_h=1,\ y_i=\varepsilon/z_i`$ for all $`i`$. In these coordinates the last group of (3) is (2) multiplied by the unit $`\varepsilon`$.

Put $`p=|S|,\ q=|T|`$, and define affine forms in the $`p-1`$ free $`x`$-coordinates by
```math
L_j(x)=\sum_{i\in S} K_{ij} x_i,\quad j\in T,\qquad x_h=1.
```
At $`\varepsilon=0`$, the equations for $`j\in T`$ are $`-y_j L_j(x)=a_j`$. Thus $`L_j\ne0`$, and we can eliminate $`y_j=-a_j/L_j`$. For $`i\in S\setminus\{h\}`$, the equations reduce to
```math
\frac{a_i}{x_i}+\sum_{j\in T}\frac{a_j K_{ij}}{L_j(x)}=0.              \tag{4}
```
The omitted equation for $`h`$ follows from the sum. If $`h\in T`$, first exchange $`x,y`$ and replace $`a`$ by $`-a`$ in (3), keeping $`s`$ fixed. This is an isomorphism of the original system with the sign-reversed one. Now $`h`$ belongs to the first set. The common sign change in (4) has no effect after multiplying all its rows by $`-1`$, so the same positive weights can be used. We will obtain a count symmetric in $`p,q`$.

Use the list of forms $`\ell`$ consisting of the free coordinates and the $`L_j`$, with respective weights $`c_\ell=a_i,a_j>0`$. Denote their real linear parts by column vectors $`g_\ell`$. Equation (4) is $`\sum c_\ell g_\ell/\ell(x)=0`$. At any complex solution, taking imaginary parts and pairing with $`v=\mathrm{Im}x`$ gives
```math
0=-\sum_\ell c_\ell\frac{(g_\ell^t v)^2}{|\ell(x)|^2}.
```
The coordinate forms imply $`v=0`$. Hence all solutions are real. On each chamber, meaning a connected component of the real complement of the hyperplanes, the equations are criticality of
```math
\Phi(x)=\sum_\ell c_\ell\log|\ell(x)|.
```
The chamber is convex, being specified by strict signs. The Hessian $`-\sum c_\ell g_\ell g_\ell^t/\ell(x)^2`$ is negative definite. A bounded chamber has a unique critical point, since the function tends to minus infinity at the boundary and is strictly concave. In an unbounded chamber there is a nonzero ray direction along which all signed forms are nondecreasing. Indeed normalize differences from a fixed interior point to a sequence tending to infinity and take a limit of directions. At least one signed form strictly increases along the ray because the gradients span. The directional derivative is then positive everywhere in the chamber, excluding any critical point. For $`p=1`$ the affine space is a point and all the $`L_j`$ are nonzero constants. This gives one simple solution.

All resulting limiting zeros are simple. The eliminated $`y`$ block has invertible diagonal derivative $`-L_j`$, and after elimination the other rows are (4) multiplied by nonzero factors $`-x_i`$. Their derivative at the zero is an invertible diagonal times the Hessian. This proves invertibility for the full local system by block elimination.

The holomorphic implicit function theorem gives one simple branch through each limiting zero, for all sufficiently small $`\varepsilon`$. For nonzero $`\varepsilon`$ each branch lies in the torus by the product equations. Distinct limits have disjoint neighborhoods in the product of projective spaces, since $`s`$ is determined by (3). There are only finitely many chambers and partitions. Any additional zeros for arbitrarily small nonzero $`\varepsilon`$ would give a sequence with a limit of the kind just analyzed, contrary to local uniqueness. This also rules out positive-dimensional fibers there.

## 4. Counting the bounded chambers

We give the combinatorial argument to include the degeneracies caused by low rank. Formula (5) is the bounded-region theorem of Zaslavsky (1975) in Whitney's subset form, and the count of critical points in §3 is the real case of Varchenko's theorem (1995). For a finite list of affine hyperplanes in $`\mathbb R^d`$ whose normals span, the bounded count is
```math
(-1)^d\sum_{I:\ \bigcap_{i\in I} H_i\ne\varnothing} (-1)^{|I|}.       \tag{5}
```
The empty intersection of constraints means the whole space. Empty hyperplanes from nonzero constant forms may be discarded. Repetitions can be consolidated by inclusion-exclusion.

Here is a proof. Start with $`d`$ independent normals, so the arrangement is affine-equivalent to the coordinate arrangement. Its bounded count and (5) are zero for $`d>0`$, and one for $`d=0`$. Add distinct hyperplanes one at a time. When adding $`H`$, the signed sum increases by the corresponding signed sum in dimension $`d-1`$ for the previous arrangement restricted to $`H`$, by separating subsets containing $`H`$. The restricted normals span the dual of the direction space of $`H`$, by restriction of the old spanning list.

The bounded count obeys the same recursion. The old chambers cut by $`H`$ correspond bijectively to chambers of the restriction, by intersecting their sign conditions with $`H`$. A cut bounded chamber gives two bounded pieces. If its section is unbounded, both pieces of the original chamber are unbounded, since they have the section in their closures. For an unbounded chamber with bounded section, consider the cone of directions on which all its signed affine forms have nonnegative slope. This is a convex cone containing no line, by spanning. It has a nonzero element by the sequence argument in §3. None of its nonzero directions are parallel to $`H`$, since from a point of the section this would give an unbounded ray there. They must all point strictly to the same side of $`H`$, since otherwise a positive combination would be parallel and nonzero. Thus exactly one piece is unbounded, using the same sequence argument on the other piece. The net increase is one per bounded section. Induction on dimension proves (5).

Apply (5) with $`d=p-1`$, first taking $`p\ge2`$. Select $`k`$ of the $`q`$ forms $`L_j`$ and $`b`$ coordinate forms. Put $`m=\min(k,r)`$. After setting the chosen coordinates to zero, the chosen $`L_j`$ have homogeneous rank $`\min(m,p-b)`$ and rank $`\min(m,p-b-1)`$ after also deleting column $`h`$ of their coefficient matrix. These are precisely the rectangular rank conditions from §1. Hence a simultaneous zero with $`x_h=1`$ exists exactly when $`b\le p-1-m`$. For $`m=0`$ the alternating sum over $`b`$ vanishes. For $`m\ge1`$ it is
```math
\sum_{b=0}^{p-1-m}(-1)^b\binom{p-1}{b}
=(-1)^{p-1-m}\binom{p-2}{m-1}
```
by Pascal's identity, also zero when $`m\ge p`$. Including $`(-1)^{p-1+k}`$ and the choices of forms gives
```math
\sum_{k=1}^{r-1}\binom qk\binom{p-2}{k-1}
+\binom{q-1}{r-1}\binom{p-2}{r-1}.
```
Indeed the tail uses $`\sum_{k=r}^q(-1)^{k-r}\binom qk=\binom{q-1}{r-1}`$. Expand $`\binom qk=\binom{q-1}k+\binom{q-1}{k-1}`$ and collect coefficients of $`\binom{q-1}j`$. This gives exactly $`D_r(p,q)`$ of (1), valid also for $`p=1`$ by §3. Its symmetry justifies using either orientation. Summing over all choices of $`S`$ gives (1) for the parameters constructed in §§1–3.

## 5. Genericity and diagonal completions

For any fixed integer $`M`$, the parameters where (2) has exactly $`M`$ distinct torus solutions, all simple, form a constructible set. Indeed, existence of at least $`k`$ distinct solutions is a projection of a locally closed set of parameters and $`k`$ solutions on the quotient torus. Existence of a solution with singular Jacobian is another such projection. Apply Chevalley's constructibility theorem, then take Boolean combinations for $`k=M,M+1`$ and exclude the singular locus.

Take $`M`$ to be (1). For each real factor $`V`$ and vector $`a`$ in the indicated nonempty real open sets, the good set contains $`(VV^t,\lambda a)`$ for all sufficiently large $`|\lambda|`$. Its Zariski closure contains the whole line in the second coordinate for each such pair, since any polynomial vanishing on that tail vanishes on the line. The real open sets of factors and directions are Zariski dense in their complex spaces, by the polynomial identity principle. The Gram parametrization is surjective over $`\mathbb C`$, so this closure is all of $`R_r\times W`$. A dense constructible subset of an irreducible variety contains a nonempty open subset, by writing it as a finite union of locally closed pieces. This proves the generic assertion, including reducedness, without assuming that root counts persist under a specialization. Real coupling matrices and real physical frequencies are also Zariski dense by the same parametrization and the invertible frequency scaling. The argument works within any real signature of rank $`r`$ using the dominant complex parametrization $`V J V^t`$ with diagonal signature matrix $`J`$.

For the completion convention, project $`R_r`$ onto the off-diagonal entries and take the irreducible closure of the image. The good set upstairs has dense constructible image in the product of this closure with $`W`$, so it contains a relative dense open set there. The equations depend only on this projection. Thus any admissible completion above such a pair gives the same count. If one insists on **minimum** completion rank exactly $`r`$, the following qualification applies. If the image closures for $`r-1`$ and $`r`$ differ, a generic point for $`r`$ avoids the smaller closure. If they coincide, the generic point is already completable at lower rank, so minimum rank exactly $`r`$ does not describe that generic stratum.

## 6. Consequences and comparison to numerical work

For $`r=1`$ every ordered bipartition contributes one, giving $`2^n-2`$, as in [Corollary 4.4](https://arxiv.org/pdf/1705.06568v2#page=19). With the sum in $`j`$ unrestricted, Vandermonde's identity gives $`\binom{n-2}{p-1}`$ for each partition, then
```math
B(n)=\sum_{p=1}^{n-1}\binom np\binom{n-2}{p-1}=\binom{2n-2}{n-1}.
```
The increment from rank $`r`$ to $`r+1`$ is
```math
\sum_{p=1}^{n-1}\binom np\binom{p-1}r\binom{n-p-1}r,               \tag{6}
```
positive exactly for $`n\ge2r+2`$. Thus $`C(n,r)=B(n)`$ through $`2r+1`$. The deficit for any larger $`n`$ is the sum over ordered partitions of the terms with $`j\ge r`$ omitted from (1). For the first three such sizes it is
```math
\begin{aligned}
B(2r+2)-C(2r+2,r)&=\binom{2r+2}{r+1},\\
B(2r+3)-C(2r+3,r)&=2(r+1)\binom{2r+3}{r+1},\\
B(2r+4)-C(2r+4,r)&=2\binom{r+2}{2}\binom{2r+4}{r+1}
+\big((r+1)^2+1\big)\binom{2r+4}{r+2}.
\end{aligned}
```
Indeed $`p,q\ge r+1`$ are necessary. Only $`j=r`$ contributes except at $`p=q=r+2`$ in the third line, where $`j=r+1`$ adds one per partition. The equality through $`2r+1`$ and the size of the first drop were observed by Coss et al. in their computed table. The first drop also has local intersection multiplicity one at each boundary point, as proved in [the boundary calculation](intersection.md).

For fixed $`r\ge1`$, the count has the form $`2^n P_r(n)+Q_r(n)`$, with rational polynomials of degrees $`2r-2`$ and at most $`r-1`$, respectively. In fact it equals
```math
\sum_{j=0}^{r-1}[X^jY^j]\,
\frac{(2+X+Y)^n-(1+X)^n-(1+Y)^n}{(1+X)(1+Y)}.
```
Expanding the numerator by the binomial theorem gives (1). In the first term, after factoring out $`2^n`$, a numerator monomial $`X^aY^b`$ contributes a polynomial of degree $`a+b`$ with leading coefficient $`1/(2^{a+b}a!b!)`$. The top degree occurs only at $`a=b=j=r-1`$, while each subtracted term has degree at most $`r-1`$. In particular
```math
C(n,r)\sim\frac{2^n n^{2r-2}}{4^{r-1}((r-1)!)^2}
\quad(n\to\infty,\ r\text{ fixed}).
```

Two of the 45 numerically computed entries in [Table 2](https://arxiv.org/pdf/1705.06568v2#page=20) of Coss et al. differ slightly from (1). The third deficit above at $`r=2`$ gives $`3432-2\cdot 6\cdot56-10\cdot70=2060`$, four above 2056. The second deficit at $`r=3`$ gives $`12870-8\cdot126=11862`$, two above 11860. The [integer certificates](CERTIFICATES.md) already show that the larger values are needed, using only the existence and simplicity argument of §3. The proof assumes nothing about where the differences come from.

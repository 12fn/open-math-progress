# Mixed volume of the difference-coordinate equilibrium system

## Statement and convention

Arustamyan, Cox, Lundberg, Perry and Rosen, [arXiv:2106.11416v1, §3.2, p. 10](https://arxiv.org/pdf/2106.11416#page=10), Conjecture 1, first sentence (math typeset here)

> The sequence of polynomial systems defined by (11) has mixed volume $\widetilde{MV}_n = (9n^2+n+2)2^{n-1}$.

**Theorem.** This holds for every integer $n\ge1$. The supports are the formal ones in (11), or equivalently those for generic physical parameters. Mixed volume means the coefficient of $t_1\cdots t_d$ in the ordinary coordinate volume of $\sum t_k P_k$, with $d=3n$. This is the BKK normalization. The paper also proposes the consequence $N(n)\le\widetilde{MV}_n+1$. We give the slightly stronger bound without the 1 below.

Relabel the pivot (index 1 in the paper) as $n$. Write each equation with all terms on the left. The complete list of monomials is
```math
\begin{array}{ll}
1,a_n,\ (a_i w_i^3)_{i=1}^n &1,b_n,\ (b_i w_i^3)_{i=1}^n\\
1,a_i^2w_i^2,b_i^2w_i^2 & (1\le i\le n)\\
1,a_n,a_i\quad\text{and}\quad 1,b_n,b_i &(i<n).
\end{array}
```
Each row of the system gives the convex hull of its exponent vectors. Specializing parameters to zero out some terms can shrink those hulls. No genericity of the physical coefficients as *independent* coefficients is assumed.

## I. Direct computation by lifting

The idea is to put the cubic force terms high above the other terms. Then a distance row that contributes to a force minimum usually ties its two nonconstant monomials. Two such ties already fix the planar slope. The exception, where a single pair of difference coordinates becomes large, contributes a different determinant.

| Type | Number of cells | Weight per cell before restoring the factors of 2 |
|---|---:|---:|
| All force terms with a cube above zero | $1$ | $1$ |
| One ordinary active index | $n$ | $3$ |
| Two large coordinates at one index | $n$ | $2$ |
| Two active indices | $\binom n2$ | $9$ |

### Counting rule

Here is the counting rule, including why no genericity of the chosen heights is needed. Assign heights to the exponents in each row. At a vector $u\in\mathbb R^d$ select in each row those exponents $p$ minimizing height plus $p\cdot u$. Suppose that whenever every row has a tie, there are exactly two minimizers in each row and the matrix of their differences has nonzero determinant. Then the mixed volume is the sum of the absolute determinants over those $u$.

Indeed, for positive $t_k$, take the sum of the lifted convex hulls with these scale factors. The projections of its lower faces are the sums of the scaled convex hulls of the selected exponents, by additivity of minimization. They cover the sum downstairs. To see this, take the lowest point over each base point. In a half-space description of the lifted polytope (including equalities as pairs), some tight inequality forbids moving vertically downward, hence has inward normal proportional to $(u,1)$. Overlaps of distinct full-dimensional lower pieces have zero volume, since the lower height is single-valued and affine there with distinct slopes. The family of face tuples is finite and independent of the positive scales. A tuple giving a full-dimensional cell determines its slope uniquely, as the differences within its rows span the base space. Dimension is independent of the scales by the same span criterion. In the volume sum, a singleton in row $k$ makes that summand independent of $t_k$ by translation. When every row ties, the cell is a parallelepiped with volume $|\det|\prod t_k$. This proves the rule, for instance by taking successive differences between 1 and 2 in all scale variables (on a homogeneous degree-$`d`$ volume polynomial only the requested monomial survives). Equivalently one can take differences at 0 and 1 by continuity. This argument only uses the elementary polytope volume polynomial property, which also follows by triangulating each sum by pulling vertices in fixed order. Its face lattice is independent of positive scales by the same face-sum rule for all directions, each vertex is linear in the scales, and simplex determinant signs are constant.

Divide each distance triangle by 2. This removes a factor $2^n$ by scaling the volume variables. We give **all** the lifted linear forms for this smaller computation. Write $A_i,B_i,W_i$ for the components of $u$, $X=A_n$, $Y=B_n$. Take
```math
h_i=i,\quad L=n,\quad c_i=4ni,\quad C=c_n,\quad T=10(C+L).
```
Only $`0<h_1<\cdots<h_n\le L`$, $`L<c_1`$, gaps $c_{i+1}-c_i>L$, $c_n\le C$ and $T>2C+3L$ are needed. The number $c_n$ is used only for bounds. Require a minimum attained at least twice in each of
```math
\begin{aligned}
&(c_i,X,A_i),\quad (c_i,Y,B_i) &&(i<n),\\
&(0,A_i+W_i,B_i+h_i+W_i) &&(i\le n),\\
&(0,X,F_1,\ldots,F_n),\quad (0,Y,G_1,\ldots,G_n),\\
&F_i=T+A_i+3W_i,\qquad G_i=T+2h_i+B_i+3W_i.
\end{aligned}\qquad\text{(1)}
```

### Restrictions on ties

For $`i<n`$, $A_i=\min(X,c_i)$ if $X\ne c_i$, and $A_i\ge c_i$ otherwise. The same holds for $B,Y$. Call an index active if $F_i\le0$ or $G_i\le0$. An inactive index must have $W_i=-\min(A_i,B_i+h_i)$ **unless** $A_i=B_i+h_i$ (in that event $W_i$ could be smaller).

If $A_i,B_i$ are not both greater than $C$, put $m=\min(A_i,B_i+h_i)\le C+L$. At $W_i=-m$ both force costs are at least $T-2m>0$. A distance tie requires $W_i\le-m$. Thus an active index of this kind must satisfy
```math
A_i=B_i+h_i,\quad A_i+W_i<0,\quad G_i=F_i+h_i.\qquad\text{(2)}
```

We record a geometry fact even for indices with no activity. If $A_i=B_i+h_i$ and $A_j=B_j+h_j$ with $`i<j`$, then
```math
Y=c_i-h_i,\qquad X=c_i-h_i+h_j.\qquad\text{(3)}
```
In fact $`i<n`$, and at least one of $X,Y$ is $\le c_i$, since otherwise $A_i=B_i=c_i$. If $X\ge c_j$ then $Y\le c_i$, $B_j=Y$ and $A_j\ge c_j>Y+h_j$, impossible. Likewise $Y\ge c_j$ would give $X\le c_i$, $A_j=X$ and $B_j\ge c_j$, impossible. Hence $X=Y+h_j$. Now $Y\ge c_i$ would give $X>c_i$, $A_i=c_i\le B_i$, impossible. So $B_i=Y$ and $`A_i=Y+h_i<X`$, forcing $X>c_i$ and $A_i=c_i$. This proves (3). There is no third such index. Indeed $c_i-h_i$ strictly increases with $i$, and $h_j$ strictly increases with $j$, so (3) determines the ordered pair.

### Complete list of lower mixed cells

We give the weights for the divided triangles. In each case below all comparisons outside the indicated ties are strict.

* **Large coordinates at $`i`$.** Suppose $`A_i,B_i>C`$. If $`i<n`$ then $X=Y=c_i$, while if $i=n$ both $X,Y>C$. For every other $k$, $A_k=B_k$ is fixed by copying the pivot or the constant, and is at most $C$. So $W_k=-A_k$, and those force costs are positive. Hence $F_i=G_i=0$. This gives $A_i=B_i+2h_i$, $W_i=-B_i-h_i$ and $B_i=(T-h_i)/2>C$. Conversely these values give a tie in every row, also when $i=n$ where $X=A_i,Y=B_i$. The difference rows use $X=c_i,Y=c_i$ at a nonpivot exceptional index, leaving $A_i,B_i$ free. Eliminating unit pivots elsewhere, the three remaining equations are $B_i+h_i+W_i=0$, $F_i=G_i=0$, in $A_i,B_i,W_i$. Their absolute determinant is **2**.

For the remaining cases no index has both coordinates above $C$, so (2) applies to every active index.

* **No active index.** Both bare terms must tie their constants, so $`X=Y=0`$. All $`A_i=B_i=W_i=0`$ are then forced and work. Unit pivots throughout give **1**.
* **One active index $`i`$.** If $`Y<0`$ then $B_i=Y$ and $A_i=Y+h_i$, whence $X>Y$ by the difference rule. The second force requires $G_i=Y$ but then $`F_i<Y<\min(0,X)`$, impossible. Thus $Y\ge0$ and $A_i=B_i+h_i>0$ forces $X>0$. Now $F_i=0$ and $G_i=h_i>0$, giving $Y=0$. Thus $B_i=0$, $`X=A_i=h_i<c_1`$. All $A_k=X,B_k=0$. For $k\ne i$ the distance minimum fixes $W_k=-\min(X,h_k)$ and both force costs are positive. At $i$ take $W_i=-(T+h_i)/3$, satisfying (2). This works for every $i$. After copying and eliminating the other $W_k$, the rows $Y=0$, $X-Y=h_i$, $F_i=0$ give **3**.
* **Two active indices $`i<j`$.** Equation (3) applies. Both $X,Y$ are positive, $Y$ is just below $c_i$ and $X$ just above it, each within $L$, so neither hits a nonpivot constant. All coordinates are fixed by copying, including $A_i=c_i$, $B_i=Y$, $A_j=X$, $B_j=Y$. For $k\ne i,j$ the equality in (2) is excluded by the geometry fact, so the distance tie fixes $W_k$ and force costs are positive. In the second force at least one of $G_i,G_j$ is nonpositive, hence the first force must tie below zero. Thus $`F_i=F_j<0`$, implying $`G_i<G_j`$ and $G_i=0$. Take $W_k=(-h_i-T-A_k)/3$ for $k=i,j$. These satisfy the strict inequalities in (2), since $A_k\le C$, and give precisely the required ties. The two distance comparisons reduce to $c_i-Y=h_i$, $X-Y=h_j$, of absolute determinant 1. The force ties $F_i-F_j=0,G_i=0$ in $W_i,W_j$ have rows $(3,-3)$ and $(3,0)$, giving **9**.

Here eliminating unit pivots means solving rows with coefficient $\pm1$ and substituting, which preserves the absolute determinant. In particular all the listed matrices are nonsingular. The geometry fact excludes any larger active set. Restoring the factor gives
```math
\widetilde{MV}_n=2^n\left(1+2n+3n+9\binom n2\right)
=(9n^2+n+2)2^{n-1}.
```
This proves the theorem independently of any polynomial root count. The [formal proof](lean/Statement.lean) implements this computation using the polarization definition. It computes determinants by counting phases. For a nonsingular integer difference matrix $M$, the kernel on $(\mathbb R/\mathbb Z)^d$ is $M^{-1}\mathbb Z^d/\mathbb Z^d$, isomorphic via $M$ to $\mathbb Z^d/M\mathbb Z^d$, of size $|\det M|$. A singular matrix would give an infinite kernel by projecting a real null line. [The mapping note](lean/faithfulness.md) details the formalization.

## II. Independent computation in projective space

Here we compute the generic torus root count over $\mathbb C$ with **independent** coefficients at the displayed supports. By [Bernshtein's theorem](https://doi.org/10.1007/BF01075595) it equals the mixed volume with the above normalization. This argument does not use the lifting.

Solving the difference rows gives $a_i=A_i(x,1)$, $b_i=B_i(y,1)$ for linear forms $A_i=p_ix+q_i z$, $B_i=s_i y+t_i z$ in homogeneous coordinates, with $A_n=x$, $B_n=y$. Here letters from part I are reused locally. Put $r_i=1/w_i$. After dividing the distance equations by their constant coefficients they become, upon homogenization,
```math
r_i^2=Q_i=u_i A_i^2+v_i B_i^2.
```
All $u_i,v_i$ are independent nonzero parameters. In $\mathbb P^{n+2}$ with coordinates $[x:y:z:r_1:\cdots:r_n]$, these equations define a surface finite over the plane. There is no point with $x=y=z=0$, and on each base chart the successive monic quadratics give a free module of rank $2^n$. Each $Q_i$ cuts out a pair of different lines through the center $A_i=B_i=0$. Generically their $2n$ directions are all different and no three lines concur. Indeed their slopes are independently selectable opposite pairs of nonzero finite slopes, and except for the fixed pivot the centers can be chosen freely, successively avoiding all previous lines and avoiding passage of either new line through a previous crossing. These are open conditions.

Write $D=\prod r_k^3$, $D_i=\prod_{k\ne i}r_k^3$. The remaining homogeneous equations, of degree $3n+1$, are the components of
```math
H=D\begin{pmatrix}a x+b z\\ c y+d z\end{pmatrix}
+z^3\sum_i D_i\begin{pmatrix}e_i A_i\\ f_i B_i\end{pmatrix}=0.
```
Here the letters $a,b,c,d,e_i,f_i$ denote independent force coefficients. On $z=1$, with all $r_i\ne 0$, the equations solve uniquely for $b,d$ once a surface point and the other coefficients are given. The incidence set therefore has dimension at most the dimension of the force parameter space, and strictly smaller on the preimage of the finitely many lines $A_i=0$ or $B_i=0$ (by finiteness of projection). By the fiber dimension theorem generic force coefficients give at most finitely many points there on the open surface and none on those lines. This reasoning holds over the field of generic difference and distance coefficients, or by adding their parameters throughout. Elimination and inversion on this open set are scheme isomorphisms, so multiplicities agree with those in the torus.

We account for the rest. Local lengths can be computed in completed local rings. Nonzero square roots each give two choices and eliminate by the formal implicit function theorem. The following independence requirements are finitely many nonzero polynomial conditions on the force coefficients, and may be imposed together.

1. On $z=1$ with just $r_i=0$, the only possible base point is the center of $i$. Each lift has local coordinates $A_i,B_i,r_i$ with the one quadratic relation. After division by the unit $D_i$ the force equations have form $e_i A_i+r_i^3 U=0$, $f_i B_i+r_i^3 V=0$, with $U,V$ regular. They eliminate $A_i,B_i$ as series divisible by $r_i^3$. The remaining quadratic is $r_i^2$ times a unit. Length **2**, at $n2^{n-1}$ lifts.
2. At an affine crossing of lines of $i,j$ with $i\ne j$, $Q_i,Q_j$ are local coordinates downstairs by transversality, so $r_i,r_j$ are parameters upstairs. The force pair is a matrix times $(r_j^3,r_i^3)^t$ whose columns at the point, up to units, are $(e_i A_i,f_i B_i)^t$ and $(e_j A_j,f_j B_j)^t$. Every entry is nonzero and independent coefficients make the determinant nonzero. Thus the ideal is $(r_i^3,r_j^3)$, of length **9** at each of $4\binom n2 2^{n-2}$ lifts for $n\ge2$. There is no such term for $n=1$.
3. At infinity $D=0$ is necessary, since $(a x,c y)$ cannot vanish there. Exactly one $r_i$ vanishes at any such point. The simple direction root makes $z,r_i$ local parameters in a chart with $x=1$. The pair is a matrix times $(r_i^3,z^3)^t$, with columns up to units $(a x,c y)^t$ and $(e_i A_i,f_i B_i)^t$ at the point. Both $x,y$ are nonzero, so this matrix too is generically invertible. Length **9** at each of $2n2^{n-1}$ lifts.

All intersections are now zero-dimensional. Projective Bézout for a zero-dimensional complete intersection gives total length $2^n(3n+1)^2$. Subtracting the listed contributions leaves
```math
2^n\left((3n+1)^2-10n-9\binom n2\right)
=2^{n-1}(9n^2+n+2).
```
In particular the generic count uses neither a general conic in place of each split quadratic nor arbitrary bivariate polynomials in place of the two cleared forces.

## The real-count consequence

For the paper's $N(n)$, nondegenerate critical points suffice on the generic set. In fact the following argument covers **every** finite physical configuration with a finite equilibrium set. Combine coincident centers by adding their positive masses. If the only resulting center is the origin then the equation away from zero is $|z|^3=\sum m_i$ and a circle of equilibria occurs, outside the stated scope. Otherwise the complex collision-free critical locus with signed distances is finite. For two or more distinct centers this finiteness is already [Zhou, Theorem 5.2](https://arxiv.org/pdf/2611.33570#page=12). Here is a short verification including the one noncentral source case.

Use $u=x+\mathrm i y$, $v=x-\mathrm i y$, with corresponding center coordinates $u_j,v_j$. The $u_j$ are pairwise distinct, as are the $v_j$. With nonzero distances $r_j$ the equations are
```math
r_j^2=(u-u_j)(v-v_j),\qquad
\begin{pmatrix}u\\v\end{pmatrix}=\sum_j \frac{m_j}{r_j^3}\begin{pmatrix}u-u_j\\ v-v_j\end{pmatrix}.
```
If the complex locus were infinite, at least one of $u,v$ would have infinite image by finite fibers over the plane. Swap them if necessary so that it is $u$. This projection is constructible by Chevalley's theorem, hence cofinite on the affine line. Choose a noncentral $i$ and a sequence with $u\to u_i\ne0$. Pass to a subsequence with $v$ convergent in the Riemann sphere.

If $v\to\infty$, divide the second force by $v$. For $j\ne i$ we have $|r_j|\to\infty$, so $m_i/r_i^3\to1$. The first force then gives $u_i=0$, impossible. If $v$ tends to a finite value, the $i$-th force vector is unbounded in norm, since the product of the absolute component sizes is $m_i^2/|r_i|^4\to\infty$. All others are bounded unless $v\to v_j$ for $j\ne i$. In that case the two numerator vectors tend to independent vectors $(0,v_j-v_i)^t,(u_i-u_j,0)^t$. The bounded inverse of their column matrix forces both coefficients $m_i/r_i^3,m_j/r_j^3$ bounded, impossible. This proves finiteness.

A real equilibrium has a unique positive-distance lift. Choose one rotation so that every real vector from any center to any equilibrium has both components nonzero, possible since there are only finitely many nonzero vectors. Even at the origin the **differences** can be made nonzero. After this rotation all those lifts give isolated complex torus solutions of (11), since $w_i=1/r_i$ and the affine differences recover the plane coordinates. Bernshtein's upper bound for isolated torus roots applies for these specialized coefficients, with the full supports as allowable supports (or by monotonicity). The formula is increasing with the number of centers, so combining coincidences causes no problem. Thus $N(n)\le(9n^2+n+2)2^{n-1}$ at the stated scope. No sharp real bound or equality of physical and generic complex root counts is inferred.

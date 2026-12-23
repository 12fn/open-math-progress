# Proof

**Who wrote this.** Sections 1 to 3 follow the proof by the AI agent (Claude), with the corrections of the AI referee (Claude): the exact codimension, the paragraph on the measure, and the open set. Section 4 is the referee's own proposition and proof. A second AI referee (Claude) has read section 4 and found no gap. The supervising AI session read it by hand and asked for one more step, marked below, see [SECOND-READING.md](audit-opus/SECOND-READING.md). When this page was put together, some steps were spelled out; the first referee has not read these additions, the second has.

**Textbook facts used.**

* *(F1) Matrix Fejér–Riesz.* A polynomial matrix that is positive semidefinite on the real line and has rank $`d`$ is $`X^HX`$ with a complex $`d`$-row polynomial matrix $`X`$. This is Fact 1 of the source.
* *(F2) Minimal bases* (Forney). A $`d`$-dimensional space of rows over $`\mathbb R(t)`$ has a polynomial basis $`V`$ such that $`V(t)`$ has rank $`d`$ for every complex $`t`$ and the matrix of leading row coefficients has rank $`d`$. Such a $`V`$ has a polynomial right inverse. Its row degrees $`e_1,\ldots,e_d`$ are determined by the space, up to order. *Predictable degree:* row $`i`$ of $`YV`$ has degree $`\max_j(\deg Y_{ij}+e_j)`$.
* *(F3)* The dimension of semialgebraic sets: if all fibres of a semialgebraic map have dimension at least $`k`$, the image has dimension at least $`k`$ less than the source, and exactly $`k`$ less if all fibres have dimension $`k`$. All sets below are semialgebraic, by Tarski and Seidenberg.
* *(F4)* The behaviour of the McMillan degree of a rational matrix, and minimal realizations: section 4 says where.

**Notation.** $`\mathcal G`$, $`\mathcal G_{\mathbb C}`$ and $`\mathrm{top}=Nd(P+1)-d(d-1)/2`$ are as in the [README](README.md#exact-statement), with $`1\le d<N`$ and $`P\ge1`$. $`X^*`$ is $`X`$ with conjugated coefficients. So $`X(t)^H=X^*(t)^T`$ for real $`t`$.

A factor $`X`$ of $`G\in\mathcal G`$ has degree at most $`P`$: if $`A\ne0`$ is its leading coefficient, then $`A^HA\ne0`$ is the leading coefficient of $`G`$.

## 1. Normal form

Let $`G\in\mathcal G`$, and let $`V`$ be a real minimal basis of the row space of $`G`$ over $`\mathbb R(t)`$, with row degrees $`e_i`$. Then $`G=V^TSV`$ with a unique symmetric real rational $`S`$. Since $`V`$ has a polynomial right inverse, $`S`$ is polynomial. It is positive semidefinite on the real line, with $`\det S\ne0`$.

Let $`X`$ be a factor of $`G`$, real or not. For real $`t`$, $`Gv=0`$ implies $`Xv=0`$, so $`X`$ and $`V`$ have the same row space over $`\mathbb C(t)`$. Hence $`X=YV`$, where $`Y`$ is polynomial of size $`d\times d`$, and $`S=Y^HY`$. If $`X`$ is real, so is $`Y`$.

By predictable degree, $`\deg Y_{ij}\le P-e_j`$. Since $`\det Y\ne0`$, all $`e_j\le P`$. So

```math
\deg S_{ij}\le2P-e_i-e_j.
```

Put $`\delta_i=P-e_i\ge0`$ and $`m=\sum_i\delta_i`$.

**If $`m=0`$,** then $`S`$ is constant and positive definite, so $`S=R^TR`$ with $`R`$ real, and $`RV`$ is a real factor of $`G`$. So every $`G\in\mathcal G_{\mathbb C}`$ has $`m\ge1`$.

**Criterion.** *$`G`$ has a real factor if and only if $`\det S`$ is the square of a real polynomial.* If $`X=YV`$ is real, then $`\det S=(\det Y)^2`$. The converse is Corollary 2.7 of Hanselka and Sinn, applied to $`S`$. We only need the first, easy direction.

## 2. The dimension count

There are finitely many degree vectors $`e=(e_1,\ldots,e_d)`$ with $`0\le e_i\le P`$. Fix one, and let $`\mathcal G_e`$ be the set of $`G`$ that belong to it.

*Parameters.* $`V`$ has $`N\sum_i(e_i+1)=N(d(P+1)-m)`$ coefficients. $`S`$ has at most

```math
\sum_{i\le j}(\delta_i+\delta_j+1)=(d+1)m+\frac{d(d+1)}2 .
```

*Repetitions.* Let $`U`$ be a real polynomial matrix with $`\det U`$ a nonzero constant and $`\deg U_{ij}\le e_i-e_j`$, with $`U_{ij}=0`$ if $`e_i<e_j`$. If we replace $`(V,S)`$ by $`(UV,\,U^{-T}SU^{-1})`$, we get the same $`G`$, and $`UV`$ is again a minimal basis with row degrees $`e_i`$. The set of these $`U`$ has dimension

```math
\sum_{i,j}\max(0,e_i-e_j+1)\;\ge\;\sum_{i,j}(e_i-e_j+1)=d^2 .
```

Different $`U`$ give different $`UV`$, since $`V`$ has full row rank. So each $`G`$ comes from a set of pairs $`(V,S)`$ of dimension at least $`d^2`$. Therefore

```math
\dim\mathcal G_e\le N(d(P+1)-m)+(d+1)m+\frac{d(d+1)}2-d^2=\mathrm{top}-m(N-d-1).\qquad\text{(1)}
```

For $`m\ge1`$ this is at most $`\mathrm{top}-(N-d-1)`$. By section 1, $`\dim\mathcal G_{\mathbb C}\le\mathrm{top}-(N-d-1)`$.

*Equality for $`m\le1`$.* Two minimal bases of the same space with the same row degrees in the same order differ by a matrix $`U`$ as above. So the pairs belonging to $`G`$ have exactly the dimension of the set of $`U`$. For $`e=(P,\ldots,P)`$ and for $`e=(P,\ldots,P,P-1)`$ the sum above is exactly $`d^2`$. In both cases minimal bases $`V`$ with these row degrees exist, for example

```math
V=\begin{pmatrix}t^{e_1}&1&&&\\&t^{e_2}&1&&\\&&\ddots&\ddots&\\&&&t^{e_d}&1\end{pmatrix}\qquad\text{(and zero columns if }N>d+1).
```

They form an open set in the space of coefficients. So do the $`S`$ in the space of symmetric matrices with $`\deg S_{ij}\le\delta_i+\delta_j`$, near $`S=I`$ in the first case and near the matrix $`S_0`$ of section 3 in the second. The rank condition at $`t=0`$ holds, because $`S(0)`$ is positive definite. So (1) is an equality for these two vectors. In particular $`\dim\mathcal G=\mathrm{top}`$.

## 3. The exceptions really occur

Let $`e=(P,\ldots,P,P-1)`$, so $`m=1`$, and let $`S_0=\mathrm{diag}(1,\ldots,1,1+t^2)`$. The matrices $`S`$ near $`S_0`$ in the space above have constant entries in the leading block, entries of degree at most 1 in the last column, and degree at most 2 in the corner. If $`S`$ is close enough to $`S_0`$, it is positive definite for every real $`t`$, and $`\det S`$ has degree 2 and no real root. (Divide the last row and the last column by $`\sqrt{1+t^2}`$. By the degree bounds, the result differs from $`I`$ by a matrix that is small uniformly in $`t`$. So its determinant $`\det S/(1+t^2)`$ stays close to 1, also as $`t\to\infty`$.) A real polynomial of degree 1 has a real root. So $`\det S`$ is not a square, and $`G=V^TSV`$ has no real factor.

By section 2, these $`G`$ form a set of dimension $`\mathrm{top}-(N-d-1)`$. So **$`\dim\mathcal G_{\mathbb C}=\mathrm{top}-(N-d-1)`$ exactly**. This proves part 1 of the theorem.

*Parts 2 and 3.* A semialgebraic set of dimension less than $`\mathrm{top}`$ is null for the $`\mathrm{top}`$-dimensional Hausdorff measure, and one of dimension $`\mathrm{top}`$ is not. If $`N=d+1`$, both $`\mathcal G_{\mathbb C}`$ and the set with $`m=0`$, where real factors exist, have dimension $`\mathrm{top}`$.

*Part 4.* $`\mathcal G_{\mathbb C}`$ is not empty, as just shown. Let $`G_n\to G`$ in $`\mathcal G`$, and let each $`G_n`$ have a real factor $`X_n`$. The sum of the squares of the entries of $`X_n(t)`$ is the trace of $`G_n(t)`$, which is bounded for $`0\le t\le1`$. So the coefficients of $`X_n`$ are bounded, a subsequence converges, and the limit is a real factor of $`G`$. So the set with a real factor is closed in $`\mathcal G`$, and $`\mathcal G_{\mathbb C}`$ is relatively open. ∎

## 4. The same statement in the parameter space of the source

Let $`\mathcal H`$ be the set of complex $`d\times N`$ polynomial matrices $`X`$ of degree at most $`P`$ such that $`X^HX`$ is real and $`X(0)`$ is real, of rank $`d`$, with orthogonal rows, in which the first nonzero entry is positive. The source describes $`X=\sum_p(R_p+iQ_p)t^p`$ by $`R_0,\ldots,R_P`$ and symmetric matrices $`W_1,\ldots,W_{2P}`$. This is the same set in other coordinates: its equations determine the $`Q_p`$ from the $`W_k`$ and $`R_p`$, and the $`W_k`$ from $`X`$.

The map $`X\mapsto X^HX`$ sends $`\mathcal H`$ onto $`\mathcal G`$. Indeed, let $`X`$ be a factor of $`G`$, and write $`G(0)=R^TR`$ with $`R`$ real with orthogonal rows. Then $`X(0)=U_0R`$ with a constant unitary $`U_0`$, and $`U_0^{-1}X`$, after changes of sign, lies in $`\mathcal H`$. The map is **not** one-to-one: $`1+it`$ and $`1-it`$ both give $`1+t^2`$.

> **Proposition.** $`\dim\mathcal H=\mathrm{top}`$. The part of $`\mathcal H`$ where $`X`$ is not real has dimension at most $`\mathrm{top}-(N-d-1)`$. So it is null in $`\mathcal H`$ if $`N>d+1`$. Every factor in $`\mathcal H`$ of a $`G\in\mathcal G_{\mathbb C}`$ lies in this part. So $`\mathcal G_{\mathbb C}`$ is also null for the image in $`\mathcal G`$ of $`\mathrm{top}`$-dimensional measure on $`\mathcal H`$.

*Proof.* The real $`X\in\mathcal H`$ form a set of dimension $`Nd(P+1)-d(d-1)/2=\mathrm{top}`$. Now let $`X\in\mathcal H`$ be arbitrary.

**The matrix $`\Theta`$.** $`X`$ and $`X^*`$ have the same real Gram matrix and full row rank. So they have the same row space, and $`X^*=\Theta X`$ with a rational $`d\times d`$ matrix $`\Theta`$. It is unitary on the real line. So it has no real pole and is bounded there, hence also finite at infinity. Since $`X^T\Theta X=X^TX^*`$ is the transpose of the real symmetric matrix $`G`$, $`\Theta`$ is symmetric. Also $`\Theta(0)=I`$. Let $`n`$ be the McMillan degree of $`\Theta`$. Then $`n=0`$ if and only if $`\Theta=I`$, that is, if and only if $`X`$ is real.

**The $`\Theta`$ of degree $`n`$ have dimension at most $`n(d+1)`$.** Put $`K=i(I-\Theta)(I+\Theta)^{-1}`$; the inverse exists as a rational matrix, since $`\Theta(0)=I`$. Since $`\Theta`$ is symmetric and unitary on the real line, $`\Theta^*=\Theta^{-1}`$, and so $`K^*=K`$: $`K`$ is real and symmetric. It has the same McMillan degree $`n`$, because this degree does not change under such fractional linear maps. Also $`K(0)=0`$. In the variable $`s=1/t`$, $`K`$ is therefore strictly proper, and has a real minimal realization $`K=C(sI-A)^{-1}B`$ with $`A`$ of size $`n\times n`$. As $`K`$ is symmetric, $`(A^T,C^T,B^T)`$ is another one. Minimal realizations are unique up to a unique change of basis. So there is a unique $`T`$ with $`TA=A^TT`$ and $`TB=C^T`$, and by uniqueness $`T`$ is symmetric. After a change of basis, $`T=J`$ is a diagonal matrix of signs. Then $`JA`$ is symmetric and $`C=B^TJ`$. So $`K`$ is given by a symmetric matrix $`JA`$ and an $`n\times d`$ matrix $`B`$, and the group $`O(J)`$, of dimension $`n(n-1)/2`$, acts freely without changing $`K`$. The dimension is at most

```math
\frac{n(n+1)}2+nd-\frac{n(n-1)}2=n(d+1).
```

**The $`X`$ for a given $`\Theta`$.** Let $`M=\{y\in\mathbb C[t]^d:\ y^*=\Theta y\}`$. This is a module over $`\mathbb R[t]`$. By $`y\mapsto(\mathrm{Re}\,y,\mathrm{Im}\,y)`$ it is a submodule of $`\mathbb R[t]^{2d}`$, so it is free. Its rank is $`d`$: the columns of $`X`$ lie in it and have rank $`d`$, and elements of $`M`$ that are independent over $`\mathbb R(t)`$ are independent over $`\mathbb C(t)`$. (If $`\sum(a_j+ib_j)y_j=0`$ with real $`a_j,b_j`$, conjugate and apply $`\Theta^{-1}`$ to get $`\sum(a_j-ib_j)y_j=0`$. So $`\sum a_jy_j=\sum b_jy_j=0`$.)

Let the columns of $`Y`$ be a basis of $`M`$, chosen so that the real $`2d\times d`$ matrix $`Y'=\binom{\mathrm{Re}\,Y}{\mathrm{Im}\,Y}`$ is column reduced, with column degrees $`c_1,\ldots,c_d`$. (*Column reduced* means that the matrix of leading column coefficients has rank $`d`$.)

* *$`Y'(t_0)`$ has rank $`d`$ for every complex $`t_0`$.* Suppose $`Y'(t_0)v=0`$ with $`v\ne0`$. Choose a real polynomial vector $`w`$ of degree at most 1 with $`w(t_0)=v`$; if $`t_0`$ is real, take $`v`$ real and $`w=v`$. Let $`q=t-t_0`$ if $`t_0`$ is real, and $`q=(t-t_0)(t-\bar t_0)`$ otherwise. Then $`q`$ divides $`Yw`$, and $`Yw/q`$ lies in $`M`$. But $`w/q`$ is not a polynomial vector, so $`Yw/q`$ is not a combination of the basis over $`\mathbb R[t]`$. This is a contradiction.
* *$`Y`$ itself is column reduced* (the step added after the second reading). $`Y^*=\Theta Y`$, and $`\Theta`$ is finite at infinity. So a vector killed by the leading column coefficients of $`Y`$ is killed by those of $`Y^*`$ too. Hence it is killed by those of $`\mathrm{Re}\,Y`$ and $`\mathrm{Im}\,Y`$, so it is 0.
* *$`n=c_1+\cdots+c_d`$.* By the first point, $`\Theta=Y^*Y^{-1}`$ is a coprime fraction. Since $`\Theta`$ is finite at infinity, its McMillan degree is $`\deg\det Y`$. By the second point this is $`\sum c_j`$.

Now $`X=YZ`$ with a real polynomial $`d\times N`$ matrix $`Z`$. By predictable degree, row $`j`$ of $`Z`$ has degree at most $`P-c_j`$, and $`c_j\le P`$ since no row of $`Z`$ is zero. So $`Z`$ has $`N\sum_j(P-c_j+1)=N(d(P+1)-n)`$ coefficients. The matrix $`Y(0)`$ is real, since $`\Theta(0)=I`$, and invertible, by the first point. The constant coefficients of $`Z`$ are free, so $`X(0)=Y(0)Z(0)`$ can be any real matrix. That its rows are orthogonal and nonzero costs exactly $`d(d-1)/2`$ parameters.

**Sum.** The $`X\in\mathcal H`$ with McMillan degree $`n`$ have dimension at most

```math
N(d(P+1)-n)-\frac{d(d-1)}2+n(d+1)=\mathrm{top}-n(N-d-1).
```

There are finitely many $`n`$, since $`n=\sum c_j\le dP`$. If $`X`$ is not real, then $`n\ge1`$. ∎

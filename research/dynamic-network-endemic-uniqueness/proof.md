# Endemic states of the Leung-Diekmann dynamic-network model: what is proved

This text was written by an AI agent. It was read by AI referees, each section by at least one of them, and the parts that were changed after the first reports were read by a further one. It has not been peer reviewed, and no human has checked it. All statements concern a mathematical model. Nothing here is health advice.

**Credits.** The model, the equations and the conjecture are due to Leung and Diekmann (J. Math. Biol. 74 (2017) 619-671, Section 4.4 and equation (4.35)). They also showed that the first component $`G_1`$ is monotone and sublinear, and they described their attempt on the $`\Lambda_-`$ component as unsuccessful. The network model goes back to earlier papers of Leung, Kretzschmar and Diekmann. The method they aimed at is Krasnoselskii's (1964), used for epidemic models by Hethcote and Thieme (1985). See [PRIOR_WORK.md](PRIOR_WORK.md).

**Contents.** 0 Setting. 1 Positive matrix form. 2 Existence (Theorem 1). 3 One site (Theorem 2). 4 No solution at or below the threshold (Theorem 3). 5 Just above the threshold. 6 Two sites (Theorem 4). 7 The bifurcation is forward (Theorem 5). 8 Why Krasnoselskii's conditions fail. 9 Slow pair formation (Theorem 6). 10 Small recovery rate. 11 Many sites, limit problem (Theorem 7). 12 A larger range (Theorem 8). 13 All rates for very large $`n`$ (Theorem 9).

"QED" marks the end of a proof.

## 0. Setting

Each host has $`n\ge 1`$ sites. The rates are $`\rho`$ (two free sites pair), $`\sigma`$ (separation), $`\mu`$ (death, with replacement by a newborn that has $`n`$ free sites), $`\beta`$ (transmission over a partnership) and $`\gamma`$ (recovery with permanent immunity). The unit of time is chosen so that $`\mu=1`$. Put

```math
s=\sigma+1\ge 1,\qquad r=\rho F,\qquad D=r+s,
```

where the fraction $`F`$ of free sites solves $`F(s+1+\rho F)=s+1`$. The unknown is $`E=(F_+,F_*,L)`$. Here $`F_+`$ and $`F_*`$ are the fractions of sites that are free and belong to an infectious or a recovered host, and $`L`$ (written $`\Lambda_-`$ in the source) is the mean number of infectious partners of a susceptible partner of a susceptible host. Put $`F_-=F-F_+-F_*`$ and $`k=\beta L`$.

One site of a susceptible host of age $`a`$ is free ($`x_0`$), or it has a susceptible ($`x_1`$), infectious ($`x_2`$) or recovered ($`x_3`$) partner. The sum $`p=x_0+x_1+x_2+x_3`$ is the probability that no transmission has occurred through this site. With $`x(0)=(1,0,0,0)`$,

```math
\begin{aligned}
x_0'&=-r x_0+s(p-x_0), & x_1'&=\rho F_-x_0-(s+k)x_1,\\
x_2'&=\rho F_+x_0+k x_1-(s+\beta+\gamma)x_2, & x_3'&=\rho F_*x_0+\gamma x_2-s x_3,\qquad p'=-\beta x_2 .
\end{aligned}
```

Write $`\langle f\rangle=\int_0^\infty e^{-a}f(a)\,da`$. Write $`\mathcal E f`$ and $`\mathcal K f`$ for the convolutions of $`f`$ with $`e^{-(s+k)a}`$ and $`e^{-(s+\beta+\gamma)a}`$, and

```math
\eta=\mathcal E x_0\ \ (\text{so } x_1=\rho F_-\eta),\qquad x_2=\rho\,(F_+\mathcal K x_0+F_-k\,\mathcal K\eta).
```

The fixed point problem (4.35) of the source is $`E=G(E)`$, $`G=(G_1,G_2,G_3)`$ for $`(F_+,F_*,L)`$, with the inner time integral carried out:

```math
G_1=\frac{\beta}{1+\gamma+D}\Big\langle x_2\Big[\frac{s n p^{n-1}}{1+\gamma}+(n-1)x_0p^{n-2}\Big]\Big\rangle ,\qquad
G_3=(n-1)\,\frac{\langle x_2\,\eta\,p^{n-2}\rangle}{\langle \eta\,p^{n-1}\rangle},
```

and $`G_2`$ is the expression $`G_1`$ with the factor $`e^{-\gamma t}`$ replaced by $`1-e^{-\gamma t}`$, where $`t`$ is the time since infection; hence $`G_2\ge 0`$. (Section 8 is the only place that uses the name $`G_2`$ of the source's Appendix B, for the $`L`$ component.) For $`F_->0`$ the last expression is $`(n-1)\langle x_1x_2p^{n-2}\rangle/\langle x_1p^{n-1}\rangle`$; the common factor $`F_-`$ is cancelled. The program [checks/sim.py](checks/sim.py) integrates the full system of host types and finds its steady state on these equations, at 9 parameter sets.

**(0.1)** $`G_1+G_2=F-\langle x_0p^{n-1}\rangle`$. (Here $`F`$ is the constant, and the mean is subtracted from it.)

*Proof.* With the weights of $`\gamma=0`$,

```math
G_1+G_2=\frac{\beta}{1+D}\big\langle x_2[s n p^{n-1}+(n-1)x_0p^{n-2}]\big\rangle .
```

Integrate $`(x_0p^{n-1})'=(-Dx_0+sp)p^{n-1}-(n-1)\beta x_0x_2p^{n-2}`$ and $`(p^n)'=-n\beta x_2p^{n-1}`$ against $`e^{-a}`$:

```math
(1+D)\langle x_0p^{n-1}\rangle=1+s\langle p^n\rangle-(n-1)\beta\langle x_0x_2p^{n-2}\rangle,\qquad \langle p^n\rangle=1-n\beta\langle x_2p^{n-1}\rangle ,
```

and $`F(1+D)=1+s`$. QED

So every fixed point has $`F_-=\langle x_0p^{n-1}\rangle>0`$.

**(0.2)** $`(s+1+k)\langle\eta p^{n-1}\rangle+(n-1)\beta\langle\eta x_2p^{n-2}\rangle=\langle x_0p^{n-1}\rangle`$, from $`(\eta p^{n-1})'`$. At a fixed point this gives $`(s+1+2k)\langle\eta p^{n-1}\rangle=F_-`$.

## 1. Positive matrix form (all n >= 2, gamma >= 0)

Set $`Y=F_+/F_-`$, $`X=Y\,\mathcal Kx_0+k\,\mathcal K\eta\ (=x_2/(\rho F_-))`$, $`\Lambda=s+1+2k`$ and

```math
\omega=\frac{\beta}{1+\gamma+D}\Big[\frac{s n p^{n-1}}{1+\gamma}+(n-1)x_0p^{n-2}\Big].
```

By (0.1) and (0.2) a fixed point satisfies $`v=A(E)v`$ for $`v=(Y,k)^T`$, with

```math
\begin{aligned}
a_{11}&=\rho\langle\omega\,\mathcal Kx_0\rangle, & a_{12}&=\rho\langle\omega\,\mathcal K\eta\rangle,\\
a_{21}&=(n-1)\beta\rho\Lambda\langle p^{n-2}\eta\,\mathcal Kx_0\rangle, & a_{22}&=(n-1)\beta\rho\Lambda\langle p^{n-2}\eta\,\mathcal K\eta\rangle .
\end{aligned}
```

$`F_*`$ enters only through $`p`$. Before (0.2) is used, $`(G_1,\beta G_3)^T=B(E)(F_+,k)^T`$ with

```math
B=\begin{pmatrix}\rho\langle\omega\,\mathcal Kx_0\rangle & \rho F_-\langle\omega\,\mathcal K\eta\rangle\\ c\,\langle p^{n-2}\eta\,\mathcal Kx_0\rangle & c\,F_-\langle p^{n-2}\eta\,\mathcal K\eta\rangle\end{pmatrix},\qquad c=\frac{(n-1)\beta\rho}{\langle\eta p^{n-1}\rangle},
```

which is continuous in $`E`$ and has positive entries when $`F_->0`$. $`B(0)`$ is similar to $`A(0)`$ by a diagonal scaling, and $`F_*`$ has a zero column in $`DG(0)`$. Write $`\mathrm{sr}(M)`$ for the spectral radius of a matrix $`M`$. Then

```math
R_0:=\mathrm{sr}(DG(0))=\mathrm{sr}(A(0)).
```

Both claims are tested by [checks/check_matrix.py](checks/check_matrix.py) at 25 fixed points.

If $`F_+=k=0`$ at a fixed point, then $`x_2=0`$, $`p=1`$ and $`F_*=0`$. So a nontrivial fixed point has $`v\ne 0`$, hence $`v>0`$.

## 2. Theorem 1 (existence)

**Theorem 1.** For all $`n\ge 1`$ and $`\gamma\ge 0`$: if $`R_0>1`$ there is a nontrivial solution.

*Proof.* The set $`C=\{F_+,F_*\ge 0,\ F_++F_*\le F,\ 0\le L\le n-1\}`$ is compact and convex. $`G`$ is continuous on $`C`$ ($`x_0,p,\eta>0`$ for $`a>0`$, so the denominator of $`G_3`$ is positive) and maps $`C`$ into $`C`$: $`G_1,G_2\ge 0`$, $`G_1+G_2\le F`$ by (0.1), and $`0\le G_3\le n-1`$ since $`x_2\le p`$.

Let $`n\ge 2`$ and let $`e\in C`$ have all components positive (for $`\gamma=0`$ use $`F_*=0`$ throughout). Brouwer's theorem gives $`E_t=(1-t)G(E_t)+t e`$ for $`0<t<1`$. Let $`u>0`$ be the left Perron vector of $`B(0)`$ and $`z_t>0`$ the $`(F_+,k)`$ part of $`E_t`$. If $`E_t\to 0`$ along a sequence $`t\to 0`$, then $`B(E_t)\ge(1-d_t)B(0)`$ entrywise with $`d_t\to 0`$, so

```math
u\cdot z_t\ \ge\ (1-t)(1-d_t)\,R_0\,u\cdot z_t ,
```

which is impossible for small $`t`$ when $`R_0>1`$. So some limit point of $`E_t`$ is a fixed point other than $`0`$. For $`n=1`$ see Theorem 2. QED

## 3. Theorem 2 (one site)

**Theorem 2.** Let $`n=1`$ and $`\gamma\ge 0`$. A nontrivial solution exists if and only if $`R_0>1`$; it is then unique and explicit. So the conjecture is true for $`n=1`$.

*Proof.* Now $`L=k=0`$. From the site equations

```math
(1+D)\langle x_0\rangle=1+s\langle p\rangle,\qquad \langle p\rangle=1-\beta\langle x_2\rangle,\qquad \langle x_2\rangle=\frac{\rho F_+\langle x_0\rangle}{1+s+\beta+\gamma}.
```

So

```math
\langle x_0\rangle=\frac{1+s}{1+D+\dfrac{s\beta\rho F_+}{1+s+\beta+\gamma}},\qquad G_1=F_+N(F_+),\qquad N(F_+)=\frac{\beta\rho s\langle x_0\rangle}{(1+\gamma)(1+\gamma+D)(1+s+\beta+\gamma)} .
```

$`N`$ is strictly decreasing to $`0`$ and $`N(0)=R_0`$. A number $`F_+>0`$ solves $`G_1=F_+`$ if and only if $`N(F_+)=1`$: one solution if $`R_0>1`$, none if $`R_0\le 1`$. Then $`F_*=G_2`$ is determined by $`F_+`$ (for $`n=1`$ the functions $`x_0,p,x_2`$ depend on $`F_+`$ only), and $`F_-=\langle x_0\rangle>0`$. QED

This case is possibly known. Kretzschmar and Dietz (1998), which treats a pair formation model without recovery, was read in abstract only; see [PRIOR_WORK.md](PRIOR_WORK.md).

## 4. Theorem 3 (no solution at or below the threshold)

**Theorem 3.** Let $`\gamma=0`$, $`n\ge 2`$ (real $`n`$ allowed), $`\rho,\beta>0`$ and $`\sigma\ge 0`$. If $`R_0\le 1`$, the only solution is the trivial one.

*Proof.* Let a solution be nontrivial, $`v=(Y,k)>0`$. We have $`p<1`$ for $`a>0`$, and $`x_0'\le-Dx_0+s`$ gives $`x_0\le x_f:=(s+re^{-Da})/D`$. Let $`\tilde A(k)`$ be $`A`$ with $`p=1`$ and $`x_0=x_f`$, but with the same $`k`$ in $`\mathcal E`$ and $`\Lambda`$. Then $`A(E)<\tilde A(k)`$ in every entry, so $`\mathrm{sr}(\tilde A(k))>1`$. We show $`\mathrm{sr}(\tilde A(k))\le 1`$ for every $`k\ge 0`$.

(a) *Reduction to $`R_0=1`$.* With $`r,s,\beta`$ fixed, all entries of $`\tilde A(k)`$ are nondecreasing in $`m=n-1`$, and $`a_{22}`$ is proportional to $`m`$. Also $`\tilde A(0)=A(0)`$. As $`R_0\le 1`$, there is $`m^*\ge m\ge 1`$ with $`\mathrm{sr}(\tilde A(0))=1`$ at $`m^*`$. It is enough to treat $`m^*`$; write $`m`$ for it.

(b) Let $`(1,c)`$, $`c>0`$, be the Perron vector of $`\tilde A(0)`$: $`1-a_{11}=c\,a_{12}(0)`$ and $`a_{21}(0)+c\,a_{22}(0)=c`$. Write $`a_{21}(0)=m b_{21}`$ and $`a_{22}(0)=m b_{22}`$ with $`b_{21},b_{22}`$ free of $`m`$. Then $`m=c/M`$ with $`M=b_{21}+c\,b_{22}`$. With $`z=\sigma`$ the first equation becomes $`C(r,z,\beta,c)=0`$, where $`C`$ is an integer polynomial with 94 terms, and $`m\ge 1`$ becomes $`N_1\ge 0`$ (23 terms).

(c) $`a_{11}`$ does not depend on $`k`$, $`1-a_{11}=c\,a_{12}(0)>0`$, and

```math
\det(I-\tilde A(k))=c\,a_{12}(0)\,(1-a_{22}(k))-a_{12}(k)\,a_{21}(k)=(\text{positive})\cdot k\cdot T,\qquad T=T_0+T_1k+\dots+T_5k^5 ,
```

with polynomials $`T_j`$ in $`(r,z,\beta,c)`$. $`T_2,\dots,T_5`$ have only positive coefficients. For $`j=0,1`$ there are polynomials $`\lambda_j`$ (rational coefficients) and $`\mu_j`$ (nonnegative coefficients) such that

```math
T_j+\lambda_jC-\mu_jN_1\ \text{ has only nonnegative coefficients.}
```

So $`T\ge 0`$ when $`C=0`$ and $`N_1\ge 0`$. Then $`(1-a_{11})(1-a_{22}(k))\ge a_{12}a_{21}>0`$ with $`a_{11}<1`$. Hence $`a_{22}<1`$, the trace is below $`2`$, $`\det(I-\tilde A)\ge 0`$, and both eigenvalues are at most $`1`$. QED

*Certificate.* [data/lamk0.json](data/lamk0.json), [data/lamk1.json](data/lamk1.json), [data/critk.json](data/critk.json). Checker: [checks/check_nonexist.py](checks/check_nonexist.py), in exact arithmetic. It recomputes the integrals from the differential equations, not from closed formulas. The polynomial identities of the certificate are checked in full. That $`C`$, $`N_1`$ and $`T`$ are the quantities of the model is tested at 6 random rational points with numbers of about 60 bits.

*Remarks.* The condition $`n\ge 2`$ is used: $`T_0`$ takes negative values for real $`n<2`$. The bound is sharp: for $`\sigma=0`$, $`n=2`$, $`r\to\infty`$ and $`R_0=1`$, the $`k`$-derivative of $`\det(I-\tilde A(k))`$ at $`0`$ tends to $`0`$. For $`\gamma>0`$ the inequality $`\mathrm{sr}(\tilde A(k))\le 1`$ is **false**, so this proof does not extend. For $`n=2`$, $`\sigma=0.0025`$, $`\gamma=3.874`$, $`\rho F=9100`$, $`\beta=14.29455`$ (rounded; $`R_0=1`$) and $`k=\beta/100`$ it is $`1.00214`$ ([checks/check_remark.py](checks/check_remark.py)).

## 5. Corollary (uniqueness just above the threshold)

**Corollary.** Let $`\gamma=0`$ and $`n\ge 2`$. Move the parameters along an analytic path $`q(t)`$ such that $`R_0(q(t))-1`$ changes sign with nonzero speed at $`t=0`$, with $`R_0(q(t))>1`$ for $`t>0`$. Then there is exactly one nontrivial solution for small $`t>0`$. The size of this interval is not estimated.

*Proof.* Existence is Theorem 1. By compactness of $`C`$ and Theorem 3 at $`t=0`$, nontrivial solutions converge to $`0`$ as $`t\to 0^+`$. $`R_0`$ is a simple eigenvalue of $`B(0)`$, and $`(I-B(E,t))(F_+,k)^T=0`$ is analytic. By the implicit function theorem (Crandall-Rabinowitz) the nontrivial solutions near $`(0,0)`$ form one curve $`(E(\varepsilon),t(\varepsilon))`$ with $`\varepsilon>0`$ small, $`t`$ analytic and $`t(0)=0`$. By Theorem 3, $`t(\varepsilon)>0`$ for $`\varepsilon>0`$. So $`t`$ is not constant and is strictly increasing for small $`\varepsilon`$. QED

## 6. Theorem 4 (at most two partners)

**Theorem 4.** Let $`n=2`$ and $`\gamma=0`$. If $`R_0\le 1`$ there is only the trivial solution. If $`R_0>1`$ there is exactly one nontrivial solution. So the conjecture is true for $`n=2`$ without recovery.

*Proof.* The first half and existence are Theorems 3 and 1. It remains to show uniqueness. The variables are $`R=\rho F_-`$, $`z=\sigma`$, $`Y=F_+/F_-`$, $`k=\beta L`$, $`b=\beta`$, and $`r=\rho F=R(1+Y)`$.

(a) *Algebra.* For $`n=2`$ the equations involve only the six moments $`m_{ij}=\langle x_ix_j\rangle`$, $`0\le i\le j\le 2`$. They satisfy 6 linear equations (from $`(x_ix_j)'`$) with an invertible matrix, and

```math
\text{(Eq1)}\ \ (s+1+r)(1+Y)(m_{00}+m_{01}+m_{02})=s+1,\qquad \text{(Eq2)}\ \ b\,m_{12}=k\,(m_{01}+m_{11}+m_{12}).
```

At a solution the $`8\times 7`$ augmented matrix has rank 6, so every $`7\times 7`$ minor vanishes. The minor that omits the third moment equation is $`-R(2b+2z+3)(d\,b+a)`$. The minor that omits Eq1, taken at $`b=-a/d`$, is $`\pm(\text{positive})\,\mathcal D/d^3`$. Here $`a,d,\mathcal D`$ are polynomials in $`(R,z,Y,k)`$ ($`\mathcal D`$ is called E in the data file), and all 45 coefficients of $`a`$ are positive. So at a nontrivial solution

```math
d\,b+a=0,\qquad d<0,\qquad \mathcal D=0,\qquad h:=a+k\,d=-d\,(b-k)>0 .
```

(We have $`k<b`$ because $`L<1`$, which follows from $`x_2<p`$ in $`G_3`$.)

(b) *Certificate.* Let $`\hat b=-a/d`$, and let $`J`$ be (positive)$`\cdot d^2\cdot`$ the determinant of the gradients of $`(\mathcal D,\hat b)`$ in $`(Y,k)`$ at fixed $`r`$ and $`z`$, up to a fixed sign. There are polynomials $`m_1,\dots,m_5`$ with nonnegative rational coefficients and $`\lambda`$ with rational coefficients such that

```math
J+\lambda\mathcal D+m_1d-m_2h-m_3d^2+m_4dh-m_5h^2\ \text{ has only nonnegative coefficients}
```

(3887 of them positive, some in terms free of $`z`$). So $`J>0`$ at every nontrivial solution. Data: [data/uniq2.json](data/uniq2.json). Checker: [checks/check_uniq2.py](checks/check_uniq2.py).

(c) *Nondegeneracy.* Let $`e_1,e_2`$ be the residuals of Eq1 and Eq2 as functions of $`(Y,k)`$ at fixed $`(r,z,b)`$. Reducing the last two rows by the first six shows that $`d\,b+a=d(b-\hat b)`$ is a smooth combination of $`e_1,e_2`$, and that $`\mathcal D`$ is a smooth multiple of $`e_2`$ at $`b=\hat b(Y,k)`$. So at a solution $`\nabla\hat b`$ and $`\nabla\mathcal D`$ lie in the span of $`\nabla e_1,\nabla e_2`$. They are independent by (b), so $`\nabla e_1`$ and $`\nabla e_2`$ are independent.

(d) *Counting.* Fix $`r`$ and $`z`$ and move $`\beta`$. For $`R_0>1`$ the nontrivial solutions stay in a compact set away from $`0`$, locally uniformly in $`\beta`$ (a limit at $`0`$ would give $`B(0)`$ the eigenvalue $`1`$ with a positive eigenvector, that is $`R_0=1`$). By (c) their number $`N(\beta)`$ is finite and locally constant. Decrease $`\beta`$ until $`R_0=1`$ is first reached, at $`\beta_1>0`$ ($`R_0\to 0`$ as $`\beta\to 0`$). For $`n=2`$,

```math
\det(I-A(0))=\frac{B_2b^2+B_1b+B_0}{\text{positive}},\qquad B_0>0,\qquad B_2\ge 0\ \Rightarrow\ B_1>0 .
```

So this quadratic has at most one positive root and the root is simple: $`R_0-1`$ crosses $`0`$ with nonzero speed. Just above $`\beta_1`$ no solution stays away from $`0`$, because a limit would be a nontrivial solution at $`R_0=1`$, which Theorem 3 excludes. The Corollary gives exactly one solution near $`0`$. So $`N=1`$ just above $`\beta_1`$, hence $`N=1`$. QED

## 7. Direction of the bifurcation at R0 = 1

Let $`n>1`$ be real and $`\gamma\ge 0`$. At $`R_0=1`$ let $`v=(Y,k)>0`$ be the right and $`u>0`$ the left Perron vector of $`A(0)`$ (section 1). To first order along $`(F_+/F_-,k)=\varepsilon v`$, with $`R=r/F`$:

```math
\begin{aligned}
x_0&=(s+re^{-Da})/D,\quad \eta=\mathcal Ex_0\ (k=0\text{ in }\mathcal E),\quad X=Y\mathcal Kx_0+k\,\mathcal K\eta,\\
\delta p&=-\beta r\int_0^aX,\quad \delta x_0'=-D\,\delta x_0+s\,\delta p,\quad \delta\eta'=\delta x_0-s\,\delta\eta-k\eta,\\
\omega&=\frac{\beta}{1+\gamma+D}\Big[\frac{sn}{1+\gamma}+(n-1)x_0\Big],\quad \delta\omega=\frac{\beta(n-1)}{1+\gamma+D}\Big[\frac{sn\,\delta p}{1+\gamma}+\delta x_0+(n-2)x_0\,\delta p\Big],\\
\alpha_1&=R\,\big[\langle\delta\omega X\rangle+\langle\omega(Y\mathcal K\delta x_0+k\,\mathcal K\delta\eta)\rangle\big],\\
\alpha_2&=(n-1)\beta R\,\big[2k\langle\eta X\rangle+(s+1)\langle(\delta\eta+(n-2)\delta p\,\eta)X+\eta(Y\mathcal K\delta x_0+k\,\mathcal K\delta\eta)\rangle\big],\\
h&=\frac{u_1\alpha_1+u_2\alpha_2}{u_1Y+u_2k}.
\end{aligned}
```

The Perron root of $`A`$ along the ray is $`1+\varepsilon h+O(\varepsilon^2)`$ ($`F_*`$ enters $`p`$ only at second order, since $`x_2=\rho F_-X`$). So on a parameter path $`t`$ the small solutions satisfy $`(dR_0/dt)\,t=-\varepsilon h+O(\varepsilon^2)`$. The bifurcation is forward (small solutions on the side $`R_0>1`$) if $`h<0`$ and backward if $`h>0`$.

*Tests.* [checks/bifg.py](checks/bifg.py) evaluates $`h`$. [checks/check_bif.py](checks/check_bif.py) follows small solutions of $`E=G(E)`$ itself with $`\beta`$ free, at 24 parameter sets, 16 of them with $`\gamma>0`$; the relative difference of $`d\beta/dk`$ is at most $`4.5\cdot10^{-5}`$. [checks/check_bif_conv.py](checks/check_bif_conv.py) shows the expected order of convergence at one set.

**Theorem 5.** For $`\gamma=0`$ and every real $`n>1`$, $`h<0`$ at every point with $`R_0=1`$. (This is a nondegenerate version of section 5.)

*Proof.* Write $`v=(c,1)`$, $`z=\sigma`$, $`b=\beta`$, $`m=n-1`$. (In section 4 the vector was $`(1,c)`$, so the polynomial $`C`$ below is not the $`C`$ of section 4.) Then $`A(0)v=v`$ means $`C(r,z,b,c)=0`$ and

```math
m=\frac{(b+z+2)(b+r+2z+3)(2r+2z+3)}{b\,r\,V},
```

with $`V`$ linear in $`c`$ with positive coefficients. On $`C=0`$

```math
h\,\frac{u_1c+u_2}{u_2}=\frac{G}{D_n\,W\,V^2},\qquad W=-(z+2)(b+z+2)(r+z+2)(1-a_{11})\,V ,
```

where $`D_n`$ is a product of positive linear factors and $`G`$ is a polynomial with 4053 terms. $`1-a_{11}=c\,a_{12}>0`$, so $`W<0`$. There is a polynomial $`\lambda`$ (1456 terms, rational coefficients) such that all 5522 coefficients of $`G+\lambda C`$ are positive. So $`G>0`$ on $`C=0`$, $`c>0`$, and $`h<0`$. QED

*Checker.* [checks/check_bifcert.py](checks/check_bifcert.py) with [data/crit.json](data/crit.json), [data/lamx.json](data/lamx.json) and [data/bifw.json](data/bifw.json). The certificate is checked in full. The two identities are tested exactly, in $`\mathbb Q(\sqrt d)`$, at 300 critical points, 108 of them with 50-bit parameters.

For $`\gamma>0`$ the sign $`h<0`$ is evidence only: `bifg.py 3000 1` and `bifg.py 3000 2` find it at all 2,815 sampled critical points with $`\gamma>0`$ (floating point with 70 digits).

## 8. Krasnoselskii's conditions fail for the component for L

Here $`n=2`$, $`\gamma=0`$ and all parameters are rational. Let $`G_2(F_+,L)=\langle x_1x_2\rangle/\langle x_1p\rangle`$ be the $`L`$ component, with $`F_*=0`$. The values below are exact fractions, computed by [checks/check_g2.py](checks/check_g2.py), which also integrates the site equations directly.

(a) *Not monotone.* Let $`\rho=10021000/21`$, $`\sigma=1/10`$, $`\beta=1000`$ (so $`\rho F=1000`$) and $`F_+=399/200420=0.95F`$. Then

```math
G_2(F_+,\tfrac12)=0.510629\ldots\ >\ G_2(F_+,1)=0.484271\ldots .
```

(b) *Not sublinear.* With the same $`\rho`$ and $`\sigma`$, $`\beta=500`$, $`(F_+,L)=(399/200420,\,1/20)`$ and $`t=1/2`$,

```math
G_2(tF_+,tL)=0.059751\ldots\ <\ t\,G_2(F_+,L)=0.259783\ldots .
```

So what fails is a method in these variables, not the conjecture. These points are not fixed points.

## 9. Theorem 6 (slow pair formation)

**Theorem 6.** Let $`\gamma=0`$, let $`n\ge 2`$ be real, and let $`\rho F\le(\sigma+\mu)/10`$ (for example $`\rho\le(\sigma+\mu)/10`$), with any $`\beta>0`$. Then $`R_0\le 1`$ gives only the trivial solution and $`R_0>1`$ gives exactly one nontrivial solution.

Existence and the first half are Theorems 1 and 3. The rest of this section shows that there is at most one.

**Notation.** $`\mu=1`$, $`m=n-1\ge 1`$, $`b=\beta`$, $`R=\rho F_-`$, $`Q=\rho F_+`$, $`R+Q=r`$, $`s\ge 10r`$, $`c=s+k`$, $`d=s+b`$, $`D=r+s`$. Further

```math
u_0=\frac{x_0}{p},\quad u_1=\frac{x_1}{p},\quad v=\frac{x_2}{p},\quad h=b\,v,\quad i=Qu_0+k\,u_1,\quad e=\frac{\eta}{p},\quad q=\frac{x_0}{\eta},\quad N=e^{-a}\eta\,p^m .
```

$`E_N`$ is the mean with weight $`N`$, and $`I_N=\int N`$. A dot means either $`Y\partial_Y+k\partial_k`$ (the case $`\alpha=1`$) or $`k\partial_k`$ (the case $`\alpha=0`$), with $`r,s,b`$ fixed. Then $`\dot Q=\theta Q`$ with $`\theta=\alpha R/r`$. Put $`\delta:=1-\theta`$, which is $`Q/r`$ for $`\alpha=1`$ and $`1`$ for $`\alpha=0`$. Put

```math
z:=v-\dot v,\qquad G:=\int_0^a\dot h=-\dot p/p,\qquad L:=-\dot x_0/x_0,\qquad \lambda:=-\dot\eta/\eta,\qquad h^*:=\sup h .
```

From here to the end of section 13 the letters $`G`$, $`L`$ and $`z`$ have these meanings (not the map $`G`$, not the component $`L`$ of $`E`$, not $`\sigma`$); $`k`$ is still $`\beta`$ times the component $`L`$ of $`E`$. The equations are

```math
u_0'=s-(D-h)u_0,\quad v'=i-(d-h)v,\quad i'=Qs+r(k-Q)u_0-(c-h)i,\quad e'=u_0-(c-h)e,\quad p'=-hp. \qquad (9.0)
```

**9.1 Bounds.**

(a) $`h\le\max(Q,k)`$: at equality $`v'\le-sv`$.

(b) $`s/D\le u_0\le 1`$.

(c) $`w_1:=ru_0-i=Ru_0-ku_1`$ satisfies $`w_1'=R(s-ru_0)-(c-h)w_1`$, so $`i\le ru_0`$.

(d) $`x_0'\ge-rx_0`$. This is inherited by $`x_1`$ and by $`g=Qx_0+kx_1`$ (convolutions). So $`x_1\le Rx_0/(c-r)`$ and $`x_2\le g/(d-r)`$, that is $`(d-r)v\le i`$. Hence $`h\le i\le r`$.

(e) If $`Q\ge k`$, then $`i\le Q`$. If $`Q<k`$, then $`i\le Q+(k-Q)u_1\le(k+8Q)/9`$, as $`u_1\le r/(c-r)\le 1/9`$.

(f) $`\frac{10}{11}(1-e^{-ca})/c\le e\le 1/(c-r)\le 1/(0.9c)`$.

**9.2 Signs: $`\dot v,\ \dot u_0,\ z\ge 0`$.** We have

```math
\begin{aligned}
\dot u_0'&=-(D-h)\dot u_0+\dot h\,u_0,\qquad \dot v'=\dot i-(d-2h)\dot v,\\
\dot i&=\theta Qu_0+k\,u_1+(Q-k)\dot u_0-k\dot v,\\
\dot i'&=\theta Q(s-ru_0)+k\,w_1+r(k-Q)\dot u_0+\dot h\,i-(c-h)\dot i,\qquad \dot i(0)=\theta Q .
\end{aligned}
```

For $`Q\ge k`$ the system for $`(\dot v,\dot u_0)`$, and for $`Q\le k`$ the system for $`(\dot i,\dot v,\dot u_0)`$, is a cooperative linear system with nonnegative sources. So $`G,L,\lambda\ge 0`$ as well: $`L'=s\dot u_0/u_0^2\ge 0`$, and $`\lambda`$ is a weighted mean of $`kt+L(a-t)`$, see 9.4. Further

```math
z'=\delta Qu_0+(k-Q)\dot u_0+(k-h)v-(d+k-2h)z,\quad\text{equivalently}\quad z'=\zeta-hv-(d-2h)z,\quad \zeta:=i-\dot i. \qquad (9.1)
```

If $`Q\le k`$, then $`h\le k`$, so $`z\ge 0`$. The case $`Q\ge k`$ is the next item.

**9.3 Size of $`z`$.**

(a) Let $`Q\ge k`$. Then $`\zeta\ge\frac67\delta i`$ and $`z\ge\frac57\delta v`$. *Proof.* We have

```math
\zeta'=\delta Q(s-ru_0)+(k-\dot h)i+r(Q-k)\dot u_0-(c-h)\zeta .
```

As long as $`z\ge 0`$, $`\dot h\le h`$, and $`\Phi=\zeta-\frac67\delta i`$ has $`\Phi(0)=\delta Q/7`$ and

```math
\Phi'+(c-h)\Phi\ \ge\ \delta Q\big(\tfrac s7-ru_0\big)+\tfrac67\delta r(Q-k)u_0+(k-h)i .
```

If $`h\le k`$ this is $`\ge 0`$. If $`h>k`$ use $`h\le Q`$ and $`i\le Q`$. Divided by $`\delta Q`$, with $`\delta r\ge Q`$, the right side is at least

```math
r\big[\tfrac{10}7-u_0\big]-\tfrac rQ(Q-k)\big(1-\tfrac67u_0\big)\ \ge\ r\big(\tfrac{10}7-1-\tfrac17\big)>0
```

for $`\alpha=1`$, and the same bound holds for $`\alpha=0`$. Next, $`\Psi=z-\frac57\delta v`$ satisfies $`\Psi'+(d-2h)\Psi\ge\delta i/7-hv\ge 0`$, since $`v\le i/(9r)`$, $`h\le Q`$ ($`\alpha=1`$) and $`h\le r`$ ($`\alpha=0`$). $`\Psi>0`$ for small $`a>0`$, so $`z`$ cannot reach $`0`$ first.

(b) Let $`k/2\le Q<k`$. Then $`z\ge 0.8\,\delta v`$. *Proof.* $`\Psi=z-0.8\,\delta v`$ satisfies $`\Psi'+(d+k-2h)\Psi\ge\delta(Qu_0-0.8i)+(k-h)(1-0.8\delta)v`$, and $`i\le Qu_0(1+\frac29)`$, so $`Qu_0\ge\frac9{11}i`$.

**9.4 $`-k\,h/h^*\le\lambda'\le k+1.21h^*`$.** We have $`\lambda'=k+q(L-\lambda)`$. With $`w(t)=e^{-ct}x_0(a-t)/x_0(a)`$ and $`W=\int_0^aw=1/q`$, $`\lambda=\frac1W\int w\,[kt+L(a-t)]\,dt`$ with $`L`$ increasing, so

```math
\lambda'\ge k\,j,\qquad j=1-\int t\,w\,\big/\,W^2 .
```

Here $`1\le x_0(a-t)/x_0(a)\le e^{rt}`$ ($`x_0'\le 0`$ since $`x_0''=-Dx_0'+sp'`$). Use units with $`c=1`$ and put $`x=ca`$, $`\Delta=r/c\le 0.1`$.

- For $`x\le 1.59`$: $`\int_0^tw\ge 1-e^{-t}\ge t/2`$, so $`W^2\ge\int tw`$ and $`j\ge 0`$.
- In general $`W^2\ge 2W-1`$, so $`W^2-\int tw\ge\int(2-t)w-1`$. This is at least $`(x-1)e^{-x}`$ for $`1\le x\le 2`$, and for $`x\ge 2`$ it is at least

```math
e^{-2}-\int_2^x(t-2)e^{-(1-\Delta)t}dt\ \ge\ -e^{-2}\Big(\frac{e^{2\Delta}}{(1-\Delta)^2}-1\Big).
```

With $`W\ge 1-e^{-2}`$ and convexity in $`\Delta`$: $`j\ge-0.92\Delta`$.

Also $`h(a)\ge 2\Delta h^*`$ for $`ca\ge 2`$. *Proof.* $`J:=Qs+r(k-Q)u_0`$ lies in an interval $`[J_1,J_2]`$ with $`J_1\ge 0.9J_2`$ and $`J_1\ge 0.9Qs`$. By $`0\le h\le r`$ and (9.0), with $`c'=c-r`$ and $`d'=d-r`$,

```math
v(a)\ \ge\ J_1\,\big(1*e^{-c\,\cdot}*e^{-d\,\cdot}\big)(2/c)=\frac{J_1\kappa(y)}{c^2},\quad y=\frac dc,\quad \kappa(y)=\int_0^2e^{-yt}\big(1-e^{-(2-t)}\big)dt,\qquad \sup v\le\frac{Q}{\max(c',d')}+\frac{J_2}{c'd'} .
```

$`y\kappa(y)`$ is increasing, $`\kappa`$ is decreasing, $`\kappa(1)=1-3e^{-2}=0.594`$ (rounded), and $`y\ge s/c\ge 10\Delta`$. The two quotients are at least $`4.8\Delta`$ and $`4.3\Delta`$, so $`h\ge 2.2\Delta h^*`$.

So $`\lambda'\ge-k\,h/h^*`$. For the upper bound, $`y_0=\dot u_0/u_0`$ has $`y_0'=-(s/u_0)y_0+\dot h\le-sy_0+h^*`$, so $`L'=sy_0/u_0\le 1.1h^*`$ and $`q(L-\lambda)\le 1.1h^*(1-j)\le 1.21h^*`$.

**9.5 Counting.** By section 1 and (0.1) (for $`\gamma=0`$ the second component of the map $`G`$ of section 0 is $`0`$), the nontrivial solutions are the points $`(Y,k)>0`$ with $`f_1=f_2=1`$, where

```math
f_1=a_{11}+a_{12}\frac kY=\frac{F-\langle x_0p^m\rangle}{F_+},\qquad f_2=\frac{m\,E_N[h]}{k}.
```

On a ray $`k/Y=C`$ the functions $`p,x_0,\eta,\omega`$ decrease strictly (9.5a, all parameters). So $`f_1`$ does too, from $`a_{11}(0)+C\,a_{12}(0)`$ to a limit below $`1`$ (because $`x_0,p\ge e^{-ra}`$). So $`\{f_1=1\}`$ is one $`C^1`$ curve over an interval of slopes $`C`$, namely all $`C>\max(0,(1-a_{11}(0))/a_{12}(0))`$; on the other rays $`f_1<1`$ and there is no solution. At fixed $`Y`$, $`f_1`$ increases with $`k`$ ($`x_0`$ and $`p`$ decrease, 9.5a), and both derivatives of $`f_1`$ are nonzero. Hence, in the coordinates $`(Y,C)`$, $`Y`$ increases with $`C`$ along the curve.

If at every solution $`f_2`$ decreases strictly on the ray and in $`k`$, then along the curve $`f_2`$ decreases strictly in $`C`$ at every solution, so $`f_2=1`$ at most once. It remains to show

```math
T:=E_N[h-\dot h]+\mathrm{Cov}_N(h,\lambda+mG)>0\ \text{ at every solution, for }\alpha=1\text{ and }\alpha=0,
```

where $`T=-\bar h\,\dot f_2/f_2`$ and $`\bar h:=E_N[h]=k/m`$.

**9.5a Lemma ($`\gamma=0`$, all rates).** Let $`r,b,k>0`$, $`s\ge 1`$ and $`0<Q<r`$, with no relation between them and without assuming that $`(Y,k)`$ is a solution. Then for every $`a>0`$ the numbers $`p(a)`$, $`x_0(a)`$ and $`\eta(a)`$ have strictly negative derivatives (i) along the ray $`(Y,k)\to(tY,tk)`$, and (ii) in $`k`$ at fixed $`Y`$.

*Proof. Step 1, renewal form.* Here $`p=x_0+x_1+x_2`$, so the site equations of section 0 are

```math
x_0'=-rx_0+s(x_1+x_2),\quad x_1'=Rx_0-(s+k)x_1,\quad x_2'=Qx_0+kx_1-(s+b)x_2,\quad x(0)=(1,0,0).
```

Write $`e_c:=e^{-ca}`$ and $`*`$ for convolution on $`[0,a]`$. Variation of constants gives

```math
\begin{aligned}
x_1&=R\,e_{s+k}*x_0,\qquad x_2=e_{s+b}*(Qx_0+kx_1)=(Q\,e_{s+b}+kR\,e_{s+b}*e_{s+k})*x_0,\\
\eta&=e_{s+k}*x_0,\qquad x_0=e_r+s\,e_r*(x_1+x_2).
\end{aligned}
```

As $`(e_{s+b}*e_{s+k})(t)=e^{-st}(e_b*e_k)(t)`$, this reads $`x_1+x_2=r\,w*x_0`$ with

```math
w(t)=e^{-st}W(t),\qquad W=\frac Rr B+\frac Qr e^{-bt},\qquad B(t)=e^{-kt}+\int_0^tk\,e^{-ky}e^{-b(t-y)}dy, \qquad (9.5.1)
```

and therefore

```math
x_0=e_r+V*x_0,\quad V:=rs\,e_r*w,\qquad p=x_0+r\,w*x_0,\qquad \eta=e_{s+k}*x_0. \qquad (9.5.2)
```

Clearly $`0<B\le 1`$ (since $`e^{-b(t-y)}\le 1`$), so $`0<w\le 1`$, and $`V>0`$ for $`t>0`$.

*Step 2, the series.* On $`[0,T]`$ we have $`V\le rsT`$. Iterating (9.5.2) gives $`x_0=\sum_{j<J}V^{*j}*e_r+V^{*J}*x_0`$, and $`V^{*j}*g\le(rsT)^jT^j/j!`$ for $`0\le g\le 1`$. So $`x_0=\sum_{j\ge 0}V^{*j}*e_r`$ uniformly on $`[0,T]`$. In the same way, if $`g`$ is continuous and $`y=g+V*y`$, then $`y=\sum_jV^{*j}*g`$ (uniform convergence, $`g`$ bounded). As $`V>0`$ for $`t>0`$,

```math
g<0\ \text{on}\ (0,T]\ \text{ implies }\ y<0\ \text{on}\ (0,T]. \qquad (9.5.3)
```

*Step 3, $`w`$ falls.* Substitute $`y=\zeta/k`$ in $`B`$:

```math
B(t)=\int_0^\infty e^{-\zeta}\exp\!\big(-b(t-\zeta/k)^+\big)d\zeta .
```

For $`t>0`$ the integrand exceeds $`e^{-\zeta}e^{-bt}`$ for every $`\zeta>0`$, so $`B(t)>e^{-bt}`$. The integrand is continuous in $`k`$ and piecewise $`C^1`$, and

```math
\partial_kB(t)=-\int_0^{kt}e^{-\zeta}\,\frac{b\,\zeta}{k^2}\,e^{-b(t-\zeta/k)}\,d\zeta<0 .
```

$`W`$ depends on $`(Q,k)`$ ($`r,b`$ fixed, $`R=r-Q`$), with $`\partial_QW=(e^{-bt}-B)/r<0`$ and $`\partial_kW=(R/r)\partial_kB<0`$. In case (i) the dot of this section ($`\alpha=1`$) gives $`\dot k=k`$ and, since $`Q=rY/(1+Y)`$, $`\dot Q=QR/r>0`$. In case (ii) (the operator $`k\partial_k`$) $`\dot k=k`$ and $`\dot Q=0`$. In both cases $`\dot w(t)=e^{-st}(\dot Q\,\partial_QW+\dot k\,\partial_kW)<0`$ for $`t>0`$.

*Step 4.* The site system is linear with coefficients that are smooth in the parameters. So $`x_0,p,\eta`$ and $`w`$ are smooth in them, jointly with $`a`$, and (9.5.2) can be differentiated:

```math
\dot x_0=\dot V*x_0+V*\dot x_0,\qquad \dot V=rs\,e_r*\dot w<0\ \text{ for } t>0 .
```

As $`x_0>0`$, $`g:=\dot V*x_0<0`$ on $`(0,T]`$, and (9.5.3) gives $`\dot x_0<0`$. Then $`\dot p=\dot x_0+r\,\dot w*x_0+r\,w*\dot x_0<0`$. Finally $`\dot\eta=(e_{s+k})^{\boldsymbol\cdot}*x_0+e_{s+k}*\dot x_0<0`$, because $`\dot k\,\partial_ke^{-(s+k)t}=-kt\,e^{-(s+k)t}`$. QED

*Test.* [checks/check_mono.py](checks/check_mono.py): the formulas (9.5.1) and (9.5.2) as exact power series, the signs from the site system alone, and $`f_1`$ itself.

**9.6 Identity.** At a solution $`E_N[q]=\Lambda=s+1+2k`$ by (0.2). Put $`S(a)=\int_a^\infty N(h-\bar h)`$ and $`U(a)=\int_a^\infty N(\Lambda-q)`$. The equation $`N'=N(q-s-k-1-mh)`$ gives $`N=mS+U`$. Partial integration gives

```math
T\,I_N=\int S\,(\lambda'+mh)\,da+\int U\,(h-\dot h)\,da . \qquad (9.2)
```

$`U\ge 0`$: we have $`q'=q(k-r+s/u_0-q)`$ and $`s/u_0\le D`$, so $`q'/q\le-1-k<0`$ where $`q=\Lambda`$. So $`q`$ crosses $`\Lambda`$ once, downward, and $`U(0)=N(0)-mS(0)=0`$.

$`\lambda'+mh\ge 0`$ by 9.4, since $`k/h^*=m\bar h/h^*\le m`$. Also $`h-\dot h=bz>0`$. Where $`S<0`$, $`U=N+m|S|\ge N`$. So $`T>0`$ if $`S\ge 0`$, and otherwise it is enough that

```math
\int_{S<0}|S|\,(k+1.21h^*+mh)\ <\ \int_{S<0}N\,b\,z . \qquad (9.3)
```

If $`h`$ is nondecreasing, then $`S\ge 0`$. Put $`h_\infty:=\lim h`$ ($`-h_\infty`$ is the dominant eigenvalue of the site matrix), $`M:=mh_\infty`$ and $`\bar u:=s/(D-h_\infty)=\lim u_0`$.

**9.7 The case $`Q\ge k`$.** $`(u_0',v')`$ solves a cooperative linear system ($`u_0''=-(D-h)u_0'+h'u_0`$, $`v''=(Q-k)u_0'-(d+k-2h)v'`$) and starts at $`(-r,Q)`$. So either $`h`$ increases for ever (then $`S\ge 0`$), or it increases and then decreases, with $`u_0'<0`$ throughout. In the second case let $`\epsilon=v-v_\infty`$ and $`e_0=u_0-\bar u\ge 0`$:

```math
\epsilon'=(Q-k)e_0-(d+k-h-h_\infty)\epsilon,\qquad e_0'=-(D-h_\infty)e_0+b\,\epsilon\,u_0,
```

with $`e_0(0)\le r/D\le 1/11`$, $`v_\infty\ge\frac{10}{11}Q/(d+k-h_\infty)`$ and $`h,h_\infty\le r`$. At the maximum this gives $`h^*\le 1.1125h_\infty`$. Integrating, $`\int e_0\le(r/D+r\int e_0)/s`$, so $`\int e_0\le 1.12\,r/s^2`$ and

```math
\int(h-h_\infty)^+\le 1.54\,\frac r{s^2}\,h_\infty .
```

$`S`$ rises while $`h<\bar h`$ and falls while $`h>\bar h`$. So $`S<0`$ only if $`\bar h>h_\infty`$, on a half-line $`[A_0,\infty)`$ on which $`h\ge h_\infty`$. There $`|S|\le(\bar h-h_\infty)\int_a^\infty N`$, and $`M\le k\le Q`$.

- $`N=e^{-a}e\,p^{m+1}`$. To the right of its maximum $`e`$ drops by a factor at least $`9/11`$ and the rest decays at a rate at most $`1+(m+1)h^*\le 1+2.225M`$. So $`\sup N\le 2.72(1+M)I_N`$ and $`\bar h-h_\infty\le 1.54\cdot2.72\,(1+M)(r/s^2)h_\infty`$.
- We have

```math
\int_{A_0}^\infty\!\!\int_a^\infty N=\int_{A_0}^\infty(a-A_0)N\ \le\ 1.223\Big(\frac1{1+M}+\frac1c\Big)\int_{A_0}^\infty N\ \le\ \frac{2.45}{1+M}\int_{A_0}^\infty N .
```

  This uses 9.1(f) for $`e`$, the decay rate at least $`1+M`$ of $`e^{-a}p^{m+1}`$, a monotone likelihood ratio ($`t/(1-e^{-ct})`$ increases) and $`1+M\le s+k`$.
- $`k+1.21h^*+mh\le(1.1125+1.35+1.1125)M\le 3.58M`$.

The left side of (9.3) is at most $`1.54\cdot2.72\cdot2.45\cdot3.58\,(r/s^2)Mh_\infty\int N=36.8\,(r/s^2)Mh_\infty\int N`$. The right side is at least $`\frac57(Q/r)h_\infty\int N`$. The quotient is at most $`51.6\,(r/s)^2M/Q\le 0.52`$. So $`T>0`$.

**9.8 The case $`Q<k`$.** $`f:=bx_2-h_\infty p`$ and $`g:=x_0-\bar up`$ satisfy $`f'=-\alpha_*f-b(k-Q)g`$ and $`g'=-Dg+\bar uf`$, with $`\alpha_*=d+k-h_\infty`$, $`f(0)=-h_\infty`$ and $`f'(0)=bQ`$. So $`h-h_\infty=f/p`$ and

```math
f=h_\infty e^{-\nu_1a}\Big[-\cos(\varpi a)+\varepsilon\,\frac{\sin(\varpi a)}{\varpi}\Big],
```

```math
\nu_1=\frac{\alpha_*+D}2,\quad d_0=\frac{\alpha_*-D}2,\quad \varpi^2=\nu^2-d_0^2,\quad \nu^2=b(k-Q)\bar u,\quad \varepsilon=\tau_0-\nu_1,\quad \tau_0=\frac{bQ}{h_\infty}
```

(with $`\varpi=i\kappa`$, $`\kappa\ge 0`$, if $`\varpi^2\le 0`$). The equilibrium equation $`\alpha_*h_\infty=b[k+(Q-k)\bar u]`$ reads

```math
\nu^2=bk-\alpha_*h_\infty . \qquad (9.4)
```

Put $`A=\nu_1-h_\infty`$, $`G_s=s+(b+k)/2`$ and $`w=r-h_\infty>0`$.

(a) *Shape.* As long as $`f<0`$, $`y=(\log(-f)+\nu_1a)'`$ satisfies $`y'=-\varpi^2-y^2`$ and $`y(0)=-\varepsilon`$, and $`h'`$ has the sign of $`\nu_1-y-h`$. If $`y`$ decreases, $`\nu_1-y-h`$ cannot reach $`0`$ first (there $`h'=0`$ and $`(\nu_1-y)'>0`$). If $`y`$ does not decrease, then $`\varpi^2\le 0`$, $`|\varepsilon|\le\kappa`$, $`y\le\kappa`$, and $`\nu_1-\kappa>h_\infty>h`$ (dominant eigenvalue). So $`h`$ increases while $`f<0`$. If $`\varpi^2\le 0`$ and $`\varepsilon\le\kappa`$, then $`f<0`$ for ever and $`S\ge 0`$. The remaining cases are $`\varpi^2>0`$, and $`\varpi^2\le 0`$ with $`\varepsilon>\kappa`$. In both let $`a^*`$ be the first zero of $`f`$, and $`M_1^2=\varpi^2+\varepsilon^2>0`$.

(b) We have

```math
\varpi^2=\frac{(b+k)w}2-\frac{(b-k)^2}4-\frac{(h_\infty+r)^2}4-h_\infty(s-h_\infty)\ \le\ \frac{r(b+k)}2-\frac{(b-k)^2}4,
```

$`A=G_s+(r-3h_\infty)/2\ge G_s-r\ge 0.9G_s`$, and $`\varpi^2/A^2\le w/(4(s+r/2-3h_\infty/2))\le 1/42`$, that is $`A\ge 6.48\varpi`$.

(c) If $`\varepsilon>0`$, then $`\varepsilon<\min(k,r)/2`$ and $`M_1^2\le bk`$. *Proof.* Put $`P=b-h_\infty`$, $`K=k-h_\infty`$, $`y_1=sh_\infty/w`$ and $`w_1=w+\nu^2/y_1`$. Then (9.4) reads $`PK=y_1w_1`$. Moreover $`2d_0=P+K-w`$, $`\varepsilon=d_0-\nu^2/y_1`$ and $`M_1^2=\nu^2[1-(d_0+\varepsilon)/y_1]`$. So $`M_1^2<\nu^2\le bk`$, and $`M_1^2>0`$ means $`P+K<y_1+w_1`$; with equal products, $`P`$ and $`K`$ lie strictly between $`y_1`$ and $`w_1`$. Suppose $`w_1<y_1`$. Then $`P<y_1`$. The condition $`Q\le r`$ reads $`K\le w+(\nu^2/y_1)(y_1+h_\infty)/(P+h_\infty)`$, and this is less than $`(y_1/P)(w+\nu^2/y_1)=K`$, a contradiction. So $`y_1\le w_1`$, and $`2\varepsilon<y_1-\nu^2/y_1\le\min(w,y_1)`$ with $`y_1\le K<k`$.

(d) *Overshoot.* Before $`a^*`$, $`h\le h_\infty`$, so $`p\ge e^{-h_\infty a}`$. We use $`|\sin(\varpi x)|/\varpi\le x`$ and $`\sinh(\kappa x)/\kappa\le xe^{\kappa x}`$. After $`a^*`$,

```math
|h-h_\infty|\le W_1h_\infty,\qquad W_1:=\frac{1.01\,M_1e^{-Aa^*}}{e\,(A-\kappa)} .
```

(In this formula $`e`$ is Euler's number.) The factor $`1.01`$ covers $`\exp(\int_{a^*}(h-h_\infty)^+)`$ (continuation argument, $`h_\infty\le r\le A/9`$). Claim: $`W_1\le 0.0132\,k/G_s`$, and $`Aa^*\ge 7.9`$.

- $`\varepsilon\le 0`$ (then $`\varpi^2>0`$): $`a^*\ge\pi/(2\varpi)`$, $`Aa^*\ge 6.48\pi/2\ge 10.17`$, $`|\varepsilon|\le\nu_1\le\frac{10}9A`$, $`M_1\le 1.13A`$ and $`W_1\le 0.43e^{-A\pi/(2\varpi)}`$. For $`k\ge 0.0013G_s`$ use $`Aa^*\ge 10.17`$. For smaller $`k`$, $`\varpi\le\sqrt{bk}\le G_s\sqrt{2k/G_s}`$, so $`W_1\le 0.43e^{-0.99/\sqrt x}`$ with $`x=k/G_s`$, far below $`0.0132x`$.
- $`\varepsilon>0`$, $`\varpi^2>0`$: $`a^*=\arctan(\varpi/\varepsilon)/\varpi`$ is decreasing in $`\varpi`$ and in $`\varepsilon`$, so $`Aa^*\ge 6.48\arctan(18/6.48)\ge 7.9`$ and $`W_1\le 0.42\sqrt{b/k}\,(k/G_s)e^{-Aa^*}`$. If $`b\le 100k`$: $`4.2e^{-7.9}<0.0132`$. If $`b>100k`$: (b) gives $`b\le 2.07r`$ and $`G_s\ge 4.8b`$; $`\varepsilon<k/2`$ and $`\varpi\le\sqrt{bk}`$ give $`a^*\ge(\pi/4)/\sqrt{bk}`$ and $`Aa^*\ge 3.3\sqrt{b/k}`$.
- $`\varpi^2\le 0`$: $`\kappa<\varepsilon<\min(k,r)/2`$, $`a^*\ge 1/\varepsilon`$, $`Aa^*\ge 18`$ and $`M_1\le k/2`$.

In all cases also $`W_1\le 2\cdot10^{-4}`$. For $`\varepsilon\le 0`$ it is at most $`0.43e^{-10.17}`$. For $`\varepsilon>0`$, $`\varpi^2>0`$ it is at most $`0.42(\sqrt{bk}/G_s)e^{-7.9}`$ with $`\sqrt{bk}\le G_s`$. For $`\varpi^2\le 0`$ it is smaller.

(e) *Where $`S<0`$.* If $`\bar h\le(1-W_1)h_\infty`$, then $`S\ge 0`$ everywhere ($`h`$ increases up to $`a^*`$, afterwards $`h\ge\bar h`$). Otherwise $`S(a)<0`$ implies $`h\ge(1-W_1)h_\infty`$ on $`[a,\infty)`$, and $`|S(a)|\le 2W_1h_\infty\int_a^\infty N`$, because $`\bar h\le(1+W_1)h_\infty`$. Also $`a\ge a_e:=a^*-0.37/A`$: we have

```math
\int_0^{a^*}(h_\infty-h)\le h_\infty\Big(\frac1A+\frac{(\nu_1-\tau_0)^+}{A^2}\Big)\le 0.235,
```

so $`p\le 1.27e^{-h_\infty a}`$, and at $`a_e`$

```math
1-\frac h{h_\infty}\ \ge\ 0.78\cdot0.369\,e^{0.37}\,\frac{M_1}A\,e^{-Aa^*}\ >\ W_1
```

($`0.416`$ against $`0.394`$). So $`Aa\ge 7.5`$ there.

(f) $`z\ge 0.18(k/G_s)v`$ for $`a\ge a_e`$. For $`Q\ge k/2`$ this follows from 9.3(b) ($`0.8Q/r\ge 4k/G_s`$). For $`Q<k/2`$: $`k-h\ge 4k/9`$ by 9.1(e), so by (9.1)

```math
z(a)\ge\frac{4k}9\int_0^{4/A}e^{-(d+k)t}v(a-t)\,dt .
```

Here $`d+k\le 2G_s`$ and $`d+k\ge 0.95A`$, and for $`Aa'\ge 3.5`$ we have $`h(a')/h_\infty\ge 1-(1+(\nu_1-\tau_0)^+a')e^{-Aa'}\ge 0.85`$. The product is $`0.222\cdot0.85\cdot0.977>0.18`$.

(g) $`c\ge 0.84G_s`$, since $`(b-k)^2/4\le r(G_s-s)+r^2/4`$ by (b) and (c). So $`ca\ge 5.9`$ for $`a\ge a_e`$, and $`\int_a^\infty N\le 1.23N/(1+(1-W_1)M)`$ as in 9.7. On $`S<0`$: $`M\le k/(1-W_1)`$, $`k\le(1+W_1)M`$, and $`k+1.21h^*+mh\le 3.25k`$, as $`W_1\le 2\cdot10^{-4}`$ by (d). The left side of (9.3) is at most

```math
2W_1\cdot3.25\cdot1.23\cdot1.002\,h_\infty\!\int\!N\ \le\ 8.1W_1h_\infty\!\int\!N\ \le\ 0.107\,\frac k{G_s}\,h_\infty\!\int\!N,
```

and the right side is at least $`0.179(k/G_s)h_\infty\int N`$. So $`T>0`$. QED

*Remarks.* The range contains parameters with $`R_0>1`$ for every $`n`$; [checks/check_range2.py](checks/check_range2.py) lists some. The constant $`10`$ is not optimal. Programs: [checks/check_range.py](checks/check_range.py) (9.1-9.4, 9.7 and 9.8 along trajectories) and [checks/check_range2.py](checks/check_range2.py) ((9.2), (9.3), $`T>0`$ and the count, at actual solutions). They test sampled points and support the hand proof. They do not replace it.

## 10. Corollary (small recovery rate)

**Corollary.** Fix $`\rho,\beta>0`$, $`\sigma\ge 0`$ and a real $`n\ge 2`$ with $`R_0\ne 1`$ at $`\gamma=0`$. There is $`\gamma_0>0`$, not quantified, such that for $`0\le\gamma<\gamma_0`$: if $`R_0<1`$ only the trivial solution exists; if $`R_0>1`$, and $`n=2`$, or $`n\ge 3`$ and $`\rho F\le\sigma+\mu`$ (section 12), or $`n\ge N_0`$ (section 13), then exactly one nontrivial solution exists.

*Proof.* (4.35) is $`E=G(E;\gamma)`$ with the map $`G`$ of section 0, which is $`C^1`$ in $`(E,\gamma)`$ up to $`\gamma=0`$ on the compact set $`C`$ of section 2 (and on a neighbourhood in $`E`$). Nontrivial solutions for $`\gamma\to 0`$ have limit points among the solutions at $`\gamma=0`$. The limit $`0`$ is excluded: $`v=A(E)v`$, $`v>0`$, would give $`A(0)`$ the eigenvalue $`1`$ with a nonnegative eigenvector, so $`R_0=1`$. For $`R_0<1`$ Theorem 3 leaves no other limit. For $`R_0>1`$ the limit is the one nontrivial solution $`E_0`$. At $`\gamma=0`$ the second component of $`G`$ is identically $`0`$, so $`\det(I-DG)`$ at $`E_0`$ is that of the $`(F_+,L)`$ block. This is nonzero: by section 6(c) for $`n=2`$; otherwise by 9.5 with $`T>0`$ for $`\alpha=1`$ and $`\alpha=0`$ from sections 12 and 13, because $`f_1`$ decreases strictly along rays and $`f_2`$ along the curve $`f_1=1`$, both with nonzero derivative, so $`\nabla f_1`$ and $`\nabla f_2`$ are independent. The implicit function theorem gives one solution near $`E_0`$ for small $`\gamma`$. QED

## 11. Theorem 7 (many partners)

**Theorem 7.** Let $`\gamma=0`$. Fix $`\rho>0`$, $`\sigma\ge 0`$ and $`\kappa>0`$, and put $`\beta=\kappa/(n-1)`$.

(i) The limit problem $`n\to\infty`$ has at most one nontrivial solution: exactly one if $`R_0^\infty:=\lim R_0>1`$, none if $`R_0^\infty\le 1`$. There is no restriction on $`\rho,\sigma,\kappa`$.

(ii) If $`R_0^\infty\ne 1`$ there is $`n_0(\rho,\sigma,\kappa)`$, not estimated, such that the statement of the conjecture holds for every real $`n\ge n_0`$. The number $`n_0`$ can be chosen uniform on compact sets of $`(\rho,\sigma,\kappa)`$ that avoid $`R_0^\infty=1`$.

**11.1 An adjoint identity (all $`n`$, all parameters, $`\gamma=0`$).** The notation is that of section 9. Let $`B=1+c=1+s+k`$, $`\Lambda=B+k`$ and

```math
M_1(a)=\int_0^\infty e^{-Bt}\Big(\frac{p(a+t)}{p(a)}\Big)^mdt,\qquad\text{so}\quad M_1'=(B+mh)M_1-1 .
```

From $`N'/N=-B+q-mh`$ and $`(\log x_0)'=-D+s/u_0`$: $`(NM_1)'=N(qM_1-1)`$, $`L'=s\dot u_0/u_0^2`$ and $`\lambda'=k+q(L-\lambda)`$. $`NM_1`$ and $`NM_1\lambda`$ vanish at $`0`$ and at infinity, and so

```math
E_N[qM_1]=1,\qquad E_N[\lambda]=E_N[M_1(k+Lq)],\qquad m\,E_N[h\lambda]=E_N[k+Lq]-B\,E_N[\lambda],
```

the last one from $`\int(N\lambda)'=0`$. At a solution $`m\bar h=k`$, hence $`E_N[q]=\Lambda`$ and

```math
m\,\mathrm{Cov}_N(h,\lambda)=E_N[(k+Lq)(1-\Lambda M_1)]=k\,\mathrm{Cov}_N(q,M_1)+E_N[Lq(1-\Lambda M_1)]. \qquad (11.1)
```

**11.2 Proposition (all $`n\ge 2`$).** If at a solution, for $`\alpha=1`$ and $`\alpha=0`$, $`h`$ is nondecreasing, $`\dot v\ge 0`$, $`\dot u_0\ge 0`$ and $`E_N[h-\dot h]>0`$, then $`T>0`$.

*Proof.* If $`h`$ is nondecreasing, then $`p(a+t)/p(a)=\exp(-\int_a^{a+t}h)`$ is nonincreasing in $`a`$, so $`M_1`$ is nonincreasing. $`q`$ passes the value $`\Lambda=E_N[q]`$ exactly once, at $`a_q`$ say, and downward (9.6, which uses only $`s/u_0\le D`$). So

```math
\mathrm{Cov}_N(q,M_1)=E_N[(q-\Lambda)(M_1-M_1(a_q))]\ge 0 .
```

$`L\ge 0`$ is nondecreasing and $`1-\Lambda M_1`$ is nondecreasing. With respect to the weight $`Nq`$ the mean of $`1-\Lambda M_1`$ is $`(E_N[q]-\Lambda E_N[qM_1])/\Lambda=0`$, so $`E_N[Lq(1-\Lambda M_1)]\ge 0`$ by Chebyshev's inequality. $`G=\int\dot h`$ is nondecreasing, so $`\mathrm{Cov}_N(h,G)\ge 0`$. Then $`T\ge E_N[h-\dot h]>0`$. QED

**11.3 The limit problem.** A solution has $`k=mE_N[h]\le mb=\kappa`$ and $`F_-=\langle x_0p^m\rangle\ge 1/(1+r+\kappa)`$. So all solutions stay in one compact set $`\mathcal C`$ of $`(Y,k)`$ that does not depend on $`n`$. As $`b=\kappa/m\to 0`$ we have $`p\to 1`$ and $`p^m\to\Pi:=\exp(-\int h)`$, where $`h`$ now denotes $`\kappa v`$ (the limit of $`mbv`$), $`x_j=u_j`$, and the site equations become explicit:

```math
u_0=\frac{s+re^{-Da}}D,\quad v'=k+(Q-k)u_0-cv,\ v(0)=0,\quad \eta=e_c*u_0,\quad N=e^{-a}\eta\,\Pi,\quad f_1=\frac{F_-\langle u_0\Pi\rangle}{F_+},\quad f_2=\frac{E_N[h]}k .
```

Note that $`u_0`$ does not depend on $`Y`$ and $`k`$. 11.1 and 11.2 hold with $`m=1`$, $`L=0`$ (as $`\dot u_0=0`$) and $`T=E_N[h-\dot h]+\mathrm{Cov}_N(h,\lambda+G)=-\bar h\,\dot f_2/f_2`$. The hypotheses hold for all parameters with $`0<Q<r`$ and $`k>0`$:

- $`\dot v'=\theta Qu_0+k\,u_1-c\dot v`$ with $`u_1=1-u_0-v=R\,e_c*u_0>0`$. So $`\dot v>0`$.
- $`z'=\delta Qu_0+kv-cz`$. So $`z>0`$ and $`h-\dot h=\kappa z>0`$.
- $`h`$ is increasing. We have $`v'(0)=Q`$ and $`v''=(k-Q)re^{-Da}-cv'`$. For $`Q\le k`$ the source is $`\ge 0`$. For $`Q>k`$ we have $`k<Q<r`$, $`D-c=r-k>0`$ and $`v'=[k(r-Q)e^{-ca}+r(Q-k)e^{-Da}]/(r-k)>0`$.

So $`T>0`$ for $`\alpha=1`$ and $`\alpha=0`$ at every solution, for every $`r,s,\kappa>0`$.

The counting is as in 9.5. By the limit of (0.1), $`f_1=\frac1{1+D}\int e^{-a}(h/F_+)(s+u_0)\Pi`$. Since $`kR/Q=k/Y=C`$, $`h/F_+=\rho\kappa\,[e_s*u_0+C\,e_s*e_c*u_0]`$. On a ray $`k=CY`$ both this and $`\Pi`$ decrease strictly, so $`f_1`$ decreases strictly on rays. At fixed $`Y`$ it increases strictly with $`k`$, because $`\Pi`$ decreases. Its limit for $`Y\to\infty`$ on a ray is less than $`1`$, as $`\langle u_0\Pi\rangle\ge(s/D)/(1+\kappa)`$. So $`\{f_1=1\}`$ is one $`C^1`$ curve $`Y(C)`$, with $`Y`$ increasing in $`C`$, over an interval of slopes, and $`f_2`$ has a strictly negative derivative along it at every point with $`f_2=1`$. So there is at most one solution. In the coordinates (ray derivative, $`k\partial_k`$) the derivative matrix of $`(f_1,f_2)`$ has the signs

```math
\begin{pmatrix}-&+\\-&-\end{pmatrix},\qquad\text{with determinant}>0:\ \text{the solution is nondegenerate.} \qquad (11.2)
```

**11.4 Transfer.** Put $`\epsilon=1/m`$. Then $`(f_1,f_2)`$ and the $`2\times2`$ matrix $`A(E)`$ of section 1 (in the unknowns $`F_+,k`$) extend to $`C^1`$ functions of $`(\epsilon,Y,k,\rho,\sigma,\kappa)`$ up to $`\epsilon=0`$: $`A(E)`$ on all of $`\mathcal C`$, and $`(f_1,f_2)`$ on the part $`Y,k>0`$ of $`\mathcal C`$. (The function $`f_1`$ contains $`k/Y`$. Limit points of solutions with exactly one zero coordinate are excluded, because $`v=A(E)v`$ and the entries of $`A`$ are positive.) Indeed, for bounded $`a`$, $`p=1-\epsilon\kappa\int x_2`$, and $`p^m=\exp(\epsilon^{-1}\log(1-\epsilon\kappa\int x_2))`$ is smooth in $`\epsilon`$. For the tails, $`p^m\le 1`$ and $`x_j\le 1`$, with parameter derivatives of polynomial growth in $`a`$, give the dominating function $`(1+a)^2e^{-a}`$. In $`f_2=E_N[mh]/k`$ the factor $`k`$ is removed as in section 1. As in section 10, solutions for $`\epsilon\to 0`$ cannot tend to $`0`$ when $`R_0^\infty\ne 1`$.

- $`R_0^\infty<1`$: then $`R_0<1`$ for large $`n`$, and Theorem 3 applies.
- $`R_0^\infty>1`$: then $`R_0>1`$ for large $`n`$, so a solution exists (Theorem 1). Solutions accumulate only at nontrivial solutions of the limit problem, so that problem has one, and by 11.3 only one. By (11.2) and the implicit function theorem there is exactly one solution for each large $`n`$. Compactness gives the uniformity.
- The limit problem with $`R_0^\infty\le 1`$: a nontrivial solution would be nondegenerate. So it would persist when $`\kappa`$ is lowered slightly (if $`R_0^\infty=1`$; $`R_0^\infty`$ increases strictly with $`\kappa`$) and then for large $`n`$, with $`R_0<1`$, against Theorem 3. QED

Program: [checks/check_limit.py](checks/check_limit.py) (the limit problem, and the approach to it as $`n`$ grows, at sampled rates).

## 12. Theorem 8 (three or more partners, slow pair formation)

**Theorem 8.** Let $`\gamma=0`$, let $`n\ge 3`$ be real, and let $`\rho F\le\sigma+\mu`$ (that is $`r\le s`$), with any $`\beta>0`$. Then $`R_0\le 1`$ gives only the trivial solution and $`R_0>1`$ gives exactly one nontrivial solution.

With Theorem 4 this covers every integer $`n\ge 2`$ for $`r\le s`$, and $`n=1`$ is Theorem 2. Only "at most one" is new here. The notation is that of sections 9 and 11, with $`H:=h_\infty`$, $`h^*:=\sup h`$, $`m=n-1\ge 2`$ and $`X:=Q-k`$. By 9.5 it is enough that $`T>0`$ at every solution for $`\alpha=1`$ and $`\alpha=0`$. Section 9.5 uses only that $`p,x_0,\eta`$ decrease on rays and in $`k`$, which holds for all parameters by 9.5a. The signs $`\dot v,\dot u_0\ge 0`$ are needed only at solutions, for $`T>0`$. The steps marked (all) hold without $`r\le s`$.

**12.0 Facts reused for $`r\le s`$.**

(a) $`h\le\max(Q,k)`$; $`s/D\le u_0\le 1`$, so $`u_0\ge\frac12`$; $`i\le ru_0`$ and $`(d-r)v\le i`$. Hence $`h\le i`$ and $`H<r`$. (The proofs in 9.1 use only $`r\le s`$.)

(b) $`\dot v,\dot u_0\ge 0`$ (9.2; for $`Q\ge k`$ (all), for $`Q\le k`$ the source $`s-ru_0`$ is $`\ge 0`$). So $`G\ge 0`$ and $`L\ge 0`$ are nondecreasing, and $`L\le G`$ ($`L=G-\dot u_0/u_0`$). For $`Q\le k`$, $`z\ge 0`$.

(c) (all) $`\eta/a=\int_0^1e^{-cat}x_0(a(1-t))dt`$ is nonincreasing, because $`x_0'\le 0`$.

(d) "At a solution" in 12.1 to 12.7 and in section 13 uses only $`f_2=1`$, that is $`mE_N[h]=k`$ (it gives $`E_N[q]=\Lambda`$). The equation $`f_1=1`$ is used in 9.5 only.

(e) The function $`M_1(a)`$ of 11.1 occurs in section 11 only. In 9.8, in 12.4 to 12.6 and in section 13, $`M_1=\sqrt{\varpi^2+\varepsilon^2}`$ is the number defined in 9.8(a).

**12.1 Crossing lemma (all).** At a solution let $`\dot v,\dot u_0\ge 0`$. Let $`\psi`$ be bounded and $`a'\ge 0`$, with $`h`$ and $`\psi`$ nondecreasing on $`[0,a')`$, $`\psi<0`$ on $`[0,a')`$, $`\psi\ge 0`$ on $`[a',\infty)`$ and $`E_N[\psi]\ge 0`$. Then $`E_N[\psi\lambda]\ge 0`$ and $`E_N[\psi G]\ge 0`$.

*Proof.* The second: $`E[\psi G]\ge G(a')E[\psi]`$. For the first let

```math
\chi(a)=\int_0^\infty e^{-Bt}\Big(\frac{p(a+t)}{p(a)}\Big)^m\psi(a+t)\,dt,\qquad \chi'=(B+mh)\chi-\psi .
```

As in 11.1, $`(N\chi)'=N(q\chi-\psi)`$ and $`(N\chi\lambda)'=N(-\psi\lambda+(k+qL)\chi)`$, so

```math
E[q\chi]=E[\psi]\ge 0,\qquad E[\psi\lambda]=k\,E[\chi]+E[qL\chi].
```

$`\chi\ge 0`$ on $`[a',\infty)`$. On $`[0,a')`$, $`\chi'=-\psi>0`$ where $`\chi=0`$. So $`\chi`$ changes sign at most once, from $`-`$ to $`+`$, at some $`a_M\le a'`$. If $`\chi\ge 0`$ everywhere we are done. Otherwise $`E[qL\chi]\ge L(a_M)E[q\chi]\ge 0`$. For $`E[\chi]`$: $`q`$ decreases while $`q>c`$, stays $`\le c`$ afterwards, and passes $`\Lambda=E[q]>c`$ exactly once, at $`a_q`$ (9.6).

- $`a_M\le a_q`$: $`(q-q(a_M))\chi\le 0`$ everywhere, so $`q(a_M)E[\chi]\ge E[q\chi]\ge 0`$.
- $`a_q<a_M`$: $`\chi`$ increases on $`[0,a_M]`$. Indeed $`\chi_1=\chi'`$ satisfies $`\chi_1'=(B+mh)\chi_1+(mh'\chi-\psi')`$, and the bracket is $`\le 0`$ on $`[0,a_M)`$, because $`\chi<0`$, $`h'\ge 0`$ and $`\psi'\ge 0`$ there (upward jumps of $`\psi`$ lower $`\chi_1`$). If $`\chi_1(a_0)\le 0`$ for some $`a_0<a_M`$, then $`\chi_1\le 0`$ on $`[a_0,a_M)`$, so $`\chi\le\chi(a_0)<0`$ up to $`a_M`$, against $`\chi(a_M)=0`$. Hence $`(q-\Lambda)(\chi-\chi(a_q))\le 0`$ everywhere, and $`\Lambda E[\chi]=E[q\chi]-E[(q-\Lambda)(\chi-\chi(a_q))]\ge 0`$. QED

*Consequence.* If $`h`$ increases up to a first point $`a'`$ with $`h(a')=\bar h`$, and $`h\ge\bar h`$ afterwards, then $`\psi=h-\bar h`$ gives

```math
T\ge E_N[h-\dot h]=b\,E_N[z]. \qquad (12.1)
```

**12.2 $`Q\ge k`$: $`\bar h\le H`$ (all; $`m\ge 2`$).** Either $`h`$ increases, or it increases and then decreases (9.7, any $`r,s`$). If it increases for ever the claim is clear. Suppose $`\bar h>H`$. Then $`H<k/m\le k/2`$. We have $`h-H=f/p`$ with $`f`$ as in 9.8 (valid for both signs of $`Q-k`$). For $`X>0`$

```math
f=He^{-\nu_1a}\Big[-\cosh(\kappa a)+(\tau_0-\nu_1)\frac{\sinh(\kappa a)}\kappa\Big],\qquad \kappa^2=\Big(\frac{\alpha_*-D}2\Big)^2+bX\bar u,
```

with one sign change at most, from $`-`$ to $`+`$. Now $`E_N[h-H]\,I_N=\int e^{-a}\eta p^{m-1}f=\int a\,\omega f`$, where $`\omega=e^{-a}p^{m-1}\eta/a`$ is nonincreasing. So the sign is $`\le 0`$ if $`\int_0^\infty af\le 0`$, that is $`2\nu_1\tau_0\le 3\nu_1^2+\kappa^2`$, that is

```math
(\tau_0-\alpha_*)(\alpha_*+D)\le D^2+bX\bar u . \qquad (12.2)
```

With $`K_1=k+X\bar u`$ the equilibrium gives $`b=(c-H)H/(K_1-H)`$, $`\alpha_*=(c-H)K_1/(K_1-H)`$, $`\tau_0=\alpha_*Q/K_1`$ and $`P_1:=\tau_0-\alpha_*=(c-H)X(1-\bar u)/(K_1-H)`$. Fix $`k,H,r,s`$ and let $`Q`$ vary in $`[k,r]`$. Then $`\bar u`$ is constant, $`P_1`$ increases with $`X`$, and

```math
X\frac d{dX}\log(P_1\alpha_*)=\frac{2(k-H)}{K_1-H}-\frac k{K_1}
```

has the sign of $`K_1(k-2H)+kH\ge 0`$. So $`P_1(\alpha_*+D)`$ is largest at $`Q=r`$, where $`(K_1-H)(D-H)=(r-H)(c-H)`$, $`P_1=r-k`$ and $`\alpha_*=c+Hs/(r-H)`$. There

```math
P_1(\alpha_*+D)=D^2-c^2+(r-k)\frac{Hs}{r-H}\le D^2-c^2+Hs\le D^2 .
```

So (12.2) holds and $`\bar h\le H`$, a contradiction. For $`Q=k`$, $`f=-He^{-\alpha_*a}`$ and $`h`$ increases. Hence (12.1) applies for $`Q\ge k`$.

**12.3 $`Q\ge k`$, $`r\le s`$: $`z>0`$ for $`a>0`$.** For $`Q=k`$ this is 12.0(b). Let $`Q>k`$ and $`j:=h^*-k`$. Then

```math
z'=\delta Qu_0-X\dot u_0+(k-h)v-(d+k-2h)z .
```

Let $`\Phi_1=\ell_1u_0+\ell_2v`$ with $`\ell_1=\delta Q/X`$ and $`\ell_2=-j/X`$. While $`z\ge 0`$ we have $`\dot h\le h`$, and $`\dot u_0\le\Phi_1`$ follows from $`\Phi_1(0)>0`$ and

```math
\Phi_1'+(D-h)\Phi_1=\ell_1s+\ell_2\,[k+Xu_0+(r-k)v-h]\ \ge\ u_0h .
```

While $`\dot u_0\le\Phi_1`$, $`z'+(d+k-2h)z\ge(h^*-h)v\ge 0`$, and $`z'(0)=\delta Q>0`$. So $`z>0`$ for ever. With $`\delta\ge Q/r`$ and $`s\ge r`$ it is enough that, on the trajectory,

```math
\Phi:=Q^2+j(h-k)-j(r-k)v-Xu_0(h+j)>0 . \qquad (12.3)
```

*Case $`j\le 0`$.* $`\Phi\ge Q^2-Xh\ge Q^2-(Q-k)k>0`$.

*Case $`j>0`$.* At the supremum of $`h`$, $`v'=0`$ (attained or as a limit): $`b(k+Xu_0-h^*)=h^*(s-j)`$, and $`s-j>0`$. So with $`W:=Q-h^*>0`$, $`b\ge h^*(s-j)/W\ge h^*(r-j)/W`$. This is $`\ge rk/Q`$, because $`h^*(r-j)Q-rkW=Qj(r-h^*)+rkh^*\ge 0`$. Now $`v\le(Q/r)(1-u_0)`$: with $`y=1-u_0`$ and $`t_1=Q/r`$, where $`v=t_1y`$ one has $`(t_1y-v)'=u_0(t_1r-Q)+y(1-t_1)(t_1b-k)\ge 0`$, and both vanish at $`0`$. So $`j(r-k)v\le jQy`$. In units with $`Q=1`$,

```math
\Phi\ \ge\ 1+jh-jk-jy-X(1-y)(h+j),
```

which is affine in $`y`$ on $`[0,1]`$. At $`y=1`$ it is $`\ge 1-j(1+k)\ge 1-(1-k)(1+k)=k^2>0`$. At $`y=0`$ it is $`1-j-Wh\ge 1-j-W(1-W)=k+W^2>0`$ (as $`h\le h^*=1-W`$ and $`j=1-k-W`$). QED

So $`T>0`$ for $`Q\ge k`$.

**12.4 $`Q<k`$, $`r\le s`$: sizes.** 9.8 (9.4), (a) and (c) hold here (they use only $`0<H<r`$): $`h`$ increases while $`f<0`$, and if $`\varepsilon>0`$ and $`M_1^2>0`$ then $`\varepsilon<\min(k,r)/2`$. Put $`w=r-H>0`$, $`z_0=(b+k)/2-H\ge 0`$ and $`A=\nu_1-H=s+z_0+w/2`$. Then $`\varpi^2=z_0w-w^2/4-(b-k)^2/4-sH`$.

(i) $`A/\varpi\ge\sqrt7`$ if $`\varpi^2>0`$, since $`A\ge z_0+3w/2`$ and $`(x+\frac32)^2/(x-\frac14)\ge 7`$.

(ii) $`A\ge s\ge r>H`$, so $`\nu_1\le 2A`$. Also $`\varepsilon\le A/2`$ for $`\varepsilon>0`$, $`M_1^2>0`$, and $`-\varepsilon<\nu_1\le 2A`$ for $`\varepsilon\le 0`$.

(iii) $`b\le 2A`$ and $`\varpi^2\le bk`$, so $`A/\varpi\ge\sqrt{A/(2k)}`$.

(iv) $`d+k\le 3A`$: with $`b+k=2H+e'`$, $`d+k=s+2H+e'\le 3s+e'\le 3(s+e'/2)\le 3A`$.

(v) $`M_1\le 0.63A`$ if $`\varepsilon>0`$, and $`M_1\le 2.04A`$ if $`\varepsilon\le 0`$ (for $`\varpi^2>0`$).

(vi) $`2\nu_1\varepsilon\le\nu_1^2/2`$ for $`\varepsilon>0`$, $`M_1^2>0`$, as $`\nu_1\ge s+(k+r)/2\ge 2\min(k,r)`$.

*Case $`\varpi^2\le 0`$.* $`f`$ has at most one zero. If it has none, $`h`$ increases. If it has one, then $`\varepsilon>\kappa`$, so $`M_1^2>0`$, and $`\int af\le 0`$ because $`2\nu_1\varepsilon\le\nu_1^2+\kappa^2`$ by (vi). So $`\bar h\le H`$ as in 12.2, and $`h\ge H`$ after the zero. (12.1) applies, and $`T\ge bE[z]>0`$, as $`z'\ge\delta Qu_0-(d+k)z`$.

*Case $`\varpi^2>0`$.* Here $`f=H(M_1/\varpi)e^{-\nu_1a}\sin(\varpi a-\varphi)`$ with $`\varphi\in(0,\pi)`$ and $`\cot\varphi=\varepsilon/\varpi`$. The zeros are $`a^*=\varphi/\varpi`$, $`a_2=a^*+\pi/\varpi`$, and so on. Let $`g=\varpi/\nu_1\le 1/\sqrt7`$ and $`\tan\chi=g`$.

(vii) $`\bar h<H`$. We show $`\int_0^{X_1}af<0`$ for all $`X_1>0`$. Its local maxima are at $`a_2,a_4,\dots`$, and the first is the largest, since $`(1+(\pi/\varpi)/a)e^{-\nu_1\pi/\varpi}<1`$ for $`a\ge a_2`$. At $`a_2`$ it has the sign of

```math
-\sin(\varphi-2\chi)+e^{-\nu_1a_2}(\varphi+\pi+\sin2\chi),\qquad \sin(\varphi-2\chi)=\frac\varpi{M_1}\,\frac{\nu_1^2-\varpi^2-2\nu_1\varepsilon}{\nu_1^2+\varpi^2} .
```

For $`\varepsilon>0`$ this sine is $`\ge 1.58g\cdot0.31`$, against $`(3\pi/2+1)e^{-\pi/g}`$. For $`\varepsilon\le 0`$ it is $`\ge 0.93g\cdot0.75`$, against $`(2\pi+1)e^{-1.5\pi/g}`$. So the sign is negative. Then $`\int a\,\omega f<0`$ by partial integration ($`\omega`$ nonincreasing).

(viii) $`p\ge e^{-Ha}`$: $`(pe^{Ha})'=-fe^{Ha}`$, and $`\int_0^ae^{-At}\sin(\varpi t-\varphi)dt`$ is largest at $`a_2`$, where it is $`\le 0`$ if and only if $`A-\varepsilon\ge M_1e^{-Aa_2}`$. This is true by (i), (ii) and (v).

(ix) For $`a\ge a_2`$: $`h-H\ge-HM_1(a-a_2)e^{-Aa}\ge-B_2H`$ with $`B_2:=M_1e^{-Aa_2}/(\mathrm eA)`$ ($`\mathrm e`$ is Euler's number). By (i), (iii), (v), with $`x=A/k`$ and $`Aa_2\ge\pi\max(\sqrt7,\sqrt{x/2})`$ ($`1.5\pi`$ instead of $`\pi`$ if $`\varepsilon\le 0`$): $`B_2<6\cdot10^{-5}`$ and $`B_2A/k\le(0.63/\mathrm e)\cdot14\,e^{-\pi\sqrt7}\le 8.0\cdot10^{-4}`$ (the bound decreases for $`x>14`$).

**12.5 $`Q<k`$, $`\varpi^2>0`$: the loss.** $`\psi:=h-\bar h+B_2H\,1_{a\ge a_2}`$ satisfies the hypotheses of 12.1 ($`a'\le a^*`$, by (vii) and (ix)). So with $`\Pi_2:=P_N(a\ge a_2)`$ and $`\Pi_*:=P_N(a\ge a^*)`$,

```math
T\ \ge\ b\,E[z]-B_2H\,E[1_{a\ge a_2}(\lambda+mG)]. \qquad (12.4)
```

$`\lambda`$ is a weighted mean of $`kt+L(a-t)`$, so $`\lambda\le ka+G`$. Further $`G\le\int h\le Ha`$ by $`z\ge 0`$ and (viii), and $`k=m\bar h\le mH`$. So $`\lambda+mG\le(2m+1)Ha\le 3mHa`$. For $`a\ge a^*`$, $`h\ge(1-B_2)H`$. Let $`M=(1-B_2)mH`$, $`U_1=1+M`$ and $`t_2=\pi/\varpi`$. By 12.0(c), $`N(a_0+t)/[(1+t/a_0)e^{-U_1t}]`$ is nonincreasing in $`t`$ for $`a_0=a^*`$ and $`a_0=a_2`$. Hence $`E[a\,1_{a\ge a_2}]\le(a_2+2/U_1)\Pi_2`$ and $`\Pi_2\le(1+U_1t_2)e^{-U_1t_2}\Pi_*`$. As $`a_2\le 2t_2`$ and $`x(1+x)e^{-x}\le 0.841`$,

```math
\text{loss}\ \le\ B_2H\,\frac3{1-B_2}\,(2\cdot0.841+2)\,\Pi_*\ \le\ 11.1\,B_2H\,\Pi_*\ \le\ 0.0089\,\frac kA\,H\,\Pi_* .
```

**12.6 The gain.** $`z'\ge[\delta Qu_0+(k-h)v]-(d+k)z`$, and the bracket is $`\ge(k/8)v`$:

- $`Q<k/2`$: $`h\le i\le k-(k-Q)u_0\le 3k/4`$.
- $`Q\ge k/2`$, $`b\le 4s`$: $`h\le h_0`$ with $`b(k-h_0)=h_0(s+k-h_0)`$ (barrier for $`v'\le k-(d+k-h)v`$). So $`h_0\le k/2`$, or $`k-h_0\ge ks/(2b)\ge k/8`$.
- $`Q\ge k/2`$, $`b>4s`$: $`\delta Qu_0\ge Q^2/(2r)\ge k^2/(8r)`$ and $`v\le i/(d-r)\le k/(4r)`$, so $`\delta Qu_0\ge kv/2`$.

So $`z(a)\ge(k/8)V(a)`$ with $`V=e_{d+k}*v`$. For $`a\le a^*`$, (viii) gives $`h\ge H(1-e^{-Aa})`$ if $`\varepsilon>0`$, and $`h\ge H(1-(1+2Aa)e^{-Aa})`$ if $`\varepsilon\le 0`$. Also $`Aa^*\ge\sqrt7\arctan(2/\sqrt7)\ge 1.71`$ if $`\varepsilon>0`$ ($`\varphi/\varpi`$ decreases in $`\varpi`$ and in $`\varepsilon`$), and $`Aa^*\ge 4.15`$ if $`\varepsilon\le 0`$. With (iv), $`bV(a^*)\ge 0.24H/A`$ in the first case and $`\ge 0.21H/A`$ in the second. For $`a\ge a^*`$, $`V'\ge(1-B_2)H/b-3AV`$, so $`bV\ge 0.21H/A`$ stays true. Hence

```math
b\,E[z]\ \ge\ \frac{0.21}8\,\frac kA\,H\,\Pi_*\ \ge\ 0.026\,\frac kA\,H\,\Pi_*,
```

which is larger than the loss. So $`T>0`$. QED

Programs: [checks/check_thm8.py](checks/check_thm8.py) (the inequalities along trajectories) and [checks/check_thm8_count.py](checks/check_thm8_count.py) (the count of solutions). They test sampled points.

**12.7 What is left at $`\gamma=0`$ for $`r>s`$, $`n\ge 3`$.** 12.1, 12.2 and the shape part of 9.8 need no restriction. Two sign statements are missing.

(a) $`z\ge 0`$, or only $`E_N[z]>0`$, for $`Q>k`$. It is proved when $`h^*\le k/2`$ (then $`\ell_2\ge 0`$ in 12.3 and $`\ell_2X\ge h^*`$).

(b) $`\dot v,\dot u_0\ge 0`$ for $`Q<k`$ when $`k>r>s`$. By 9.5a this is needed only at solutions.

For $`Q<k\le r`$ and $`r>s`$ the signs in (b) hold at every age. *Proof.* In the notation of 13.3, as long as $`\tau\ge 0`$ one has $`z\ge 0`$. So $`bu_0\tau=\dot h\le h`$ and $`(k-Q)bu_0\tau\le(k-Q)h<(k-Q)k\le kR`$, while $`S_1=\varsigma\theta Q+k(R+(r-k)\varrho)\ge kR`$. So $`N_1'>-\varsigma N_1`$ and $`N_1(0)=\theta Q\ge 0`$. Hence $`N_1>0`$ for $`a>0`$ and $`\tau`$ stays positive. QED

*How this last proof was checked.* The short proof just given was written by the AI referee who read the last version of these notes, not by the session that wrote the rest. It has been checked by one other AI session only. No theorem on this page depends on it.

The constants of 12.4 to 12.6 would also have to be redone for $`r>s`$. For (b) see the Riccati barrier in 13.3: it holds up to the first maximum of $`h`$ at all rates, and everywhere when $`\sup h\le k/26`$.

## 13. Theorem 9 (all rates, very many partners)

**Theorem 9.** There is an absolute constant $`N_0`$ such that for $`\gamma=0`$, every real $`n\ge N_0`$ and all $`\rho,\mu,\beta>0`$ and $`\sigma\ge 0`$: $`R_0\le 1`$ gives only the trivial solution, and $`R_0>1`$ gives exactly one nontrivial solution. The value $`N_0=3\cdot10^{15}`$ is enough.

This value covers no realistic $`n`$. It is shown at the end of 13.2, comes from generous constants and is certainly far from optimal, so the theorem says nothing about moderate $`n`$. (In Theorem 7 the bound depends on the rates.) Only "at most one" is new, and by Theorem 8 only $`r>s`$ is left. The notation is that of sections 9, 11 and 12, with

```math
P=b-H,\quad K=k-H,\quad w=r-H>0,\quad A=\nu_1-H=s+\tfrac12(P+K+w),\quad y_1=\frac{sH}w,
```

```math
\nu^2=PK-sH,\qquad \varpi^2=PK-sH-\tfrac14(P+K-w)^2 .
```

The letters $`c_1,c_2,\dots`$ are absolute positive constants. Plan: 13.1 the shape for $`Q<k`$; 13.2 $`\sup h`$ is small against $`k`$ at solutions when $`m`$ is large; 13.3 $`\dot v,\dot u_0\ge 0`$; 13.4 $`T>0`$.

**13.1 Shape, $`Q<k`$, all $`r,s`$, all $`m`$.** By 9.8(c) (its proof uses only $`w>0`$), $`M_1^2=\varpi^2+\varepsilon^2=\nu^2(P-y_1)(K-y_1)/y_1^2`$, and if $`M_1^2>0`$ then $`y_1<\min(P,K)`$ and $`2\varepsilon<\min(w,y_1)`$. So $`\varepsilon\le\min(w,P,K)/2\le A/3`$. If $`\varpi^2>0`$ then $`A^2\ge 3\varpi^2`$, because $`\varpi^2\le z_0w-w^2/4`$ with $`z_0=(P+K)/2`$, and $`(z_0+w/2)^2-3(z_0w-w^2/4)=(z_0-w)^2`$. Also $`\varpi^2\le PK\le 2AK`$ and $`\le 2AP`$, and $`\varpi^2\le Aw`$.

$`p\ge e^{-Ha}`$: as in 12.4(viii) ($`A-\varepsilon\ge 2A/3\ge M_1e^{-Aa_2}`$ and $`M_1\le 0.67A`$ if $`\varepsilon>0`$; clear if $`\varepsilon\le 0`$). If $`\varpi^2\le 0`$, $`\int_0^\infty fe^{Ht}=H(\varepsilon-A)/(A^2-\kappa^2)<0`$.

$`h^*\le 1.25H`$, and $`h\ge 0.99H`$ after the first zero $`a^*`$ of $`f`$:

- $`\varepsilon>0`$, $`\varpi^2>0`$: $`|h-H|\le HM_1(a-a^*)e^{-Aa}\le 0.67H/\mathrm e`$.
- $`\varepsilon\le 0`$: $`M_1\le 1.58A+H`$, and for $`a\ge a^*`$

```math
p\,e^{Ha}=1+H\frac{M_1}\varpi\int_0^ae^{-At}\sin(\varphi-\varpi t)\,dt\ \ge\ 1+0.7\frac HA,
```

  so $`|h-H|\le 1.6He^{-Aa^*}/\mathrm e`$ with $`Aa^*\ge\sqrt3\,\pi/2`$.
- After $`a_2`$ there is a further factor $`e^{-\pi\sqrt3}`$.
- $`\varpi^2\le 0`$: $`\kappa<\varepsilon\le A/3`$, $`a^*\ge 1/\varepsilon`$, $`|h-H|\le HM_1e^{-(A-\kappa)a^*}/(\mathrm e(A-\kappa))\le 0.03H`$, and there is no dip.

Since $`h`$ increases on $`[0,a^*]`$,

```math
h(a)\ge\tfrac34h(t)\quad\text{for all } t\le a . \qquad (13.1)
```

**13.2 Lemma.** Let $`r>s`$, $`m\bar h=k`$ and $`m\ge 2`$. Then $`h^*\le c_1k/m`$ if $`Q\ge k`$, and $`h^*\le c_1k/m^{1/3}`$ if $`Q<k`$.

*Common tools.* Let $`k_q:=\min(s+k,r)\ge 1`$ and $`J_0(a):=a+m\int_0^ah`$, and define $`a_1`$ by $`J_0(a_1)=1`$ (so $`a_1\le 1`$). Then $`N=\eta e^{-J_0}`$, and $`\int(J_0'-1-k)N=0`$ since $`m\bar h=k`$. The inequalities $`x_0'\ge-rx_0`$ and $`\eta'=x_0-c\eta`$ give $`\eta(a)\ge\eta(t)e^{-k_q(a-t)}`$ for $`t\le a`$. With $`a_3:=\min(a_1,1/k_q)`$: $`N\le\eta`$ on $`[0,a_3/2]`$ and $`N\ge\eta/\mathrm e`$ on $`[a_3/2,a_3]`$, so

```math
P_N(a\ge a_3/2)\ \ge\ \frac{e^{-2}}{1+e^{-2}}\ >\ 0.11 . \qquad (13.2)
```

*Case $`Q\ge k`$.* Let $`t_s:=1/(s+b+k)\le 1/k_q`$.

(i) $`a_1\ge t_s/18`$. Suppose $`a_1<t_s/4`$. By $`v'\ge-(s+b+k)v`$, $`h(a)\ge h(t)/\mathrm e`$ for $`t\le a\le t+t_s`$, so $`J_0'\ge 1/(\mathrm ea_1)`$ on $`[a_1,t_s]`$. For $`a\ge t_s`$: before the maximum of $`h`$, $`h\ge h(t_s)`$; after it, $`h\ge H\ge\bar h`$ (12.2), so $`J_0'\ge 1+k`$.

- If $`1+k\ge 1/(\mathrm ea_1)`$, then $`a_1\ge t_s/\mathrm e`$, because $`1+k\le s+b+k=1/t_s`$. This is a contradiction.
- Otherwise $`J_0'\ge 1+k`$ on $`[t_s,\infty)`$, so

```math
1+k\ge\frac{J}{I_1+I_2},\qquad J=\int_{a_1}^{t_s}J_0'N,\quad I_2=\int_{a_1}^{t_s}N\le\mathrm ea_1J,\quad I_1=\int_0^{a_1}N\le 1.3\,a_1\eta(a_1),
```

  and $`J\ge e^{-2}(1-e^{-3/\mathrm e})\,\eta(a_1)`$ (substitute $`u=J_0-1`$). So $`1+k\ge 1/(18a_1)`$, which gives $`a_1\ge t_s/18`$.

(ii) $`v'\ge K_0-(s+b+k)v`$ with $`K_0=k+Xs/D`$, so $`h\ge bK_0t_s(1-e^{-a/t_s})`$. With (i) and (13.2), $`k=m\bar h\ge c_2m\,bK_0/(s+b+k)`$. As $`K_0\ge k`$, $`b\le 2(s+k)/(c_2m)`$ once $`c_2m\ge 2`$.

- If $`k\ge s`$: $`h^*\le b\le 4k/(c_2m)`$.
- If $`k<s`$ and $`c_2m\ge 8`$: $`b\le s/2`$, $`s+b+k\le 3s`$ and $`K_0\ge Xs/(2r)`$, so $`bX/r\le 6k/(c_2m)`$. Then $`u_0\le s/r+e^{-ra}`$ and $`v'\le k+Xu_0-(s+k)v`$ give $`h^*\le bk/s+2bX/r\le 16k/(c_2m)`$.

*Case $`Q<k`$.* Put $`k_1:=\min(k,r)`$. Then $`k_q\le k_1+s`$.

(iii) $`h(a)\ge c_3h^*\min(1,(k_qa)^2)`$. Let $`\xi=u_1/(u_0+u_1)`$ and $`i_0=(Qu_0+ku_1)/(u_0+u_1)=Q+(k-Q)\xi\in[Q,k]`$. Then

```math
v'=(1-v)(i_0-bv)-sv,\qquad \xi'=(1-\xi)\big(R-(k-Q)\xi\big)-\frac{s\,\xi}{1-v} .
```

*Lower bound.* As long as $`v\le\frac12`$, $`\xi'\ge R-(k+r-2Q+2s)\xi`$. If $`Q\ge k_1/2`$, then $`i_0\ge k_1/2`$. If $`Q<k_1/2`$, then $`R\ge r/2`$ and $`\max(k,r)\le k+r-2Q+2s\le 3r+k`$, and for $`a\ge 1/k_q`$

```math
i_0\ \ge\ \frac k2\cdot\frac r2\cdot\frac{1-1/\mathrm e}{3r+k}\ \ge\ c_4k_1 .
```

Then $`v'\ge c_4k_1-(c_4k_1+b+s)v`$, so $`h(2/k_q)\ge c_5bk_1/(b+k_1+s)`$. If $`v`$ reaches $`\frac12`$ earlier, (13.1) gives $`h(2/k_q)\ge 3b/8`$.

*Upper bound.* $`H\le 2bk_1/(s+b+k_1)`$. For $`k_1=k`$: from $`\alpha_*H\le bk`$, $`H\le\min(b,k)`$. For $`k>r`$: $`u_1/u_0\le R/(k-r+s)`$ gives $`i_0\le[Q(k-r+s)+kR]/(k-Q+s)\le r`$, and at infinity $`H(s+b+i_0-H)=b\,i_0`$.

So $`h(2/k_q)\ge c_6h^*`$, and by (13.1) the same holds later. For $`a\le 2/k_q`$: $`x_2=e_d*(Qx_0+kR\,e_c*x_0)`$ has $`x_2/a^2`$ nonincreasing ($`x_0'\le 0`$), $`h\ge bx_2`$ and $`p(2/k_q)\ge e^{-2H/k_q}\ge e^{-2}`$.

(iv) If $`k_qa_1>1`$: (13.2) and (iii) give $`k\ge c_7mh^*`$. If $`k_qa_1\le 1`$: by (13.1) $`J_0'\ge 3/(4a_1)`$ for $`a\ge a_1`$, and as in (i), with $`\eta\ge\eta(a_1)e^{-k_q(a-a_1)}`$, $`1+k\ge c_8/a_1`$.

- If $`k<1`$ or $`a_1\ge\frac12`$, then $`a_1\ge c_9`$, $`k_qa_1\ge c_9`$, and again $`k\ge c_7'mh^*`$.
- Otherwise $`1\ge m\int_0^{a_1}h\ge(c_3/3)\,mh^*k_q^2a_1^3`$, so $`(2k)^3\ge(1+k)^3\ge c_{10}\,mh^*k_q^2`$. If $`k_q=s+k\ge k`$, this gives $`k\ge c\,mh^*`$. If $`k_q=r\ge h^*/1.25`$, it gives $`k^3\ge c\,m(h^*)^3`$. QED

**The value of $`N_0`$.** We need, for $`m\ge N_0-1`$: $`h^*\le k/2`$ if $`Q\ge k`$, and $`h^*\le k/26`$ if $`Q<k`$. The constants, rounded down, are computed with interval arithmetic in [checks/check_n0.py](checks/check_n0.py).

*Case $`Q\ge k`$.* $`c_2=0.11(1-e^{-1/36})\ge 0.0030`$, and $`h^*\le 16k/(c_2m)\le k/2`$ needs $`m\ge 10\,619`$.

*Case $`Q<k`$.*

```math
\begin{aligned}
c_4&=\tfrac1{16}(1-1/\mathrm e)\ge 0.0395, & c_5&=c_4(1-e^{-c_4})\ge 0.00153,\\
c_6&=c_5/2.5\ge 6.12\cdot10^{-4}, & c_3&=c_6e^{-2}/4\ge 2.07\cdot10^{-5},\\
c_8&=\Big(\frac{e^3}{1-e^{-3/4}}+\frac43\Big)^{-1}\ge 0.0253, & c_9&=c_8/2,\qquad c_{10}=c_3c_8^3/3\ge 1.12\cdot10^{-10}.
\end{aligned}
```

The value of $`c_8`$ comes from $`J\ge e^{-2}(1-e^{-3/4})\eta(a_1)`$, $`\int_0^{a_1}N\le\mathrm ea_1\eta(a_1)`$ and $`\int_{a_1}^\infty N\le(4a_1/3)J`$. With (13.2), $`h^*\le k/26`$ holds in the four cases of (iv) for

- $`k_qa_1>1`$: $`m\ge 26\cdot4/(0.11c_3)=4.6\cdot10^7`$;
- $`a_1\ge c_9`$: $`m\ge 26/(0.11c_3(c_9/2)^2)=2.9\cdot10^{11}`$;
- $`k_q=s+k`$, using $`(1+k)^3\le 8k^3`$: $`m\ge 26\cdot8/c_{10}=1.85\cdot10^{12}`$;
- $`k_q=r`$: $`m\ge 26^3\cdot8\cdot1.25^2/c_{10}=1.95\cdot10^{15}`$.

So $`N_0=3\cdot10^{15}`$ is enough. Then for $`Q\ge k`$: $`\dot v,\dot u_0\ge 0`$ (9.2), $`z\ge 0`$ (12.7(a)) and $`\bar h\le H`$ (12.2), so $`T>0`$ by (12.1).

**13.3 $`Q<k`$, $`r>s`$, $`h^*\le k/26`$ (so $`H\le K/25`$): $`\dot v,\dot u_0,z\ge 0`$.** Let

```math
\tau=\frac{\dot v}{u_0},\quad \varsigma=\frac s{u_0},\quad \varrho=\frac{u_1}{u_0},\quad y_0=\frac{\dot u_0}{u_0},\quad N_1=\theta Q+k\varrho-(k-Q)y_0 .
```

(Here $`\varsigma`$ and $`\varrho`$ are not the rates $`\sigma`$ and $`\rho`$, and $`N_1`$ is not the weight $`N`$.) Then

```math
\begin{aligned}
\tau'&=-(b+k-r-h+\varsigma)\tau+N_1,\qquad N_1'=-\varsigma N_1+S_1-(k-Q)bu_0\tau,\\
S_1&=\varsigma\theta Q+k\,\frac{P_1}{u_0},\qquad P_1:=Ru_0-(k-r)u_1,\qquad P_1'=Rs-(c-h)P_1,\quad P_1(0)=R .
\end{aligned}
```

So $`P_1\ge Rs/c>0`$. At infinity $`P_1=Rs/(s+K)=(wP-sH)/b=w(P-y_1)/b`$ (from the equilibrium equations). Since $`(s+k)/(s+K)\le 26/25`$, $`P_1(a)\ge 0.96\,w(P-y_1)/b`$ for all $`a`$.

As long as $`\tau\ge 0`$: $`y_0\ge 0`$ and $`z\ge 0`$ (as $`h\le k`$), so $`\tau\le v/u_0`$. For $`\chi=N_1/\tau`$, which tends to $`+\infty`$ as $`a\to 0`$, and $`\chi_0:=(b+k-r-h)/2`$,

```math
\chi'=\frac{S_1}\tau-(k-Q)bu_0+2\chi_0\chi-\chi^2 .
```

With $`(k-Q)u_0=P_1+(k-r)(1-v)`$ one finds exactly

```math
\frac{kP_1}v+\chi_0^2-(k-Q)bu_0=\frac{P_1(k-h)}v+\frac{(k-r-b+h)^2}4 . \qquad (13.3)
```

*Barrier* $`\chi\ge\chi_0-\Delta`$ with $`\Delta:=(\max_{[0,a]}h-h)/2`$. On the running maximum $`h'\ge 0`$ and the barrier falls at rate $`h'/2`$; off it the barrier is constant. So it is enough that

```math
\Delta^2\ \le\ \frac{P_1(k-h)}v+\frac{(k-r-b+h)^2}4 . \qquad (13.4)
```

$`\Delta=0`$ up to the first maximum of $`h`$, and for ever if $`h`$ is nondecreasing. Otherwise $`M_1^2>0`$. Then $`2\varepsilon<\min(w,y_1)`$, so $`(2\varepsilon)^2<sH\le sK/25`$ and $`\varepsilon\le A/10`$. As in 13.1, with $`A'=A`$ (if $`\varpi^2>0`$) or $`A'=A-\kappa\ge 0.9A`$, $`\Delta\le HM_1e^{-A'a^*}/(\mathrm eA')`$. As $`v\le h^*/b`$, the right side of (13.4) is at least $`0.7\,w(P-y_1)K/H`$.

- $`y_1\le P/2`$: $`M_1\le 1.25A`$, so $`\Delta^2\le 0.3H^2e^{-2A'a^*}`$, and it is enough that $`H^3e^{-2A'a^*}\le wPK`$.
- $`y_1>P/2`$: $`M_1^2\le PK(P-y_1)K/y_1^2\le 4K^2(P-y_1)/P`$ and $`\Delta^2\le 2.7H^2\,\frac{P-y_1}P\,e^{-2A'a^*}`$, and it is enough that $`4H^3e^{-2A'a^*}\le wPK`$.

As $`H\le K/25`$, both follow from $`Z^2e^{-2A'a^*}\le 3900`$ with $`Z:=\max(K/w,K/P)`$. For $`Z\le 60`$ this is clear. For $`Z>60`$: $`\varpi^2\le 2A\min(w,P)\le 4A^2/Z`$ and $`\varepsilon\le\min(w,P)/2\le A/Z`$. So $`Aa^*\ge\frac{\sqrt Z}2\arctan(2\sqrt Z)\ge 0.7\sqrt Z`$ if $`\varpi^2>0`$ ($`a^*=\varphi/\varpi`$ decreases in $`\varpi`$ and $`\varepsilon`$; for $`\varepsilon\le 0`$, $`\varphi\ge\pi/2`$), and $`A'a^*\ge 0.9Z`$ if $`\varpi^2\le 0`$. Finally $`Z^2e^{-1.4\sqrt Z}\le 6`$.

Hence $`\chi`$ stays above the barrier, $`\tau'\ge(\chi_0-\Delta-(b+k-r-h+\varsigma))\tau`$, and $`\tau>0`$ for ever.

**13.4 $`Q<k`$, $`r>s`$, $`h^*\le k/26`$: $`T>0`$.** This is the argument of 12.4 to 12.6 with new constants. $`H\le K/25\le 0.08A`$, $`\nu_1\le 1.08A`$, $`\varepsilon\le A/10`$, $`A/\varpi\ge\sqrt3`$ and $`\ge\sqrt{A/(2K)}`$. $`M_1\le 0.59A`$ if $`\varepsilon>0`$, and $`\le 1.25A`$ if $`\varepsilon\le 0`$.

*Case $`\varpi^2\le 0`$.* $`2\nu_1\varepsilon\le\nu_1^2`$, so $`\bar h\le H`$; $`h`$ is nondecreasing or crosses $`H`$ once, and $`T\ge bE[z]>0`$.

*Case $`\varpi^2>0`$.* For (vii), with $`g=\varpi/\nu_1\le 1/\sqrt3`$: if $`\varepsilon>0`$, $`\sin(\varphi-2\chi)\ge 1.69g\cdot0.34`$ against $`(3\pi/2+1)e^{-\pi/g}`$; if $`\varepsilon\le 0`$, $`\ge 0.86g\cdot0.5`$ against $`(2\pi+1)e^{-1.5\pi/g}`$ (here $`\tan\chi=g`$ as in 12.4). So $`\bar h<H`$. Further $`B_2=M_1e^{-Aa_2}/(\mathrm eA)\le 0.001`$ and $`B_2A/K\le(0.59/\mathrm e)\cdot6\,e^{-\pi\sqrt3}\le 0.0057`$ (smaller for $`\varepsilon\le 0`$). 12.5 is unchanged (it uses 12.1, $`z\ge 0`$, (viii), $`k\le mH`$ and $`m\ge 1`$):

```math
\text{loss}\ \le\ 11.1\,B_2H\,\Pi_*\ \le\ 0.064\,\frac KA\,H\,\Pi_* .
```

*Gain.* $`z'\ge(k-h)v-(d+k)z`$, $`k-h\ge 0.96K`$ and $`d+k=s+P+K+2H\le 2.16A`$. $`Aa^*\ge\sqrt3\arctan(10/\sqrt3)\ge 2.4`$ if $`\varepsilon>0`$, and $`\ge 2.7`$ if $`\varepsilon\le 0`$. On $`[0,a^*]`$, $`h/H\ge 1-e^{-Aa}`$ or $`h/H\ge 1-(1+1.08Aa)e^{-Aa}`$ respectively. So $`bV\ge 0.28H/A`$ for $`a\ge a^*`$, and

```math
b\,E[z]\ \ge\ 0.96\cdot0.28\,\frac KA\,H\,\Pi_*\ \ge\ 0.26\,\frac KA\,H\,\Pi_*\ >\ \text{loss}.
```

So $`T>0`$ for $`\alpha=1`$ and $`\alpha=0`$ at every solution. By 9.5a the set $`\{f_1=1\}`$ is one curve as in 9.5, also at points of it where $`h^*>k/26`$, and 9.5 gives at most one solution. QED

Programs: [checks/check_thm9_alg.py](checks/check_thm9_alg.py) (the bounds behind (13.4) on random shapes), [checks/check_thm9.py](checks/check_thm9.py) (the inequalities along trajectories) and [checks/check_thm9_count.py](checks/check_thm9_count.py) (the count of solutions). All three test sampled points. In random sets $`h`$ almost never overshoots, so (13.4) is hardly tested there, and the margin in the first program is very large. For (13.4) the hand proof is what counts.

**13.5 What is left at $`\gamma=0`$.** Integer $`3\le n<N_0=3\cdot10^{15}`$ with $`\rho F>\sigma+\mu`$, that is, every realistic $`n`$ there. By 9.5a it is enough to prove $`T>0`$ at solutions. In this range 12.1, 12.2, 13.1 and the exact barrier form (13.3) still hold. Missing are $`z\ge 0`$ (or $`E[z]>0`$) for $`Q>k`$ when $`h^*>k/2`$, (13.4) when $`K`$ is not large against $`H`$, and the constants of 13.4 in that range.

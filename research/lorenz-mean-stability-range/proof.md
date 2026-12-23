# Proofs

The Lorenz system, with $`\sigma,\beta>0`$ and $`r>1`$:

```math
x'=\sigma(y-x),\qquad y'=rx-y-xz,\qquad z'=xy-\beta z .
```

Write $`q=r-1`$. The nonzero steady states are $`C_\pm=(\pm\sqrt{\beta q},\pm\sqrt{\beta q},q)`$. (The Lean files, the programs and the referee reports also call them $`E_\pm`$.) "The bound" is

```math
\limsup_{T\to\infty}\frac1T\int_0^T x^2z\,dt\le\beta(r-1)^2\quad\text{for every trajectory.}\qquad\text{(B)}
```

At $`C_\pm`$ the left side equals $`\beta(r-1)^2`$. So wherever (B) holds, $`\beta(r-1)^2`$ is the exact maximum.

For $`\sigma>\beta+1`$ let $`r_H=\sigma(\sigma+\beta+3)/(\sigma-\beta-1)`$. The points $`C_\pm`$ are linearly (asymptotically) stable exactly when $`\sigma\le\beta+1`$, or $`\sigma>\beta+1`$ and $`r<r_H`$ (Section 1.4). At $`r=r_H`$ there is a purely imaginary pair $`\pm i\omega`$.

**Theorem A.** Let $`\sigma\le\beta+1`$. Then (B) holds for every $`r>1`$. Equality holds exactly for the trajectories that converge to $`C_+`$ or $`C_-`$.

**Theorem B.** Let $`\sigma>\beta+1`$. Then (B) holds for every $`1<r\le r_H`$, end point included, if $`(\beta,\sigma)`$ lies in one of these ranges.

| Range | $`\beta`$ | $`\sigma`$ at most |
|---|---|---|
| (a) | $`\beta\ge1/10`$ | $`\frac{12}5(\beta+1)`$ |
| (b) | $`1/10\le\beta\le500`$ | $`3(\beta+1)`$ |
| (c) | $`1/10\le\beta\le8/3`$ | $`16(\beta+1)`$ |
| (d) | $`1\le\beta\le4`$ | $`13(\beta+1)`$ |
| (e) | $`\beta=8/3`$ | $`60`$ |
| (f) | $`6\le\beta\le10`$ | $`8(\beta+1)`$ |
| (g) | $`10\le\beta\le20`$ | $`6(\beta+1)`$ |
| (h) | $`20\le\beta\le40`$ | $`5(\beta+1)`$ |

**Corollary.** If $`\beta\ge1/10`$ and $`\sigma\le\frac{12}5(\beta+1)`$, then (B) holds at every $`r>1`$ for which $`C_\pm`$ are linearly stable. For $`\beta=8/3`$ the same is true for every $`\sigma\le60`$.

Theorem A is proved by hand. Theorem B needs exact computer algebra, in rational numbers only.

## 0. Trajectories are bounded

Let $`N=\frac r\sigma x^2+y^2+(z-2r)^2`$. Then

```math
N'=-2rx^2-2y^2-\beta(z-2r)^2-\beta z^2+4\beta r^2\le-kN+4\beta r^2,\qquad k=\min(2\sigma,2,\beta).
```

So $`N(t)\le\max(N(0),4\beta r^2/k)`$ for $`t\ge0`$. Every solution exists for all $`t\ge0`$ and is bounded. For a polynomial $`V`$ the average of $`V'`$ over $`[0,T]`$ is $`(V(T)-V(0))/T`$, which tends to 0. Hence, if

```math
\beta q^2-x^2z=S+V'\qquad\text{with }S\ge0,
```

then (B) holds. This is the auxiliary-function method. Averages over a finite time can exceed the bound, by at most a constant times $`1/T`$. Only the limsup is bounded.

## 1. Theorem A

### 1.1 Four derivatives

Put $`w=q-z`$ and $`p=x^2-\beta q+2\sigma w`$. Both vanish at $`C_\pm`$. Put also

```math
A=\frac{x^2}{2\sigma}-z,\qquad R=\frac{(x+\sigma y)^2}{2\sigma}+\frac{\sigma w^2}2 .
```

Since $`(x+\sigma y)'=\sigma xw`$ and $`w'=\beta z-xy`$,

```math
A'=\beta z-x^2,\qquad R'=w(x^2+\sigma\beta z),\qquad p'=-2\sigma(x^2-\beta z)=-2\sigma p+2\sigma(2\sigma-\beta)w .
```

Substitute $`z=q-w`$ and $`x^2=p+\beta q-2\sigma w`$. This gives

```math
\beta q^2-x^2z=\sigma\beta w^2-(\sigma-1)\beta q\,w+(qA+R)'\qquad\text{(A1)}
```

```math
wp=\sigma(\beta+2)w^2-(\sigma+1)\beta q\,w+R'\qquad\text{(A2)}
```

```math
p^2=(2\sigma-\beta)wp-\Bigl(\frac{p^2}{4\sigma}\Bigr)'\qquad\text{(A3)}
```

For (A1), write $`\beta q^2-x^2z=\beta q^2-qx^2+wx^2`$, then use $`qx^2=\beta q(q-w)-qA'`$ and $`wx^2=R'-\sigma\beta w(q-w)`$.

Set $`a=\frac{\sigma-1}{\sigma+1}`$ and $`e=\frac{2\sigma(\beta+1-\sigma)}{\sigma+1}`$. **The hypothesis $`\sigma\le\beta+1`$ says $`e\ge0`$.** Subtract $`a`$ times (A2) from (A1). The term in $`qw`$ cancels, because $`a(\sigma+1)=\sigma-1`$. What is left is

```math
\beta q^2-x^2z=e\,w^2+a\,wp+(qA+(1-a)R)'\qquad\text{(A4)}
```

### 1.2 The bound

A direct computation gives $`a(2\sigma-\beta)=\beta-e`$. Put $`c=a^2/(\beta+e)`$ and add $`c`$ times (A3) to (A4). Then $`a-c(2\sigma-\beta)=2ae/(\beta+e)`$. With $`V=qA+(1-a)R+cp^2/(4\sigma)`$ this gives

```math
\beta q^2-x^2z=\frac{(ap+ew)^2+\beta e\,w^2}{\beta+e}+V'\qquad\text{(A5)}
```

The fraction, called $`S`$ below, is not negative. This proves (B). ∎

### 1.3 When equality holds

If a trajectory converges to $`C_\pm`$, its average of $`x^2z`$ tends to $`\beta q^2`$.

Conversely, suppose the limsup is $`\beta q^2`$. By (A5) there are times $`T_n\to\infty`$ along which the average of $`S`$ tends to 0. The trajectory stays in a compact set. So a subsequence of its time-averaging measures on $`[0,T_n]`$ converges weakly to an invariant probability measure $`\mu`$ with $`\int S\,d\mu=0`$. The support of $`\mu`$ is compact, invariant and contained in $`\{S=0\}`$. Take a complete orbit in this support.

* **$`\sigma<\beta+1`$.** Here $`e>0`$, so $`S=0`$ forces $`w\equiv0`$. Then $`p'=-2\sigma p`$. Since $`p`$ is bounded as $`t\to-\infty`$, $`p\equiv0`$. This includes $`\sigma=1`$, where $`a=0`$.
* **$`\sigma=\beta+1`$.** Here $`e=0`$ and $`a=\beta/(\beta+2)>0`$, so $`S=0`$ forces $`p\equiv0`$. Then $`0=p'=2\sigma(2\sigma-\beta)w`$, and $`2\sigma-\beta=\beta+2>0`$ gives $`w\equiv0`$.

In both cases $`z\equiv q`$ and $`x^2\equiv\beta q`$. So $`x`$ is constant, $`x'=0`$ gives $`y=x`$, and the orbit is $`C_+`$ or $`C_-`$. Hence $`\mu`$ is carried by $`\{C_+,C_-\}`$, and the trajectory enters every neighbourhood of that set. By Section 1.4 both points are asymptotically stable. So the trajectory converges to one of them. ∎

### 1.4 Linear stability

The characteristic polynomial at $`C_\pm`$ is $`\lambda^3+(\sigma+\beta+1)\lambda^2+\beta(r+\sigma)\lambda+2\sigma\beta(r-1)`$. Its coefficients are positive, and

```math
(\sigma+\beta+1)\,\beta(r+\sigma)-2\sigma\beta(r-1)=\beta\,[\,r(\beta+1-\sigma)+\sigma(\sigma+\beta+3)\,].
```

By the Routh–Hurwitz criterion, $`C_\pm`$ are asymptotically stable exactly when this is positive. For $`\sigma\le\beta+1`$ that is so for every $`r>1`$. For $`\sigma>\beta+1`$ it is so exactly for $`r<r_H`$. So "stable for every $`r>1`$" is the same as $`\sigma\le\beta+1`$, the hypothesis of Theorem A.

### 1.5 A short proof from classical identities

This proof was found by the AI session that searched for earlier work. The remark about a sum of three squares was added by the session that built this page. We write $`\langle f\rangle`$ for a long-time mean, taken along a sequence of times for which all the means used here converge.

**Case $`\beta<2\sigma`$.** Three facts are used.

* Goluskin's Table 5 gives $`\langle x^2z\rangle=\beta(1+\sigma)(r-1)\langle z\rangle-\beta\sigma\langle z^2\rangle`$. This is the mean of (A1).
* The mean of (A3), with the mean of (A2), is $`\langle p^2\rangle=(2\sigma-\beta)\,[\,\sigma(\beta+2)\langle w^2\rangle-(\sigma+1)\beta q\langle w\rangle\,]`$. Since a square is not negative, this contains a *lower* bound on $`\langle w^2\rangle`$, namely

```math
\langle w^2\rangle\ge\frac{\beta(\sigma+1)}{\sigma(\beta+2)}\,q\,\langle w\rangle .
```

* Malkus's bound $`\langle z\rangle\le r-1`$, that is, $`\langle w\rangle\ge0`$.

Eliminate $`\langle w^2\rangle`$ from the first two:

```math
\beta q^2-\langle x^2z\rangle=\frac{2\beta(\beta+1-\sigma)}{\beta+2}\,q\,\langle w\rangle+\frac{\beta}{(\beta+2)(2\sigma-\beta)}\langle p^2\rangle\qquad\text{(A6)}
```

Both terms are $`\ge0`$ when $`\sigma\le\beta+1`$. The condition is visible in the first one. For $`\sigma>1`$ the lower bound on $`\langle w^2\rangle`$ is what the proof needs. The known *upper* bound $`\langle z^2\rangle\le(r-1)\langle z\rangle`$ (Knobloch 1979) goes the other way.

*Remark: three squares.* With $`G=-(x^2+\sigma y^2+\sigma z^2-2q\sigma z)/(2\sigma)`$ one has $`(y-x)^2=\beta(qw-w^2)+G'`$. This contains both the bound of Malkus and that of Knobloch. Insert it into (A6), before averaging. With $`C=2\beta(\beta+1-\sigma)/(\beta+2)`$,

```math
\beta q^2-x^2z=C\,w^2+\frac C\beta(y-x)^2+\frac{\beta\,p^2}{(\beta+2)(2\sigma-\beta)}+V_1'\qquad\text{(A7)}
```

```math
V_1=qA+\frac{2}{\beta+2}R+\frac{\beta\,p^2}{4\sigma(\beta+2)(2\sigma-\beta)}-\frac C\beta G .
```

So for $`\beta<2\sigma`$ this one line proves (B), without any quoted bound.

**Case $`\beta\ge2\sigma`$.** Then every trajectory converges to a steady state, see Section 1.6. The mean of $`x^2z`$ is 0 or $`\beta q^2`$.

### 1.6 Convergence for β ≥ 2σ

*For $`\beta\ge2\sigma`$ and $`r>1`$ every trajectory converges to one of the three steady states.* This is probably known. We found no statement of it in the texts we could read.

Let first $`\delta=\beta-2\sigma>0`$. Then

```math
\frac{d}{dt}\Bigl[(\sigma+1)G+R-\frac{p^2}{4\sigma\delta}\Bigr]=(\sigma+1)(y-x)^2+\frac{(x^2-\beta z)^2}{\delta}\ge0 .
```

The bracket is nondecreasing and bounded along the trajectory, so it converges. It is therefore constant on the $`\omega`$-limit set, which is invariant. So $`y=x`$ and $`x^2=\beta z`$ there. Then $`x'=0`$, so $`x`$, $`y`$ and $`z`$ are constant, and every point of the $`\omega`$-limit set is a steady state. There are three of them, and the $`\omega`$-limit set of a bounded trajectory is connected. So it is a single point.

Let now $`\beta=2\sigma`$. Then $`p'=-2\sigma p`$ and $`p=x^2-\beta z`$, so $`p`$ tends to 0 exponentially. Also

```math
\frac{d}{dt}\bigl[(\sigma+1)G+R\bigr]=(\sigma+1)(y-x)^2+wp .
```

The integral of $`wp`$ converges. So the bracket minus this integral is nondecreasing and bounded, and the bracket converges. On the $`\omega`$-limit set we get $`p=0`$ and $`y=x`$, and conclude as before. ∎

All identities of Section 1 are checked symbolically by [checks/check_theorem_a.py](checks/check_theorem_a.py).

## 2. The same identity in scaled variables, and its meaning for σ > β+1

Scale $`x=\sqrt{\beta q}\,X`$, $`y=\sqrt{\beta q}\,Y`$, $`z=qZ`$. Then

```math
X'=\sigma(Y-X),\qquad Y'=(q+1)X-Y-qXZ,\qquad Z'=\beta(XY-Z),
```

the steady states are $`(\pm1,\pm1,1)`$, and $`x^2z=\beta q^2\,X^2Z`$. So (B) says that the limsup of the mean of $`X^2Z`$ is at most 1. Write $`\mathcal LV`$ for the derivative of $`V`$ along the flow, and

```math
D=Y-X,\qquad W=1-Z,\qquad u=X^2-1,\qquad\varphi=u+\frac{2\sigma}\beta W .
```

Then $`p=\beta q\varphi`$ and $`w=qW`$, and

```math
\varphi'=-2\sigma(u+W),\qquad \varphi'+2\sigma\varphi=\frac{2\sigma(2\sigma-\beta)}\beta\,W\qquad\text{(1)}
```

This relation is classical, see [PRIOR_WORK.md](PRIOR_WORK.md). Identity (A4) becomes

```math
1-X^2Z=(1-\theta)W^2+\frac{\sigma-1}{\sigma+1}W\varphi+\mathcal LV_0,\qquad 1-\theta=\frac{2\sigma(\beta+1-\sigma)}{\beta(\sigma+1)}\qquad\text{(2)}
```

```math
V_0=\frac1{\sigma+1}\Bigl[\frac{X^2(q\sigma+q+2)}{2q\sigma}+\frac{2XY}q+\frac{\sigma Y^2}q+\frac{\sigma Z^2}\beta-\frac{(3\sigma+1)Z}\beta\Bigr].
```

Since $`\mathcal L(\varphi^2)=2\varphi\varphi'`$, relation (1) also gives for every constant $`c`$

```math
1-X^2Z-\mathcal L(V_0+c\varphi^2)=(1-\theta)W^2+\Bigl(\frac{\sigma-1}{\sigma+1}-\frac{4c\sigma(2\sigma-\beta)}\beta\Bigr)W\varphi+4c\sigma\varphi^2 .\qquad\text{(3)}
```

This is the form in which Theorem A was first proved, and the form used in Lean.

Let now $`\sigma>\beta+1`$. Put $`d=2\sigma-\beta>0`$ and

```math
\omega^2=\frac{2\sigma\beta(\sigma+1)}{\sigma-\beta-1}=\beta(r_H+\sigma).
```

At $`r=r_H`$ the linearisation at $`C_\pm`$ has the eigenvalues $`\pm i\omega`$. So $`\omega`$ is the frequency at which the steady states start to oscillate, the *Hopf frequency*. Use (1) to express $`W`$ in (2). The result is the exact identity

```math
1-X^2Z=c_1(\omega^2\varphi^2-\varphi'^2)+\mathcal L(V_0+c_0\varphi^2)\qquad\text{(4)}
```

```math
c_1=\frac{\beta(\sigma-\beta-1)}{2\sigma(\sigma+1)d^2}>0,\qquad c_0=\frac{\beta(\beta+3\beta\sigma+2\sigma-2\sigma^2)}{4\sigma(\sigma+1)d^2}.
```

**Reformulation.** For $`\sigma>\beta+1`$ the bound holds for every invariant probability measure if and only if $`\int\varphi'^2\le\omega^2\int\varphi^2`$ for every such measure. On a single trajectory it is equivalent to $`\limsup\mathrm{mean}(\varphi'^2-\omega^2\varphi^2)\le0`$ (one limsup of the difference, not two separate limsups).

In words: the root-mean-square frequency of $`\varphi`$ is at most the Hopf frequency. The ingredients are classical, and the step is a few lines of algebra. We need it only as a tool.

## 3. Theorem B

### 3.1 The identity

For constants $`\kappa,\mu,H,P,R`$ (this $`R`$ is a number, not the function of Section 1) put

```math
F=\varphi''+\kappa\varphi'+\mu\varphi,\qquad S=F^2+2\beta d\,F\,(PW^2+RD^2)+d^2H(qW^2+\beta D^2)(qW^2+D^2),
```

```math
\Lambda=\mu^2+2\beta^2\mu P+\beta^2q^2H .
```

Here $`\varphi'`$ and $`\varphi''`$ are the polynomials $`\mathcal L\varphi`$ and $`\mathcal L\mathcal L\varphi`$ in $`X,D,W`$. There is a polynomial $`V`$ of degree 4 in $`(X,D,W)`$, even under $`(X,D)\to(-X,-D)`$, such that

```math
\Lambda\varphi^2-\Theta\varphi'^2-\mathcal LV=S\qquad\text{(5)}
```

provided that $`\kappa,\mu,H,P,R`$ satisfy (E1) and (E3) below and, with $`M=\beta+\sigma+1`$, $`\Theta`$ is the sum of these four parts:

```math
2\mu-\kappa^2-\frac{2\beta\sigma q}M
```

```math
\frac{\beta^2R\,(\mu+4\sigma(\sigma+1))\,[(\sigma+1)M+q(\beta+1-\sigma)]}{2\sigma^2(\sigma+1)M}
```

```math
\frac{\beta\mu P\,[(\sigma+1)M(\beta(2\sigma-1)+2\sigma(\sigma+1))-\beta q(\beta+1-\sigma)]}{2q\sigma^2(\sigma+1)M}
```

```math
\frac{\beta H\,[q^2\beta(\beta-1)(\beta+1-\sigma)+q(\sigma+1)(3\beta^3+\beta^2(3\sigma+8)+\beta(2\sigma^2-\sigma+5)+2\sigma(\sigma+1)^2)+2\beta(\sigma+1)^2M(\beta+\sigma+3)]}{4\sigma^2(\sigma+1)M}
```

The two conditions are, with $`K=\kappa-2\sigma`$,

```math
\begin{aligned}
&12q\sigma^3d-\beta qdH(2\beta^2+\beta q+\beta\sigma+9\beta+2q\sigma+q-7\sigma+7)\\
&\quad+2\beta\sigma P\,[2\beta K(\beta-\sigma+1)+\mu(\beta-4\sigma-2)]\\
&\quad+2\beta q\sigma R\,[4(\beta-2\sigma)(\beta-\sigma+1)+3(\mu-2\sigma K)]=0
\end{aligned}\qquad\text{(E1)}
```

```math
\begin{aligned}
&-qdH(3\beta q-\beta\sigma+5\beta+q\sigma-2q+4\sigma+4)-2\sigma P\,[4\beta(\sigma+1)K-\mu(3\beta-2\sigma+4)]\\
&\quad+4q\sigma R\,[3\beta K-3\mu+2(\sigma+1)(\beta-2\sigma)]=0
\end{aligned}\qquad\text{(E3)}
```

These conditions, with the formula for $`\Lambda`$, are also necessary. The denominators of $`V`$ contain only $`\sigma`$, $`\beta`$ and $`q`$. The formula for $`\Theta`$ is taken modulo (E1) and (E3). Its short form and the necessity are due to the first AI referee.

The 18 coefficients of $`V`$ are listed in [checks/V_coeffs.txt](checks/V_coeffs.txt). The programs expand (5) and find that all coefficients vanish under the stated conditions. One of them, [checks/second_reading.py](checks/second_reading.py), does not read that file. It starts from the vector field and finds $`V`$, both conditions, $`\Lambda`$ and $`\Theta`$ by linear algebra.

### 3.2 When S ≥ 0

Completing the square,

```math
\begin{aligned}
S={}&(F+\beta d(PW^2+RD^2))^2+d^2(q^2H-\beta^2P^2)W^4\\
&+d^2((\beta+1)qH-2\beta^2PR)W^2D^2+d^2\beta(H-\beta R^2)D^4 .
\end{aligned}\qquad\text{(6)}
```

Suppose $`H>0`$, $`\beta^2P^2<q^2H`$ and $`\beta R^2<H`$. Then the absolute value of $`2\beta^2PR`$ is less than $`2\sqrt\beta\,qH\le(\beta+1)qH`$. So the last three terms have positive coefficients, and $`S\ge0`$. Moreover $`\Lambda=(\mu+\beta^2P)^2+\beta^2(q^2H-\beta^2P^2)>0`$.

### 3.3 The choice of the constants

Write $`m=\sigma/(\beta+1)-1>0`$. Let $`q_H=r_H-1=(\sigma+1)(\sigma+\beta+1)/(\sigma-\beta-1)`$ and $`q=x\,q_H`$ with $`0<x\le1`$. (From here on $`x`$ is this number, not the coordinate.) Take $`P=\hat p\,q`$ and

```math
\kappa=-2\sigma a(1-x),\qquad\mu=\omega^2(1+c(1-x)),\qquad R=\rho\,m/\beta,
```

with $`(a,c,\rho)`$ from this table, where $`\rho_0=-2(\beta+1)/(\beta+6)`$, $`\rho_1=-(0.38+0.166\beta)`$ and $`\rho_2=-(3/4+\beta/10)`$.

| Cell | $`\beta`$ | $`m`$ | $`a`$ | $`c`$ | $`\rho`$ |
|---|---|---|---|---|---|
| 1 | $`\beta\ge1/10`$ | $`m\le1`$ | 1 | 1/2 | $`\rho_0`$ |
| 2 | $`\beta\ge1/5`$ | $`m\le7/5`$ | 1 | 1/2 | $`\rho_0`$ |
| 3 | $`1/3\le\beta\le40`$ | $`m\le2`$ | 1 | 1/2 | $`\rho_0`$ |
| 4 | $`1\le\beta\le4`$ | $`m\le12`$ | 0 | 1 | $`\rho_0`$ |
| 5 | $`1/10\le\beta\le1/4`$ | $`m\le7/5`$ | 1/2 | 1 | $`\rho_0`$ |
| 6 | $`1/10\le\beta\le3/20`$ | $`7/5<m\le15`$ | 1/2 | 3 | $`\rho_1`$ |
| 7 | $`3/20<\beta\le1/3`$ | $`7/5<m\le15`$ | 1/2 | 5/2 | $`\rho_1`$ |
| 8 | $`1/3<\beta\le8/3`$ | $`7/5<m\le15`$ | 0 | 2 | $`\rho_1`$ |
| 9 | $`\beta=8/3`$ | $`m\le169/11`$ | 0 | 1 | −0.816 |
| 10 | $`38<\beta\le75`$ | $`m\le2`$ | −1/2 | −3/4 | −5/2 |
| 11 | $`70<\beta\le190`$ | $`m\le2`$ | −1/2 | −3/4 | −6 |
| 12 | $`188<\beta\le307`$ | $`m\le2`$ | −1/2 | −3/4 | −10 |
| 13 | $`306<\beta\le500`$ | $`m\le2`$ | −1/2 | −3/4 | −29/2 |
| 14 | $`6\le\beta\le10`$ | $`m\le7`$ | 1/2 | 0 | $`\rho_2`$ |
| 15 | $`10<\beta\le20`$ | $`m\le5`$ | 1/2 | 0 | $`\rho_2`$ |
| 16 | $`20<\beta\le40`$ | $`m\le4`$ | 1/2 | 0 | $`-(1+2\beta/25)`$ |

Then (E1) and (E3), divided by $`q`$, are two linear equations for $`(H,\hat p)`$. Cramer's rule gives $`H`$ and $`\hat p`$ as explicit rational functions of $`(\beta,m,x)`$. The programs show that the denominators of $`H`$ and of $`H-\beta^2\hat p^2`$ do not vanish on the cells. So $`H`$, $`\hat p`$, $`\Lambda`$ and $`\Theta`$ are finite there, and $`V`$ is a polynomial for every parameter value.

**The cells cover (a) to (h).** For (a) use cells 2 and 5. For (c) use cells 2 and 5 when $`m\le7/5`$, and cells 6 to 8 otherwise. For (b) use (c), cell 3 and cells 10 to 13. Range (d) is cell 4. Range (e) is cell 9, since $`\sigma=60`$ means $`m=169/11`$. Ranges (f), (g) and (h) are cells 14, 15 (with 14 for $`\beta=10`$) and 16 (with 15 for $`\beta=20`$). The program `check_Bplus.py` also tests this covering exactly.

### 3.4 The inequalities

**Claim.** In every cell, for all $`0<x\le1`$,

```math
H>0,\quad H-\beta^2\hat p^2>0,\quad H-\beta R^2>0,\quad\omega^2\Theta-\Lambda=(1-x)\,G\ \text{ with }G>0\qquad\text{(7)}
```

Each quantity in (7) is a quotient of integer polynomials in $`(\beta,m,x)`$. The programs factor numerators and denominators, and show that every factor has one strict sign on the cell.

*Method of `check_B.py` (cells 1 to 4) and `check_Bplus.py` (cells 5 to 16).* Lower ends 1/10, 1/5, 1/3, 1 and 6 in $`\beta`$ are replaced by slightly smaller numbers, so that closed ranges are covered. Cut the cell into finitely many boxes. On each one replace a variable $`v`$ in $`(l,h]`$ by $`v=l+(h-l)/(1+t)`$, and $`v\ge l`$ by $`v=l+t`$, with $`t\ge0`$, and clear denominators. The polynomial in the new variables has only nonnegative coefficients and a positive constant term, so it is positive. The largest polynomial has 709 terms.

*Method of `second_reading.py`.* This is a separate program with Bernstein coefficients in whole numbers, see the comments in the file.

At $`x=1`$, the Hopf value, $`\omega^2\Theta=\Lambda`$ exactly.

### 3.5 Conclusion

By (7) and Section 3.2, $`\omega^2\Theta\ge\Lambda>0`$, so $`\Theta>0`$. From (4) and (5), with $`V_2=V_0+c_0\varphi^2+(c_1/\Theta)V`$,

```math
1-X^2Z-\mathcal LV_2=\frac{c_1}\Theta\,[\,S+(\omega^2\Theta-\Lambda)\varphi^2\,]\ge0 .
```

Averaging proves (B) for all $`0<x\le1`$, that is, for all $`1<r\le r_H`$. ∎

**Equality.** For an invariant probability measure, equality forces $`S=0`$ on its support. The quartic form in (6) is positive definite in $`(W^2,D^2)`$, so $`W=D=0`$ there. On an invariant set $`W'=0`$, so $`u=0`$, which is $`C_\pm`$. So equality holds only for measures supported on $`\{C_+,C_-\}`$, also at $`r=r_H`$. This is a statement about invariant measures. On paper only.

### 3.6 Proof of the corollary

For $`\sigma\le\beta+1`$ use Theorem A. For $`\sigma>\beta+1`$ linear stability means $`r<r_H`$ (Section 1.4), and range (a), or for $`\beta=8/3`$ range (e), applies. ∎

## 4. Which programs check what

| Part | Program |
|---|---|
| Section 1 | `checks/check_theorem_a.py` |
| (1) and (2), and $`\omega`$ | `checks/check_identity.py` |
| (4) | `checks/check_link.py` |
| (E1), (E3), $`\Lambda`$, $`\Theta`$ | `checks/check_equations.py`, `checks/second_reading.py` |
| (5), (6), (7) in cells 1 to 4 | `checks/check_B.py` |
| (5), (6), (7) in cells 5 to 16, and the covering | `checks/check_Bplus.py` |

The scope of the Lean files is in [lean/faithfulness.md](lean/faithfulness.md).

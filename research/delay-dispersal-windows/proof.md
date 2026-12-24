# Proofs

> **AI-generated, read by two AI referees, no human review.** The first referee (Claude) followed every step on an earlier draft, the second (Claude) on the expanded text. Neither found a false statement. Their corrections are applied here.

Contents: [0 Setting](#0-setting) · [1 Two patches](#1-two-patches-at-most-three-crossings) · [2 The condition on mortality](#2-the-condition-on-mortality) · [3 Equal mortality, one common pool](#3-equal-mortality-one-common-pool) · [4 Many patches](#4-many-patches-equal-mortality) · [5 General survival curves](#5-general-survival-curves) · [6 Notes on three printed formulas](#6-notes-on-three-printed-formulas)

## 0. Setting

There are $`n`$ patches. The matrix $`S\ge0`$ is irreducible and its columns sum to 1. For $`m_i>0`$ and $`c_i\ge0`$ put

```math
g_i(t)=e^{-m_it}(1+c_it),\qquad G=\mathrm{diag}(g_1,\dots,g_n),\qquad \lambda(t)=\text{the Perron root (largest eigenvalue) of }S\,G(t).
```

A small population is multiplied by $`\lambda(t)`$ per release, if the delay between releases is $`t`$. We write $`r=\ln\lambda`$. This is a rate per release; dividing by $`t`$ does not change its sign.

* A *window* is a component of $`\{t>0:\lambda(t)>1\}`$. A *crossing* is a zero of $`\lambda-1`$ on $`t>0`$. A *single switch* means exactly one crossing.
* Let $`S\pi=\pi`$ with $`\sum\pi_i=1`$. Then $`\lambda(0)=1`$ and $`\lambda'(0)=\sum\pi_i(c_i-m_i)`$. Also $`\lambda\to0`$ as $`t\to\infty`$.
* *Mean c > mean m* means $`\sum\pi_ic_i>\sum\pi_im_i`$. Then $`\lambda>1`$ just after 0.

**Why the total grows by the factor $`\lambda`$.** Let $`y`$ be the Perron eigenvector of $`SG`$ with sum 1, that is, $`SGy=\lambda y`$. Add all rows. The columns of $`S`$ sum to 1, so the left side gives $`\sum g_iy_i`$ and the right side gives $`\lambda`$. For two patches with shares $`y`$ and $`1-y`$:

```math
y\,g_1+(1-y)\,g_2=\lambda .
```

**Two patches.** The source uses

```math
S=\begin{pmatrix}1-d&d\\d&1-d\end{pmatrix},\qquad 0<d<1,\qquad q:=1-d\in(0,1).
```

The characteristic polynomial of $`SG`$ is $`(z-qg_1)(z-qg_2)-d^2g_1g_2`$. Its larger root $`\lambda`$ exceeds both $`qg_1`$ and $`qg_2`$. Hence

```math
\lambda<1\iff qg_1<1,\ qg_2<1\ \text{ and }\ (1-qg_1)(1-qg_2)>d^2g_1g_2,\qquad\text{(0.1)}
```

and $`\lambda=1`$ if and only if $`qg_i<1`$ and equality holds.

Now suppose $`qg_1<1`$. Since $`d^2-q^2=1-2q`$, we have $`(1-qg_1)(1-qg_2)-d^2g_1g_2=(1-qg_1)-g_2\,(q+(1-2q)g_1)`$. The bracket equals $`q(1-qg_1)+d^2g_1>0`$. So

```math
\lambda>,=,<1\iff g_2>,=,<H(g_1),\qquad H(g)=\frac{1-qg}{q+(1-2q)g}.\qquad\text{(0.2)}
```

(Because $`d^2g>0`$ we have $`H(g)<1/q`$. So $`g_2\ge1/q`$ gives $`g_2>H`$, as it should.) We also need $`H(1)=1`$ and $`H'(1)=-1`$.

## 1. Two patches: at most three crossings

**Theorem 1.** *For all $`m_i>0`$, $`c_i\ge0`$, $`0<d<1`$, crossings counted with multiplicity:*

* *if $`c_1+c_2>m_1+m_2`$, there are 1 or 3 crossings, so at most two windows;*
* *if $`c_1+c_2<m_1+m_2`$, there are 0 or 2 crossings, so at most one window;*
* *if $`c_1+c_2=m_1+m_2`$, there are at most 2 crossings.*

*Both bounds are attained: three crossings in Theorem 3; two crossings with $`c_1+c_2<m_1+m_2`$ whenever some $`c_i>m_i`$ and $`d`$ is small enough (paragraph "Critical dispersal").*

### Preparation

Let $`T_i=1/m_i-1/c_i`$ (and $`-\infty`$ if $`c_i=0`$). The function $`g_i`$ increases before $`T_i`$ and decreases after it. Number the patches so that $`T_1\le T_2`$, and choose the unit of time so that $`m_1=1`$. Write $`m=m_2`$, $`c=c_1`$, $`g=g_1`$.

Let $`J=\{t\ge\max(T_1,0):qg_1(t)<1\}`$. Since $`g_1`$ decreases there, $`J`$ is an interval that reaches to infinity. On $`J`$ put

```math
f(t)=e^{mt}\,(g_2-H(g_1))=1+c_2t-e^{mt}H(g_1(t)).
```

By (0.2), $`f`$ has the sign of $`\lambda-1`$. The zeros agree with multiplicity. Indeed, let $`\lambda_2`$ be the smaller eigenvalue. Both eigenvalues are smooth in $`t`$, because they are distinct. By Section 0, $`(1-\lambda)(1-\lambda_2)`$ equals $`-(g_2-H(g_1))`$ times the positive bracket $`q+(1-2q)g_1`$, and $`\lambda_2<qg_1<1`$ on $`J`$.

### Lemma 1

**Lemma 1.** *$`f''`$ has at most two zeros, counted with multiplicity, in the interior of $`J`$.*

*Proof, first step: a formula for $`f''`$.* Let $`r=-g'/g=1-c/(1+ct)`$ (in this proof only, $`r`$ is not $`\ln\lambda`$). In the interior of $`J`$ we have $`0<r\le1`$ and $`r'=(1-r)^2`$. Put $`k=(1-2q)/q^2`$, so $`k+1=d^2/q^2>0`$, and

```math
a=\frac1{1-qg},\qquad b=\frac1{1+kqg}.
```

Then $`H=b/(qa)`$, $`a>1`$, $`b>0`$, and $`X:=a-b=ab(1+k)qg>0`$. Differentiating, with $`g'=-rg`$,

```math
a'=-r\,a(a-1),\qquad b'=-r\,b(b-1).
```

Let $`\psi=-\ln H`$. Then $`\psi'=-r(a-b)=-rX`$ and

```math
\psi''=X\,\big(r^2(a+b-1)-(1-r)^2\big).
```

Since $`e^{mt}H=e^{mt-\psi}`$,

```math
f''=-e^{mt}H\,\big[(m-\psi')^2-\psi''\big].
```

Here $`m-\psi'=m+rX>0`$. Therefore

```math
f''>0\iff\psi''>0\ \text{ and }\ V>m,\qquad V:=\psi'+\sqrt{\psi''}.\qquad\text{(1.1)}
```

So we have to see how often $`V`$ takes the value $`m`$.

*Second step: new variables.* Put

```math
\rho=\frac{1-r}r\ge0,\quad Q=a+b-1,\quad s=\sqrt X .
```

Then $`r=1/(1+\rho)`$, $`\rho'=-\rho^2`$ and $`\psi''=r^2X(Q-\rho^2)`$. Hence $`V>0`$ if and only if $`Q-\rho^2>X`$. As $`Q-X=2b-1`$, this says $`2b-1>\rho^2`$.

*(i) The set $`\{V>0\}`$ is empty or an interval that reaches to infinity.* Suppose $`2b-1=\rho^2`$ at some time. Then $`b=(1+\rho^2)/2`$ there, and

```math
(2b-1-\rho^2)'=-2r\,b(b-1)+2\rho^3=\frac{1+4\rho^3+3\rho^4}{2(1+\rho)}>0 .
```

So the set can be entered but never left.

*(ii) On this set $`V'`$ is first positive and then negative; one of the two phases may be missing.* Let $`y=\sqrt{Q-\rho^2}`$. On the set, $`y>s>0`$ and $`V=rs(y-s)`$. From $`a'`$ and $`b'`$ one gets

```math
X'=-rXQ,\qquad Q'=-\tfrac r2\,(Q^2-1+X^2).
```

Take the logarithmic derivative of $`V=rs(y-s)`$, using $`r'/r=r\rho^2`$ and $`s'=-rsQ/2`$:

```math
\frac{(\ln V)'}r=\rho^2-\frac Q2+\frac1{y-s}\left(\frac{\rho^3(1+\rho)-\frac14(Q^2-1+X^2)}y+\frac{sQ}2\right).
```

Multiply by $`4y(y-s)>0`$ and insert $`Q=y^2+\rho^2`$, $`X=s^2`$. All mixed terms cancel. So $`V'`$ has the sign of $`B=C-R`$ with

```math
C=1+4\rho^3+3\rho^4=(1+\rho)^2(1-2\rho+3\rho^2),\qquad R=3y^4-4y^3s+s^4=(y-s)^2(3y^2+2ys+s^2).
```

Now look at a time with $`B=0`$. Differentiate $`B`$ and use $`R=C`$ to remove the constant 1. The result is

```math
\frac{B'}r=-2\Big[(y-s)^3y^2(3y+s)-\rho^2(1+\rho)^3(1-3\rho)\Big].
```

We show that this is negative.

* If $`\rho\ge1/3`$, the first term in the bracket is positive and the second is not subtracted from it but added, or zero.
* If $`\rho<1/3`$, let $`D=y(y-s)`$. Since $`3y^2+2ys+s^2\le6y^2`$, we have $`C=R\le6D^2`$. Since $`1-2\rho+3\rho^2\ge2/3`$, we have $`C\ge\frac23(1+\rho)^2`$. So $`D\ge(1+\rho)/3`$, and
```math
(y-s)^3y^2(3y+s)\ge3D^3\ge\tfrac19(1+\rho)^3,\qquad\text{while}\qquad\rho^2(1-3\rho)\le\tfrac4{243}<\tfrac19 .
```

So whenever $`B`$ vanishes it goes from $`+`$ to $`-`$. This can happen only once.

*Conclusion.* On $`\{V>0\}`$ the function $`V`$ first rises and then falls. So $`V=m`$ has at most two solutions, and two only if both are simple. A double solution ($`V'=0`$, $`V''<0`$) is the only one. On $`\{V>0\}`$ we can write

```math
f''=e^{mt}H\,(V-m)\,\big(m-\psi'+\sqrt{\psi''}\big)
```

with a positive last factor, and elsewhere $`f''<0`$. So the zeros of $`f''`$ are the solutions of $`V=m`$, with the same multiplicity. (The case $`c_1=0`$ is $`r=1`$, $`\rho=0`$.) $`\square`$

### Proof of Theorem 1

As $`t\to\infty`$, $`H\to1/q`$, so $`f\to-\infty`$. By Lemma 1 and Rolle's theorem, $`f`$ has at most 4 zeros with multiplicity on any closed half line in the closure of $`J`$ (where $`f`$ is still smooth), if the endpoint is not a zero or a simple one. If the endpoint is a zero of order at least 2, then at most 2 zeros lie in the interior.

*Case A: $`T_1>0`$.* Then $`c_i>m_i`$ for both $`i`$, so $`c_1+c_2>m_1+m_2`$. On $`(0,T_1]`$ both $`g_i>1`$. The column sums of $`SG`$ are the $`g_i`$, and $`\lambda`$ is at least the smallest column sum, so $`\lambda>1`$ there. Choose a time $`t_0`$:

* if $`qg_1(T_1)\ge1`$, let $`t_0`$ be the time after $`T_1`$ with $`qg_1(t_0)=1`$. Up to $`t_0`$ we have $`\lambda>qg_1\ge1`$, and $`H(1/q)=0`$ gives $`f(t_0)=1+c_2t_0>0`$;
* otherwise let $`t_0=T_1`$, where $`f(t_0)>0`$.

On $`[t_0,\infty)`$ the function $`f`$ goes from positive to negative and has at most 4 zeros. So the number of zeros is odd, and it is at most 3.

*Case B: $`T_1\le0`$.* Then $`g_1`$ decreases from 1 and $`J=[0,\infty)`$. We have $`f(0)=1-H(1)=0`$, and $`H'(1)=-1`$ gives $`f'(0)=(c_1+c_2)-(m_1+m_2)`$. One of the at most 4 zeros is $`t=0`$, so at most 3 remain on $`t>0`$. If $`f'(0)>0`$, then $`f`$ starts positive and ends negative, and the number is odd. If $`f'(0)<0`$, it is even, hence at most 2. If $`f'(0)=0`$, the zero at 0 is at least double, and at most 2 remain. $`\square`$

### Critical dispersal

Let $`y_i=1/g_i-1`$ (from here on $`y_i`$ has this meaning). Multiply (0.1) by $`(1+y_1)(1+y_2)`$. It becomes

```math
\lambda<1\iff y_i+d>0\ (i=1,2)\ \text{ and }\ d(y_1+y_2)+y_1y_2>0 .
```

So **$`\lambda(t)>1`$ if and only if $`d<\delta(t)`$**, where

```math
\delta=\begin{cases}+\infty&\text{if }y_1+y_2\le0\text{ (not both 0)},\\[2pt]0&\text{if }y_1,y_2\ge0,\\[2pt]\dfrac{-y_1y_2}{y_1+y_2}=\left[\dfrac{g_1}{g_1-1}+\dfrac{g_2}{g_2-1}\right]^{-1}&\text{if }y_1y_2<0<y_1+y_2.\end{cases}
```

(If $`y_1=y_2=0`$, then $`\lambda=1`$ for every $`d`$.) The function $`\delta`$ does not depend on $`d`$. Two consequences:

* **Mean c > mean m.** Then $`\delta=+\infty`$ near 0. For given $`m,c`$, the set of $`d\in(0,1)`$ with two windows is exactly the set of $`d`$ with $`\delta(t_1)\le d<\delta(t_2)`$ for some $`t_1<t_2`$. If $`\delta(t_1)<d`$ for one such $`t_1`$, the two windows are separated by delays with $`\lambda<1`$. In the remaining borderline case they touch at a point with $`\lambda=1`$.
* **Mean c ≤ mean m.** A window exists if and only if $`d<\sup\delta`$. The supremum is positive if and only if some $`c_i>m_i`$. (If $`c_i\le m_i`$ for both $`i`$, then $`g_i<1`$ and $`\lambda<1`$ for all $`t>0`$.)

## 2. The condition on mortality

Let $`T^*_i`$ be the last time with $`g_i=1`$, and $`T^*_i=0`$ if $`c_i\le m_i`$. This is the longest delay at which patch $`i`$ alone would persist.

**Theorem 2.** *Two patches, $`0<d<1`$. Let $`c_1+c_2\ge m_1+m_2`$. If the patch with the larger $`T^*`$ has mortality at least that of the other patch, there is at most one crossing, and exactly one if $`c_1+c_2>m_1+m_2`$. In particular the single switch conjectured in the source holds when $`m_1=m_2`$.*

*Proof.* Let $`T^*_1\le T^*_2`$ and $`m_2\ge m_1`$. On $`(0,T^*_1)`$ both $`g_i>1`$, on $`(T^*_2,\infty)`$ both $`g_i<1`$. If $`T^*_1=T^*_2`$ this already gives at most one crossing, whatever the mortalities.

Let $`T^*_1<t<T^*_2`$, so $`g_1<1<g_2`$. Put $`\varphi_i=g_i/(1-g_i)=1/y_i`$ and $`Z=-(\varphi_1+\varphi_2)`$. Here $`y_1y_2<0`$. Dividing $`d(y_1+y_2)+y_1y_2<0`$ by $`y_1y_2`$ gives

```math
\lambda>1\iff dZ<1 .
```

We show $`Z'>0`$ on the whole interval. Then $`\lambda-1`$ changes sign at most once there, from $`+`$ to $`-`$, and the crossing is simple.

*Notation.* $`\theta_i=m_it`$, $`e_i=e^{-\theta_i}`$, $`K_i=\theta_i-1+e_i>0`$, $`w_i=1-(1+\theta_i)e_i>0`$. From $`tg_i'=g_i(1-\theta_i)-e_i`$,

```math
t\varphi_i'=(1+\varphi_i)(-K_i\varphi_i-e_i).
```

Put $`P=1+\varphi_1=1/(1-g_1)>1`$ and $`U=-(1+\varphi_2)=1/(g_2-1)>0`$. Then

```math
-tZ'=e_2U-e_1P-K_1P(P-1)-K_2U(U+1).\qquad\text{(2.1)}
```

If $`e_2U\le e_1P`$, this is negative. So let $`e_2U>e_1P`$. Then $`U/P>e_1/e_2\ge1`$, because $`\theta_2\ge\theta_1`$.

*Use of the mean condition.* We have $`g_i/e_i=1+c_it`$, so $`c_1+c_2\ge m_1+m_2`$ says $`g_1/e_1+g_2/e_2\ge2+\theta_1+\theta_2`$. Insert $`g_1=1-1/P`$ and $`g_2=1+1/U`$:

```math
\frac1{Ue_2}-\frac1{Pe_1}\ge-\Big(\frac{w_1}{e_1}+\frac{w_2}{e_2}\Big),\qquad\text{that is,}\qquad e_2U-e_1P\le PU\,(e_2w_1+e_1w_2).
```

Since $`K_2\ge K_1`$ and $`U>P`$, also $`K_1P(P-1)+K_2U(U+1)>K_1P^2+K_2U^2`$. With $`v=U/P`$, (2.1) gives $`-tZ'<-P^2N(v)`$, where

```math
N(v)=K_1+K_2v^2-v\,(e_2w_1+e_1w_2).
```

It remains to show $`N(v)\ge0`$ for $`v\ge v_0:=e_1/e_2`$.

*Fact: $`K(\theta)\ge e^{-\theta}w(\theta)`$.* The difference is $`h(\theta)=\theta-1+(1+\theta)e^{-2\theta}`$, with $`h(0)=0`$ and $`h'=1-(1+2\theta)e^{-2\theta}\ge0`$.

By this fact, $`N(v_0)=(K_1-e_1w_1)+v_0^2(K_2-e_2w_2)\ge0`$. For $`v\ge v_0`$ we have $`N'(v)\ge2K_2v_0-e_2w_1-e_1w_2`$. Here $`K_2v_0\ge e_2w_2v_0=e_1w_2`$ and $`K_2v_0\ge K_1\ge e_1w_1\ge e_2w_1`$. So $`N'\ge0`$, and $`N\ge0`$.

*End of the proof.* At $`t=T^*_1>0`$ (with $`T^*_1<T^*_2`$) we have $`\lambda>1`$, and at $`t=T^*_2`$ we have $`\lambda<1`$. So there is at most one crossing in all. If $`c_1+c_2>m_1+m_2`$, then $`\lambda>1`$ near 0 and $`\lambda\to0`$, so there is exactly one. $`\square`$

**Theorem 3 (no weaker condition on the mortality ratio will do).** *For every ratio $`R>1`$ there are $`m_1/m_2=R`$, equal $`c_1=c_2`$ with mean c > mean m, and $`d<1/2`$ with exactly three crossings, hence two windows.*

*Proof.* Let $`m=(1+a,1-a)`$ with $`(1+a)/(1-a)=R`$, and $`c_1=c_2=1+\varepsilon`$. First let $`\varepsilon=0`$. Then

```math
y_i=\frac{e^{m_it}}{1+t}-1=\pm at+\frac{1+a^2}2t^2+\frac{C_i}6t^3+O(t^4),\qquad C_1+C_2=-4,
```

where $`C_i=m_i^3-3m_i^2+6m_i-6`$. So

```math
d(y_1+y_2)+y_1y_2=\big[d(1+a^2)-a^2\big]t^2-\tfrac23\,d\,t^3+O(t^4).
```

Take $`d`$ slightly above $`a^2/(1+a^2)<1/2`$. Then the bracket is small and positive. For very small $`t`$ the first term wins and $`\lambda<1`$. A little later the second term wins and $`\lambda>1`$. So there are small $`t_1<t_2`$ with $`\lambda(t_1)<1<\lambda(t_2)`$. Both inequalities survive for small $`\varepsilon>0`$. Then also mean c > mean m, so $`\lambda>1`$ near 0. With $`\lambda\to0`$ there are at least three crossings. By Theorem 1 there are exactly three. $`\square`$

So, writing each ratio as larger over smaller, the infimum of the mortality ratio over all cases with more than one crossing is 1 and is not attained; the least ratio of the $`c_i`$ is 1 and is attained. (Both statements are for mean c > mean m.) Theorem 3 does not say that all parameters with unequal mortality have a second window.

**Proposition 1 (shape of $`r`$).** *Two patches, $`m_1=m_2=m`$. Then $`r=\ln\lambda`$ has at most one local maximum. If mean c > mean m, it increases and then decreases.*

*Proof.* Let $`s=c_1+c_2`$, $`p=c_1c_2`$, $`D=c_1-c_2`$. If $`s=0`$ then $`r=-mt`$; let $`s>0`$. The formula for the larger root of a quadratic gives $`r=\ln R(t)-mt`$ with

```math
R=L+\sqrt E,\qquad L=\tfrac q2(2+st),\qquad E=\tfrac14\big[q^2D^2t^2+4d^2(1+st+pt^2)\big].
```

For a quadratic $`E`$ one has $`(\sqrt E)''=KE^{-3/2}`$ with a constant $`K`$. Here $`K`$ has the sign of $`(1-2d)D^2`$. So $`R''=KE^{-3/2}`$.

If $`K\le0`$, then $`R`$ is concave, so $`\ln R`$ is concave and $`r`$ has at most one local maximum.

Let $`K>0`$. Then $`R'`$ increases from $`R'(0)=s/2>0`$. The sign of $`(\ln R)''`$ is the sign of $`RR''/R'^2-1`$. We show that $`RR''/R'^2`$ decreases. Its logarithmic derivative is $`R'/R-\frac32E'/E-2R''/R'`$, so it is enough that $`R'/R\le\frac32E'/E`$. As $`R`$ is a sum of two terms,

```math
\frac{R'}R\le\max\Big(\frac{L'}L,\frac{E'}{2E}\Big).
```

The second entry is at most $`\frac32E'/E`$. For the first, $`L'/L=s/(2+st)`$, and we need $`3E'(2+st)\ge2sE`$. Compare the coefficients (all times 4):

| power of $`t`$ | left | right |
|---|---|---|
| 0 | $`24d^2s`$ | $`8d^2s`$ |
| 1 | $`12q^2D^2+48d^2p+12d^2s^2`$ | $`8d^2s^2`$ |
| 2 | $`6sq^2D^2+24sd^2p`$ | $`2sq^2D^2+8sd^2p`$ |

So $`(\ln R)''`$ changes sign at most once, from $`+`$ to $`-`$. Hence $`r'`$ first increases and then decreases, with $`r'(0)=\text{mean }c-m`$ and $`r'\to-m`$. Therefore $`r'`$ changes from $`+`$ to $`-`$ at most once, and if $`r'(0)>0`$ it changes sign exactly once. $`\square`$

## 3. Equal mortality, one common pool

**Pool dispersal.** Let $`\pi_i>0`$, $`\sum\pi_i=1`$, $`d>0`$, and

```math
S=(1-d)\,I+d\,\pi\mathbf 1^{T}.
```

A share $`1-d`$ stays. A share $`d`$ enters a common pool and settles in patch $`i`$ with probability $`\pi_i`$. With uniform $`\pi`$ this is the island model $`S=(1-d)I+dJ/n`$, where $`J`$ is the matrix of ones. The value $`d`$ may exceed 1 as long as $`S\ge0`$.

*Every* irreducible column-stochastic $`2\times2`$ matrix has this form: for off-diagonal entries $`A`$ (from 1 to 2) and $`B`$ (from 2 to 1), $`d=A+B`$ and $`\pi=(B,A)/(A+B)`$. **For the source's symmetric matrix the pool parameter is twice the source's $`d`$.**

Let $`p=\min\pi_i\le1/2`$ and $`\kappa=(1-2p)/\sqrt{p(1-p)}`$. For uniform $`\pi`$, $`\kappa=(n-2)/\sqrt{n-1}`$. ($`\kappa`$ is the skewness of a random variable that is 1 with probability $`p`$ and 0 otherwise.)

**Theorem 4.** *Equal mortality $`m`$, pool dispersal. There is a single switch for every $`c`$ with $`\sum\pi_ic_i>m`$ if and only if*

```math
d\ge1\qquad\text{or}\qquad\frac d{1-d}\ge\frac{9\kappa^2}{32}=\frac{9(1-2p)^2}{32\,p(1-p)} .
```

*For the island model the second condition is $`d/(1-d)\ge9(n-2)^2/(32(n-1))`$.*

*Consequences.*

* (a) $`n=2`$ and symmetric $`S`$: always a single switch, since $`\kappa=0`$.
* (b) $`n=2`$ and $`S`$ not symmetric, so $`\pi\ne(\frac12,\frac12)`$: a second window occurs for every small enough $`d`$, with suitable $`c`$.
* (c) **For symmetric $`S`$ and equal mortality, the least number of patches with a second window is 3.** In the island model with $`n=3`$ it occurs exactly for $`d<9/73`$.
* (d) No condition such as "$`S`$ positive semidefinite", "$`S^{-1}`$ an M-matrix" or "all patches equivalent" forces a single switch. All of these hold for every island matrix with $`0<d<1`$.

*Proof.* Choose units with $`m=1`$. Put $`e=e^{-t}`$, $`q=1-d`$, $`w_i=1/(1-qg_i)`$, and write $`\mathrm E`$ for the average with weights $`\pi_i`$.

**Step 1: an equation for the crossings.** The eigenvalue equation $`SGx=zx`$ reads $`qg_ix_i+d\pi_i\sum_jg_jx_j=zx_i`$. Solving for $`x_i`$ shows that $`\lambda`$ is the only root $`z>\max(\max_iqg_i,0)`$ of $`\sum_i\pi_i\,dg_i/(z-qg_i)=1`$. The left side decreases in $`z`$. So $`\lambda=1`$ if and only if $`qg_i<1`$ for all $`i`$ and

```math
F:=\sum_i\pi_i\frac{dg_i}{1-qg_i}=1,
```

and at such a time $`\lambda'`$ has the sign of $`F'`$. For the "if" part we show that $`F'<0`$ at every crossing. Then there is only one.

**Step 2: $`q=0`$.** Here $`F=\mathrm Eg=(1+t\,\mathrm Ec)e`$. At $`F=1`$ we get $`F'=e\,\mathrm Ec-1=(1-e)/t-1<0`$.

**Step 3: $`q\ne0`$.** Now $`F=\frac dq(\mathrm Ew-1)`$, so $`F=1`$ if and only if $`\mathrm Ew=1/d`$. From $`tg_i'=g_i(1-t)-e`$ and $`qg_i=1-1/w_i`$,

```math
t\,(\mathrm Ew)'=(1-t-qe)\,\mathrm Ew^2-(1-t)\,\mathrm Ew .\qquad\text{(3.1)}
```

**Step 4: $`q<0`$ (that is, $`d>1`$).** Then $`w_i<1`$, and we need (3.1) $`>0`$.

* If $`1-t-qe>0`$: use $`\mathrm Ew^2\ge(\mathrm Ew)^2=\mathrm Ew/d`$. The claim follows from $`(1-t-qe)-d(1-t)=q(1-t-e)>0`$, true since $`q<0`$ and $`1-t<e`$.
* Otherwise $`1-t\le qe<0`$, and $`(t-1+qe)\,\mathrm Ew^2\le(t-1)\,\mathrm Ew^2<(t-1)\,\mathrm Ew`$.

**Step 5: $`q>0`$, the easy part.** Then $`w_i>1`$, and we need (3.1) $`<0`$. If $`1-t-qe\le0`$, this is clear for $`t\le1`$. For $`t>1`$ use $`(t-1+qe)\,\mathrm Ew^2>(t-1)\,\mathrm Ew`$. From now on let $`1-t-qe>0`$.

**Step 6: mean and variance.** Write $`w_i=(1+x_i)/d`$ with $`\mathrm Ex=0`$ and $`\mathrm Ex^2=s^2`$. We have $`1/w_i=1-qg_i`$. The condition mean $`c\ge1`$ is $`\mathrm Eg\ge(1+t)e`$, which reads

```math
\mathrm E(1/w)\le h:=1-q(1+t)e .
```

*Moment lemma.* *$`1+\kappa s-s^2>0`$ and*

```math
\mathrm E\frac1{1+x}\ \ge\ \frac{1+\kappa s}{1+\kappa s-s^2}=\frac1{1-s^2/(1+\kappa s)} .
```

*Proof.* Let $`u=s\sqrt{(1-p)/p}`$ and $`l=-s\sqrt{p/(1-p)}`$. Then $`u+l=\kappa s`$ and $`ul=-s^2`$. If $`s=0`$ there is nothing to prove.

* *Upper bound for $`x_i`$.* By the Cauchy–Schwarz inequality $`x_i\le s\sqrt{(1-\pi_i)/\pi_i}\le u`$.
* *$`l>-1`$.* Since $`\mathrm E(x-\min x)(x-\max x)\le0`$, we get $`s^2\le-\min x\cdot\max x`$. So $`\min x\le-s^2/u=l`$. As $`x_i>-1`$ for all $`i`$, $`l>-1`$. Hence $`1+\kappa s-s^2=(1+u)(1+l)>0`$.
* *Comparison with a parabola.* Let $`Y`$ be the quadratic polynomial that agrees with $`1/(1+x)`$ at $`u`$, and at $`l`$ to first order. Then for $`-1<x\le u`$

```math
\frac1{1+x}-Y(x)=\frac{(x-l)^2(u-x)}{(1+x)(1+l)^2(1+u)}\ge0 .
```

* *Value.* $`\mathrm EY`$ depends only on $`\mathrm Ex`$ and $`\mathrm Ex^2`$. The law "$`u`$ with probability $`p`$, $`l`$ with probability $`1-p`$" has the same two moments. So $`\mathrm EY=\frac p{1+u}+\frac{1-p}{1+l}=\frac{1+\kappa s}{(1+u)(1+l)}`$. $`\square`$

**Step 7: two inequalities for $`s`$.** Let $`\eta=q/d`$, $`K=t-1+e>0`$ and $`W=1-(1+t)e>0`$. Then $`h=d(1+\eta W)`$ and $`1-t-qe=d(1-t-\eta K)`$. The mean condition and the moment lemma give

```math
\frac{s^2}{1+\kappa s}\le1-\frac1{1+\eta W}=\frac{\eta W}{1+\eta W}.\qquad\text{(3.2)}
```

Suppose (3.1) $`\ge0`$ at a crossing. Since $`\mathrm Ew=1/d`$ and $`\mathrm Ew^2=(1+s^2)/d^2`$, this says $`1+s^2\ge(1-t)/(1-t-\eta K)`$. So

```math
s^2\ge s_0^2:=\frac{\eta K}{1-t-\eta K}\qquad\text{and}\qquad1-t>\eta K.\qquad\text{(3.3)}
```

**Step 8: they contradict each other.** The function $`s\mapsto s^2/(1+\kappa s)`$ increases. So (3.2) holds for $`s_0`$ too, and it gives

```math
1+\kappa s_0\ \ge\ s_0^2\,\frac{1+\eta W}{\eta W}=\frac KW\cdot\frac{1+\eta W}{1-t-\eta K}.
```

Multiply by $`1-t-\eta K`$ and insert $`s_0`$:

```math
\kappa\sqrt{\eta K(1-t-\eta K)}\ \ge\ \frac KW-(1-t)+2\eta K.\qquad\text{(3.4)}
```

*Right side.* We have $`K/W>1+t/3`$. Indeed this says $`6+4t+t^2>(6-2t)e^t`$ for $`t>0`$. The coefficient of $`t^j`$ on the right is $`(6-2j)/j!`$: that is 6, 4, 1, 0, and then negative numbers. So the right side of (3.4) exceeds $`\frac43t`$.

*Left side.* We have $`K\le t^2/2`$ and $`1-t-\eta K<1`$. So the left side is at most $`\kappa\sqrt{\eta/2}\;t`$.

Hence $`\kappa^2\eta>32/9`$. This contradicts $`d/q=1/\eta\ge9\kappa^2/32`$. So $`F'<0`$ at every crossing, and the switch is single.

**Step 9: converse.** Let $`0<d<1`$ and $`\eta>32/(9\kappa^2)`$, with $`\kappa>0`$. As $`t\to0`$, $`K=t^2/2+O(t^3)`$ and $`K/W=1+t/3+O(t^2)`$. So (3.4) holds *strictly* for small $`t`$. Fix such a $`t`$. Take $`x=u`$ on one patch of weight $`p`$ and $`x=l`$ on the others, with $`s`$ slightly larger than $`s_0`$. For this law the moment lemma is an equality. So (3.2) holds strictly, and (3.1) $`>0`$.

Now define $`g_i`$ by $`w_i=(1+x_i)/d`$ and then $`c_i=(g_i/e-1)/t`$. By construction $`\sum\pi_ic_i>1`$, $`\lambda(t)=1`$ and $`\lambda'(t)>0`$. As $`\lambda>1`$ near 0 and $`\lambda\to0`$, there are at least 3 crossings and at least two windows.

It remains to see that $`c_i\ge0`$. From $`qg_i=1-d/(1+x_i)`$ we get $`g_i=1+x_i/\eta+O(t^2)`$ and $`c_i=1+x_i/(\eta t)+O(t)`$. Moreover $`l/(\eta t)\to-\sqrt{p/(2\eta(1-p))}>-1`$, because

```math
\eta>\frac{32\,p(1-p)}{9(1-2p)^2}>\frac p{2(1-p)},
```

which holds since $`64(1-p)^2\ge16>9\ge9(1-2p)^2`$. So $`c_i>0`$ for small $`t`$. $`\square`$

*Where 9/32 comes from.* It is the constant of an elementary fact: $`\alpha t^2+\beta t^3+\gamma t^4`$ with $`\beta<0<\alpha,\gamma`$ has a local maximum and minimum at positive $`t`$ if and only if $`9\beta^2>32\alpha\gamma`$.

**Proposition 2 (a test for a general symmetric $`S`$).** *Let $`S`$ be symmetric, doubly stochastic and irreducible, and let all $`m_i=1`$. Let $`\mathcal R=S(I-S)^{-1}`$ on vectors with sum 0, and $`\mathcal R\mathbf 1=0`$. If some $`v`$ with $`\sum v_i=0`$ and $`v_i>-1`$ satisfies*

```math
v^{T}\mathcal Rv=\frac n2\qquad\text{and}\qquad v^{T}\mathcal R\,\mathrm{diag}(v)\,\mathcal Rv>\frac{2n}3,
```

*then some $`c`$ with mean $`c>1`$ has at least two windows.*

*Proof.* Let $`c=\mathbf 1+v`$, $`C=\mathrm{diag}(c)`$, $`V=\mathrm{diag}(v)`$ and $`\theta=t/(1+t)`$. Then $`S(I+tC)=(1+t)\,S(I+\theta V)`$. Expand the Perron eigenvector $`x=\mathbf 1+\theta x_1+\theta^2x_2+\dots`$ of $`S(I+\theta V)`$ with fixed sum $`n`$. The equation gives $`x_1=\mathcal Rv`$ and $`x_2=\mathcal RVx_1`$. Adding the rows shows that the Perron root is $`1+\theta\,v^Tx/n`$, that is,

```math
1+A\theta^2+B\theta^3+O(\theta^4),\qquad A=\frac{v^T\mathcal Rv}n,\quad B=\frac{v^T\mathcal RV\mathcal Rv}n .
```

So

```math
\ln\lambda=\big(A-\tfrac12\big)t^2+\big(\tfrac13-2A+B\big)t^3+O(t^4).
```

For $`A=\frac12`$ the cubic coefficient is $`B-\frac23>0`$. Multiply $`v`$ by a number slightly below 1. The quadratic coefficient becomes slightly negative, so $`\lambda<1`$ and then $`\lambda>1`$ at small times. Then raise all $`c_i`$ slightly, so that mean $`c>1`$ and $`\lambda>1`$ near 0. $`\square`$

## 4. Many patches, equal mortality

**Theorem 5.** *Let $`W(n)`$ be the largest number of windows for $`n\ge2`$ patches with equal mortality $`m`$, symmetric doubly stochastic $`S`$ with all entries positive, and mean $`c>m`$. Then*

```math
n-1\ \le\ W(n)\ \le\ \frac{n(n+3)}4 .
```

$`W(2)=1`$ by Theorem 2. So $`k`$ windows are possible with $`k+1`$ patches, and $`k`$ windows need $`n(n+3)\ge4k`$.

### Step 1: weak dispersal

Let $`m=1`$. Let $`L`$ be the Laplacian of a connected graph on $`n`$ nodes with positive edge weights, $`V=\mathrm{diag}(v)`$, and for $`x>0`$

```math
\mu(x)=\lambda_{\max}(xV-L),\qquad h(x)=\frac{\mu(x)}{x^2} .
```

Take $`S=I-\varepsilon^2L`$, $`c=\mathbf 1+\varepsilon v`$ and $`t=\varepsilon x`$. Then $`\ln g_i=-t+\ln(1+c_it)=\varepsilon^2(xv_i-x^2/2)+O(\varepsilon^3)`$. The matrix $`SG`$ has the same eigenvalues as the symmetric matrix $`G^{1/2}SG^{1/2}=I+\varepsilon^2(xV-L-\frac{x^2}2I)+O(\varepsilon^3)`$. So

```math
\lambda(\varepsilon x)-1=\varepsilon^2\Big(\mu(x)-\frac{x^2}2\Big)+O(\varepsilon^3),\qquad\text{uniformly for }x\text{ in a compact set}.
```

Hence at any finite set of points with $`h\ne\frac12`$, $`\lambda-1`$ has the sign of $`h-\frac12`$ for small $`\varepsilon`$.

*The level may be changed.* Replacing $`V`$ by $`sV`$ and leaving $`L`$ turns $`h(x)`$ into $`s^2h(sx)`$. So the level $`\frac12`$ may be replaced by any level $`H>0`$: for finitely many points with $`h\ne H`$ there are parameters for which $`\lambda-1`$ has the signs of $`h-H`$.

*Value at 0.* If $`\sum v_i=0`$, second-order perturbation of the simple eigenvalue 0 of $`-L`$ gives $`h(0+)=a(L,v):=v^TL^+v/n`$, where $`L^+`$ is the pseudo-inverse.

### Step 2: peaks and troughs of h

**Claim P(n), $`n\ge2`$.** *There is $`\vartheta_n>0`$ such that for every $`\zeta>0`$ there are a connected $`L`$, a vector $`v`$ with $`\sum v_i=0`$, and points*

```math
y_1>z_1>y_2>z_2>\dots>z_{n-2}>y_{n-1}>0
```

*with $`\lvert a(L,v)-\frac12\rvert<\zeta`$, $`h(y_i)>\frac12-\zeta`$ for all $`i`$, and $`h(z_i)<\frac12-\vartheta_n`$ for all $`i`$.*

So $`h`$ has $`n-1`$ peaks near $`\frac12`$ and between them $`n-2`$ troughs that stay below $`\frac12`$ by a fixed amount.

*P(2).* Take $`v=(1,-1)`$ and $`L=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}`$. Then $`h(x)=(\sqrt{1+x^2}-1)/x^2`$ and $`a=\frac12`$. Take $`y_1`$ small. There are no points $`z_i`$; put $`\vartheta_2=1`$.

*P(n) implies P(n+1).* Take $`(L_0,v_0)`$ from P(n) with $`\zeta/4`$, and $`\zeta`$ small. Let $`a=a(L_0,v_0)`$. For small $`D>0`$:

* lower $`v_0`$ by $`D`$ on all old nodes;
* add a node with value $`nD`$, so that the new sum is 0 again;
* join it to one old node by an edge of weight $`w=(n^2/a)D^2`$.

*(a) The old points.* At the fixed points $`y_i,z_i`$ the largest eigenvalue changes by $`O(D)`$. (The new node alone would give $`nDx-w=O(D)`$, while $`\mu\ge0`$ on the old nodes because $`\sum v_0=0`$.) So the inequalities there persist.

*(b) New points at $`x=Dy`$, with $`y`$ in a compact subset of $`(0,\infty)`$.* Without the new edge and for $`D=0`$, the matrix is $`-L_0\oplus0`$. It has the double eigenvalue 0, with eigenvectors $`\mathbf 1/\sqrt n`$ on the old nodes and the new node, and a gap below. The remaining terms are $`O(D)`$. To second order, the compression to the plane of the two eigenvectors is $`D^2M(y)+O(D^3)`$ with

```math
M(y)=\begin{pmatrix}ay^2-y-\sigma/n&\sigma/\sqrt n\\\sigma/\sqrt n&ny-\sigma\end{pmatrix},\qquad\sigma=\frac{n^2}a .
```

(The term $`ay^2`$ comes from $`v_0`$ through $`L_0^+`$, everything else is first order.) So $`h(Dy)=\gamma(y)+O(D)`$ with $`\gamma(y)=\lambda_{\max}(M(y))/y^2`$.

*Below $`a`$ everywhere.* The matrix $`M(y)-ay^2I`$ has the first diagonal entry $`-y-\sigma/n<0`$ and the determinant

```math
\Big(y+\frac\sigma n\Big)\big(ay^2-ny+\sigma\big)-\frac{\sigma^2}n=ay^3+\Big(\frac{a\sigma}n-n\Big)y^2=ay^3>0,
```

because $`\sigma=n^2/a`$. So it is negative definite, and $`\gamma(y)<a`$ for all $`y>0`$.

*Back to $`a`$ at 0.* Perturbation of the kernel of $`M(0)`$ gives $`\gamma(0+)=(na+n^2/\sigma)/(n+1)=a`$.

So put $`z_{n-1}=D`$ (that is $`y=1`$), where $`h\to\gamma(1)<a`$ as $`D\to0`$. And put $`y_n=Dy_0`$ with $`y_0<1`$ so small that $`\gamma(y_0)>a-\zeta/4`$.

*(c) The constants.* The number $`\gamma(1)-a`$ is negative and depends only on $`n`$ and, continuously, on $`a`$ near $`\frac12`$. So $`\vartheta_{n+1}:=\frac12\min(\vartheta_n,\lvert\gamma(1)-a\rvert_{a=1/2})`$ works for all small $`\zeta`$. The new value of $`a(L,v)`$ is

```math
\frac{na+(nD)^2/w}{n+1}+O(D)=a+O(D).
```

(It is the energy of the flow on the graph with sources $`v`$, divided by the number of nodes. The new edge carries the flow $`nD`$.) For small $`D`$ all of P(n+1) holds. $`\square`$

### Step 3: lower bound

Take P(n) with $`\zeta<\vartheta_n/2`$ and $`\zeta<\frac12`$. Choose a level $`H>0`$ between $`\frac12-\vartheta_n`$ and $`\frac12-\zeta`$, also below $`a`$. Rescale so that $`H`$ becomes $`\frac12`$. Put $`c=\mathbf 1+\varepsilon(v+\varrho\mathbf 1)`$ and $`S=I-\varepsilon^2L`$. For small $`\varrho>0`$ the strict signs at the points $`y_i,z_i`$ persist, and mean $`c>1`$. For small $`\varepsilon`$ they pass to $`\lambda-1`$ at the times $`\varepsilon y_i,\varepsilon z_i`$. Then mix $`S`$ with a tiny multiple of $`J/n`$, so that all entries are positive.

Now $`\lambda>1`$ just after 0 and $`\lambda\to0`$ at infinity. The $`n-1`$ times $`\varepsilon y_i`$ with $`\lambda>1`$ are separated by the $`n-2`$ times $`\varepsilon z_i`$ with $`\lambda<1`$. So there are at least $`n-1`$ windows. $`\square`$

### Upper bound

Crossings are zeros of

```math
\det\big(e^tI-S(I+tC)\big)=\sum_{j=0}^ne^{jt}P_j(t),\qquad\deg P_j\le n-j,\quad P_n=1 .
```

Such a function, if it is not identically 0, has at most $`N-1`$ real zeros with multiplicity, where $`N`$ is the sum of $`\deg P_j+1`$ over the $`P_j\ne0`$. This is classical.

*Proof by induction on $`N`$.* For $`N=1`$ the function is a constant $`\ne0`$ times $`e^{jt}`$ and has no zero. For $`N>1`$ multiply by $`e^{-kt}`$ for some $`k`$ with $`P_k\ne0`$. This changes no zero. Then differentiate. The polynomial $`P_k`$ becomes $`P_k'`$, and every other $`P_j`$ becomes $`P_j'+(j-k)P_j`$, which has the same degree. So $`N`$ drops by exactly 1, and the derivative has at most $`N-2`$ zeros. By Rolle's theorem the function has at most $`N-1`$.

Hence there are at most

```math
\sum_{j=0}^n(n-j+1)-1=\frac{(n+1)(n+2)}2-1
```

real zeros with multiplicity. One of them is $`t=0`$. On the other hand, $`W`$ windows with $`\lambda>1`$ near 0 give at least $`2W-1`$ crossings counted with multiplicity (two windows that touch share a zero of even order). So $`2W\le n(n+3)/2`$. This part uses only that $`S`$ is column-stochastic and mean $`c>m`$. $`\square`$

*Remark.* In the weak-dispersal limit of Step 1 with $`\sum v_i>0`$ at most $`n`$ windows are possible. The polynomial $`\det(\frac{x^2}2I-xV+L)`$ has degree $`2n`$ and the zero $`x=0`$, so there are at most $`2n-1`$ crossings.

## 5. General survival curves

This section is a remark. It shows that the bound in Theorem 1 belongs to the special functions $`g_i`$.

**Proposition 3.** *For two patches, any $`0<d<1`$ and any $`N`$ there are smooth $`g_i`$ with $`g_i(0)=1`$, $`g_i\to0`$, $`\ln g_i`$ concave, and at least $`N`$ windows.*

*Proof.* Take $`g_1=e^{-t}`$. This is the case $`r=1`$ of Lemma 1, so $`\psi=-\ln H(g_1)`$ has $`\psi(0)=0`$ and $`\psi''=X(a+b-1)>0`$. Let $`\ln g_2=-\psi+\varepsilon w`$ on $`[0,N+2]`$, where $`w`$ is smooth, supported in $`[1,N+1]`$, and has at least $`N`$ positive bumps separated by negative ones. For small $`\varepsilon`$ the function $`\ln g_2`$ is concave on $`[0,N+2]`$ and can be continued concavely to $`-\infty`$. By (0.2) $`\lambda-1`$ has the sign of $`w`$ on $`[1,N+1]`$. (On $`(0,1)`$ we have $`\lambda=1`$. Adding a small multiple of $`-t`$ to $`\ln g_2`$ makes $`\lambda<1`$ there and keeps the strict signs.) $`\square`$

**Remark.** $`r`$ may have two maxima although the switch is unique. Take a case with two windows and lower $`d`$ continuously, just past the value at which the inner minimum of $`r`$ touches 0. This works because $`\lambda`$ decreases in $`d`$, strictly when $`g_1\ne g_2`$.

## 6. Notes on three printed formulas

These notes concern formulas in Sections 3.4 and 5.3 of the source. We read $`r=\ln\lambda`$, which is what the source states after its matrix (20). With this reading none of the notes affects the results of the source used here.

* **Formula (19)** prints $`y\ln g_1+(1-y)\ln g_2`$, with $`y`$ the share of patch 1. By Section 0 the factor per release is $`yg_1+(1-y)g_2=\lambda`$, so $`r=\ln(yg_1+(1-y)g_2)`$. The printed expression is an average of logarithms. By Jensen's inequality it is smaller than $`\ln\lambda`$ whenever $`g_1\ne g_2`$.
* **Limit for $`d\to1`$.** The printed value $`\ln\frac{g_1+g_2}2`$ is the value of $`r`$ at $`d=\frac12`$. As $`d\to1`$, $`\lambda\to\sqrt{g_1g_2}`$.
* **Formula (18)**, and the map printed just before it, have $`d`$ and $`1-d`$ interchanged relative to (7), (9) and (20). The conjecture is for all $`0<d<1`$, so nothing here depends on this.

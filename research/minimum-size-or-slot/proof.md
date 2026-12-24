# Proofs

> AI-generated, read by two AI referees, no human review. The second read the version corrected after the first report. The corrections both asked for are in this text. A third AI session read a longer write-up of these proofs, found no wrong statement, and asked for reasons that are now also given here (Theorems 5'(b), 6(d) and 7, and Section 7). Nothing here is in Lean.

**Theorem** and **Lemma** mean: proved here on paper. **Certified** means: computed with interval arithmetic, which keeps track of every rounding error. **Evidence** means: ordinary floating point only.

Lemma 1, Lemma 2, the existence of a best rule and the zero-or-full form of the best rule are standard or already in the source paper. They are included so that the text can be read on its own. Everything is a statement about a model, not about a real stock.

Contents: [1 the model](#1-the-model) · [2 number of switches](#2-the-number-of-switches) · [3 one minimum size](#3-when-is-one-minimum-size-best) · [4 no upper limit on fishing](#4-no-upper-limit-on-fishing) · [5 other growth laws](#5-other-growth-laws) · [6 the size of the gain](#6-the-size-of-the-gain) · [7 certificates](#7-certificates) · [8 maturity size](#8-maturity-size-is-not-a-monotone-influence) · [9 the food level](#9-the-food-level)

## 1. The model

Units: the natural death rate is $`M=1`$ and the largest possible length is 1. Put $`k=K/M`$ (growth rate over death rate) and $`\varphi=F_{\max}/M\in(0,\infty)`$ (largest fishing rate over death rate). The amount of food is $`z`$, and the food level is $`f=z/(z+h)\in(0,1)`$ with $`h>0`$. Length at birth is $`x_b`$, length at maturity is $`m`$, with $`0\le x_b<m<1`$.

* Length at age $`a`$: $`x'=k(f-x)`$, $`x(0)=x_b`$, so $`x(a)=f-(f-x_b)e^{-ka}`$.
* Survival: $`S'=-(1+u)S`$, $`S(0)=1`$, with fishing rate $`0\le u(a)\le\varphi`$.
* Age limit $`A\in(0,\infty]`$.

In a steady state let $`n_0`$ be the number of births per unit of time. Then

```math
r f R=1,\quad R=\int_{x\ge m}Sx^3\,da;\qquad f n_0E=1-z,\quad E=\int Sx^2\,da;\qquad Y=n_0\int uSx^3\,da .
```

The first equation says that births replace deaths. The second says that the food eaten equals the food produced. $`Y`$ is the yield. Hence

```math
Y=\frac{1-z}{f}\,q(u),\qquad q(u)=\frac{\int uSx^3\,da}{E},\qquad R=B:=\frac1{rf},\qquad 1-z=1-\frac{hf}{1-f}.
```

So $`q`$ is the yield per unit of food. The food production $`1-z`$ is positive exactly for $`f<f_1:=1/(1+h)`$. The parameters are $`k,\varphi,m,x_b,h,r`$ and $`A`$.

**The age limit is not treated as in the source paper.** For finite $`A`$ we take births $`=n(0)`$: births replace all fish, including those that reach the age limit. The source paper's problem with an age limit uses the balance births $`=n(0)-n(A)`$, that is, $`R=B(1-S(A))`$. For that balance the end value in Lemma 2 is $`S(A)(x(A)^3-pB)`$ instead of $`S(A)x(A)^3`$, and its sign is not fixed. The proof of Theorem 1 then gives **at most 4 switches**, and at most 3 if $`pB\le x(A)^3`$ (see [Remark (e)](#2-the-number-of-switches)). No case with 4 was found. All statements below with a finite $`A`$ are for births $`=n(0)`$. Without an age limit the two problems are the same.

Let $`\rho(f)=rf\int_{x\ge m}e^{-a}x^3\,da`$ (no fishing), and let $`R_\varphi(f)`$ be $`rf\int_{x\ge m}Sx^3\,da`$ with $`u=\varphi`$ at all ages. A steady state with food level $`f`$ exists exactly if $`R_\varphi(f)\le1\le\rho(f)`$, since $`R`$ takes all values in between. Both functions increase with $`f`$. The food levels $`f\le f_1`$ that are possible form a compact interval.

**Lemma 1 (a linear programme).** Fix $`f`$. The set $`\mathcal K`$ of functions $`S`$ with $`S(0)=1`$ and $`-(1+\varphi)S\le S'\le-S`$ is convex and compact for locally uniform convergence, and $`N=\int uSx^3=\int(-S'-S)x^3`$, $`R`$ and $`E`$ are linear and continuous on it. So the best $`q`$ at $`f`$ is attained. If $`R_\varphi(f)<1<\rho(f)`$, a rule $`u`$ with $`R=B`$ is best at $`f`$ exactly if there are numbers $`p,q`$ such that $`u`$ maximises $`N+pR-qE`$ over $`\mathcal K`$ and the maximum is $`pB`$.

*Proof.* The conditions on $`S`$ are linear. Compactness is the theorem of Arzelà and Ascoli together with $`S\le e^{-a}`$. The best ratio $`q`$ is the number for which the maximum of $`N-qE`$ under $`R=B`$ is 0. Since $`B`$ is an interior point of $`R(\mathcal K)`$, a multiplier $`p`$ exists. Conversely, if $`u`$ reaches the maximum $`pB`$ and has $`R=B`$, then $`N=qE`$, and any other rule with $`R=B`$ has $`N-qE\le0`$. ∎

If $`R_\varphi(f)=1`$ or $`\rho(f)=1`$, only one rule is possible (always fish, or never), and there is nothing to decide. The best $`q`$ is upper semicontinuous in $`f`$ on a compact interval, so a best food level exists too.

**Lemma 2 (the switching function).** Let $`V(a)`$ be the largest value of $`\int_a(uSx^3+pSx^3\mathbf 1_{x\ge m}-qSx^2)/S(a)`$, and $`s=x^3-V`$. A maximiser fishes at full rate where $`s>0`$ and not at all where $`s<0`$. With

```math
G(x)=(1+3k)x+q-3kf-p\,x\,\mathbf 1_{x\ge m}
```

we have $`(Ss)'=-Sx^2G`$. So the function $`W:=Ss`$ is

```math
W(a)=\int_a^\infty Sx^2G\,da\ \ (A=\infty),\qquad W(a)=S(A)x(A)^3+\int_a^ASx^2G\,da\ \ (A<\infty),\qquad W(0)=x_b^3-pB .
```

*Proof.* $`V'=V-px^3\mathbf 1_{x\ge m}+qx^2-\max_uu(x^3-V)`$. Subtract this from $`(x^3)'=3kx^2(f-x)`$ to get $`s'=(1+u)s-x^2G`$. $`V`$ is bounded and $`S\to0`$; for finite $`A`$, $`V(A)=0`$. The value $`V(0)=pB`$ is Lemma 1. ∎

So a fish is worth catching at age $`a`$ if $`W(a)>0`$, and the whole question is how often $`W`$ changes sign.

## 2. The number of switches

**Theorem 1.** For all parameters, all $`f`$ and all multipliers, $`W`$ changes sign at most three times, and if three times, then in the order leave, fish, leave, fish. If $`p\le0`$, $`W`$ changes sign at most once, from $`-`$ to $`+`$. Unless $`p=1+3k`$ and $`q=3kf`$, $`W`$ vanishes at isolated ages only, so every best rule at that $`f`$ has fishing rate zero or full, with at most three switches. If $`p=1+3k`$ and $`q=3kf`$, some best rule still has at most three switches.

*Proof.* Put $`c=3kf-q`$. Then

```math
G=(1+3k)x-c\ \text{ for } x<m\ \text{(juveniles)},\qquad G=(1+3k-p)x-c\ \text{ for } x\ge m\ \text{(adults)}.
```

These are two straight lines, and both pass through $`-c`$ at $`x=0`$. "Signs" below are listed for growing $`x`$, which is the same as growing age.

*Signs of $`G`$.*

* $`p\le0`$. Both slopes are positive and the jump at $`m`$ is upward or zero. The signs are $`(-,+)`$ or a part of it.
* $`p>0`$, $`c>0`$. Each line starts negative at $`x=0`$, so it is $`(-,+)`$ or a part of it. Together at most $`(-,+,-,+)`$.
* $`p>0`$, $`c\le0`$, not the exceptional case $`p=1+3k`$, $`c=0`$. The juvenile line is positive for $`x>0`$. The adult line starts at $`-c\ge0`$, so it is $`(+,-)`$ or a part of it. Together at most $`(+,-)`$.

So $`G`$ has at most three changes of sign, and three only as $`(-,+,-,+)`$. If a sign $`+`$ is appended at the end, the same is true: an appended $`+`$ adds a change only if the last sign is $`-`$, and then the list is at most $`(-,+,-)`$.

*From $`G`$ to $`W`$.* $`W'=-Sx^2G`$. Let $`W`$ change sign at an age, and look at the next sign block of $`W`$ or, for the last one, at the end. For $`A=\infty`$, $`W`$ tends to 0 at the end. In each sign block of $`W`$ except the first, $`W`$ starts from 0. In each block except possibly the last, it returns to 0. If $`W>0`$ on a block that returns to 0, then $`G`$ is positive somewhere late in the block, because $`W`$ falls there; if $`W<0`$, then $`G`$ is negative there. For $`A=\infty`$ the last block returns to 0 as well. So the list of signs of $`W`$ is contained, in order, in the list of signs of $`G`$. For $`A<\infty`$ the end value of $`W`$ is $`S(A)x(A)^3>0`$, so the last sign of $`W`$ is $`+`$, and the list is contained in that of $`G`$ with $`+`$ appended. This proves the bound of three, the order, and the case $`p\le0`$.

*Free arcs.* Between two zeros of $`W`$ the function $`G`$ takes both signs or vanishes. $`G`$ is piecewise linear in $`x`$ with two pieces, so zeros of $`W`$ can only accumulate if $`G=0`$ on an interval. If $`W=0`$ on an interval then $`G=0`$ there. For juveniles this is impossible, since $`1+3k>0`$. For adults it means $`p=1+3k`$ and $`q=3kf`$. If $`A<\infty`$, then in that case $`W=S(A)x(A)^3>0`$ for all adults, so there is no free arc. If $`A=\infty`$, then $`W=0`$ at all adult ages, and $`G=(1+3k)x>0`$ for juveniles gives $`W>0`$ there. So juveniles are fished at full rate and the rule for adults is arbitrary, as long as $`R=B`$. All these rules have the same $`N-qE=pB`$, hence the same $`q`$. One of them leaves the adults alone up to an age and then fishes at full rate, since $`R`$ takes every value between the extremes: fish, leave, fish, with two switches. ∎

**Remarks.** (a) The free arc needs $`A=\infty`$ and also $`x_b>0`$: $`W(0)=x_b^3-pB`$ must be positive. The source paper's argument, that the rate is always zero or full, does not mention this coincidence. Its conclusion is correct for its own problem, which has a finite age limit with births $`=n(0)-n(A)`$: there a free arc on adults needs $`W=0`$ at the end, so $`pB=x(A)^3`$, so $`W(0)=x_b^3-x(A)^3<0`$, while $`G>0`$ on juveniles forces $`W(0)>0`$. The coincidence never changes the best yield.

(b) $`G`$ jumps down at $`m`$. In the pattern with three switches the adult part starts with $`G<0`$ and $`W<0`$. So $`W`$ has a corner at $`m`$, and no switch sits exactly at $`m`$ except in boundary cases.

(c) If $`x_b=0`$ then $`W(0)=-pB<0`$ for $`p>0`$, so the youngest fish are left alone. The possible patterns are leave–fish, leave–fish–leave, and leave–fish–leave–fish.

(d) The bound of three also holds if fish below $`m`$ have half the adult fecundity. (The source paper's smoothing formula, used for its numerics only, has this limit when the smoothing becomes sharp. The smooth formula itself is treated in [smooth-births.md](smooth-births.md).) Then $`G=(1+3k-p/2)x-c`$ for juveniles and $`(1+3k-p)x-c`$ for adults. For $`p\le0`$ both slopes are positive and the jump is upward: one change. For $`p>0`$ and $`c>0`$ each line is $`(-,+)`$ or a part. For $`p>0`$ and $`c\le0`$ each line is $`(+,-)`$ or a part, and once the first line is negative the second is negative too, since it is lower: at most $`(+,-)`$. There is one more coincidence: if $`p=2(1+3k)`$ and $`q=3kf`$ then $`G=0`$ on juveniles and $`G<0`$ on adults. With an age limit and $`W(a_m)=0`$, the rule for juveniles is then arbitrary as long as $`R=B`$. On adults $`G<0`$, so $`W`$ rises from $`0`$ and adults are fished from maturity on. As in Theorem 1, one of these rules fishes juveniles up to one age and then leaves them until maturity, so some best rule still has at most three switches.

(e) *The balance of the source paper.* With births $`=n(0)-n(A)`$ the constraint is $`R+B\,S(A)=B`$. The survivors at $`A`$ then carry the value $`pB`$ each, so $`V(A)=pB`$ and $`W(A)=S(A)(x(A)^3-pB)`$. If $`pB\le x(A)^3`$ the end value is $`\ge0`$ and the bound of three holds as before. If $`pB>x(A)^3`$ the end value is negative, and $`-`$ is appended to the signs of $`G`$. This gives at most $`(-,+,-,+,-)`$: four switches, and four only as leave, fish, leave, fish, leave. A referee's random search (about 17,000 linear programmes, many of them on grids that were too coarse to count for much, and about 3,740 cases with a more exact solver) found no case with four, and never $`pB>x(A)^3`$.

(f) Three switches do occur: see C1 in [Section 7](#7-certificates).

## 3. When is one minimum size best?

**Lemma 3.** $`A=\infty`$. For every rule, with $`q`$ its yield per food and $`X=\int Sx^3/\int Sx^2`$,

```math
x_*:=\frac{3kf-q}{1+3k}=X-\frac{x_b^3}{(1+3k)E}.
```

*Proof.* Integrate $`(Sx^3)'=-(1+u)Sx^3+3kSx^2(f-x)`$ from 0 to $`\infty`$: $`qE=\int uSx^3=x_b^3+3kfE-(1+3k)\int Sx^3`$. ∎

So at a fixed food level, a high yield is the same as a small mean length of the stock, weighted by food eaten (up to the term with $`x_b`$). For finite $`A`$, replace $`x_b^3`$ by $`x_b^3-S(A)x(A)^3`$.

**Lemma 4.** $`A=\infty`$, $`R_\varphi(f)<1<\rho(f)`$. Then every multiplier has $`p>0`$.

*Proof.* If $`p\le0`$, the best rule is one minimum size with a switch age $`c`$, $`0<c<\infty`$, and $`W(c)=0`$. Let $`E_+,C_+`$ be the integrals of $`Sx^2,Sx^3`$ over ages above $`c`$, and $`X_h=C_+/E_+`$. Then $`W(c)=0`$ reads $`(1+3k)(C_+-x_*E_+)=p\int_{a>c,\,x\ge m}Sx^3`$. The integral on the right is positive. $`X_h>X`$, since $`c>0`$ and $`x`$ increases, and $`X\ge x_*`$. So $`p>0`$, a contradiction. ∎

Now let $`A=\infty`$ and fix $`f`$. Take the rule with one minimum size: $`u=0`$ up to age $`c`$ and $`u=\varphi`$ afterwards, with $`R=B`$. This fixes $`c`$. Put $`\ell_c=x(c)`$ and $`dE=Sx^2da`$, the food eaten by the cohort. Let $`q`$ be the yield per food of this rule, $`x_*`$ as in Lemma 3, and $`X_h`$ the mean of $`x`$ for $`dE`$ over the fished fish, $`x>\ell_c`$.

**Theorem 2.** Let $`0<c<\infty`$. The rule with one minimum size is best at the food level $`f`$ if and only if

```math
\begin{aligned}
&\text{(i) in case } \ell_c\ge m:\quad \int_{x_*<x<m}(x-x_*)\,dE\ \le\ x_*\int_{x\ge m}\Bigl(1-\frac{x}{X_h}\Bigr)dE;\\
&\text{(ii) in case } \ell_c<m:\quad \int_{\ell_c<x<m}(x-x_*)\,dE\ \le\ 0 .
\end{aligned}
```

If this holds at a best food level of the whole model, one minimum size is best in the whole model. If one minimum size is best in the whole model, and $`0<c<\infty`$ at its food level, the condition holds there.

*Proof.* By Lemmas 1 and 2 the rule is best exactly if, for some $`p`$, the function $`W=\int_a^\infty Sx^2G`$ formed with this $`S`$ and $`q`$ is $`\le0`$ before $`c`$ and $`\ge0`$ after. This forces $`W(c)=0`$, which fixes $`p`$.

(i) $`W(c)=0`$ gives $`p=(1+3k)(1-x_*/X_h)`$, so for adults $`G=(1+3k)x_*(x/X_h-1)`$.

*If $`x_*<0`$*, $`G`$ is $`+`$ and then $`-`$ after $`c`$, since $`\ell_c<X_h`$. So $`W<0`$ after $`c`$, and the rule is not best. *If $`x_*=0`$*, $`G>0`$ on juveniles and $`G=0`$ on adults, so $`W>0`$ on juveniles, and the rule is not best. In both cases the condition fails too: its left side is positive and its right side is $`\le0`$, because the mean of $`x`$ over $`x\ge m`$ is at most $`X_h`$.

*If $`x_*>0`$*: after $`c`$, $`W`$ rises from 0 and then falls to 0, so $`W\ge0`$. Between $`a_m`$ (the age at maturity) and $`c`$, $`G<0`$ and $`W(c)=0`$, so $`W\le0`$. On juveniles $`W'=-(1+3k)Sx^2(x-x_*)`$. So $`W`$ is largest at $`x_*`$ if $`x_b<x_*<m`$, at birth if $`x_*\le x_b`$, and at $`a_m`$ if $`x_*\ge m`$; in the last case $`W\le0`$ and the condition holds trivially. In the first two cases the largest value is $`W(a_m)+(1+3k)\int_{x_*<x<m}(x-x_*)dE`$, and $`W(a_m)=-(1+3k)x_*\int_{x\ge m}(1-x/X_h)dE`$.

(ii) Since $`W(c)=0`$, $`W(a_m)=-(1+3k)\int_{\ell_c<x<m}(x-x_*)dE`$, and $`W(a_m)\ge0`$ is necessary. It is sufficient: it says that $`x_*`$ is at least the mean of $`x`$ over the fished juveniles, so $`x_*>0`$. From $`W(a_m)=\int_{x\ge m}Sx^2G\ge0`$ and $`G=(1+3k-p)x-(1+3k)x_*`$ we get $`1+3k-p>0`$, so $`G`$ is $`(-,+)`$ or $`+`$ on adults, and $`W\ge0`$ there. On $`(c,a_m)`$ $`G`$ is $`(-,+)`$ or a part of it, so $`W`$ rises and then falls (or only rises), and its least value is at an end: $`W\ge0`$. Before $`c`$, $`x<\ell_c\le x_*`$, so $`W'>0`$ and $`W<0`$. ∎

The last two sentences of the theorem follow because a best rule of the whole model is best at its own food level. The best food level has no closed form.

**Theorem 3 (a simple sufficient condition, for every $`\varphi`$ and every $`A`$).** Let $`a_\infty\in(a_m,A]`$ be the age with $`\int_{a_m}^{a_\infty}e^{-a}x^3da=1/(rf)`$; it exists exactly if $`\rho(f)\ge1`$. If

```math
D(f):=\int_0^{a_\infty}(x-m)\,x^2e^{-a}\,da\ \ge\ \frac{x_b^3}{1+3k},
```

then at this food level one minimum size is best, for every $`\varphi\in(0,\infty]`$.

*Proof.* Write $`S=e^{-a}P`$ with $`P`$ nonincreasing and $`0\le P\le1`$. Look at $`\int Sx^2(x-m)`$. For juveniles $`x-m<0`$, so $`P=1`$ gives the lowest value. For adults the integral is $`\int(1-m/x)e^{-a}x^3P`$, where $`\int e^{-a}x^3P=B`$ is fixed. Since $`1-m/x`$ increases with $`x`$, the least value has $`P=1`$ on $`[a_m,a_\infty]`$ and $`P=0`$ after. So every rule with $`R=B`$ has $`(1+3k)E(X-m)\ge x_b^3`$, which is $`x_*\ge m`$ by Lemma 3; for finite $`A`$, $`x_*`$ is larger still. So for the best rule $`G\le0`$ on all juveniles. If $`p\le0`$, use Theorem 1. If $`p>0`$, then $`G(m+)<G(m-)\le0`$, so on adults $`G`$ is $`-`$ or $`(-,+)`$, and $`W`$ changes sign at most once, from $`-`$ to $`+`$. (For $`\varphi=\infty`$ see Section 4; $`W`$ is replaced by $`H`$, with the same argument. It also works for finite $`A`$: fish left at age $`A`$ bring nothing, so all are taken by then, and $`H`$ has only one maximum.) ∎

**Theorem 4 (which food level to test).** Let $`x_b=0`$. As long as $`a_\infty`$ exists, with $`A=\infty`$, the function $`fD(f)`$ is nonincreasing in $`f`$ if $`K\le M`$, nondecreasing if $`K\ge M`$, and constant if $`K=M`$.

*Proof.* Put $`y=x/f`$, $`\mu=m/f`$, $`w(y)=(1-y)^{1/k-1}`$ and $`y_\infty=x(a_\infty)/f`$. Then $`e^{-a}da=w\,dy/k`$, and $`kfD(f)=f^4\widehat D`$ with $`\widehat D=\int_0^{y_\infty}(y-\mu)y^2w\,dy`$ and $`\int_\mu^{y_\infty}y^3w\,dy=k/(rf^4)`$. Differentiate the last equation, with $`I=\int_\mu^{y_\infty}y^3w`$: $`f\,y_\infty^3w(y_\infty)y_\infty'=-(4I+\mu^4w(\mu))`$. Hence $`(f^4\widehat D)'=-f^3L(w)`$ with

```math
L(w)=\Bigl(1-\frac\mu{y_\infty}\Bigr)\Bigl(4\int_\mu^{y_\infty}y^3w+\mu^4w(\mu)\Bigr)-4\int_0^{y_\infty}y^3w+3\mu\int_0^{y_\infty}y^2w .
```

$`L`$ is linear in $`w`$. For the step function $`w=\mathbf 1_{[0,c]}`$: if $`c<\mu`$ then $`L=c^3(\mu-c)>0`$; if $`\mu\le c\le y_\infty`$ then $`L=\mu c^3(1-c/y_\infty)\ge0`$, with value 0 at $`c=y_\infty`$. If $`K\le M`$, $`w`$ is nonincreasing, a positive mixture of such steps and a multiple of $`\mathbf 1_{[0,y_\infty]}`$, so $`L\ge0`$. If $`K\ge M`$, $`w`$ is a constant minus such a mixture, so $`L\le0`$. If $`K=M`$, $`L=0`$. ∎

**Corollary** ($`x_b=0`$, $`A=\infty`$, every $`\varphi`$ and $`h`$). One minimum size is best at every food level if one of these holds:

* $`K\le M`$, and $`D\ge0`$ at $`f=1`$;
* $`K\ge M`$, and $`m\le\frac{3K}{M+3K}f_0`$, where $`f_0`$ is the lowest food level that supports an unfished stock (there $`y_\infty=1`$ and $`\int y^3w/\int y^2w=3k/(1+3k)`$);
* $`K=M`$, and $`r\,m^4\le324/175`$.

For the last case, $`w=1`$ gives $`y_\infty^4=\mu^4+4/(rf^4)`$, and $`D\ge0`$ is $`y_\infty\ge4\mu/3`$, that is $`4/(rm^4)\ge(4/3)^4-1=175/81`$, for all $`f`$ at once.

**Theorem 5 (a simple condition under which every single size loses).** $`A=\infty`$ and $`\rho(f)>1`$. Suppose $`rf^4e^{-a_m}\le1+\varphi`$. Let $`J`$ and $`F`$ be $`\int_0^{a_m}e^{-a}x^3da`$ and $`\int_0^{a_m}e^{-a}x^2da`$, $`B=1/(rf)`$, and $`\xi=(J+B)/(F+B/f)`$. If $`\xi<m`$ and

```math
\int_{\xi<x<m}(x-\xi)\,x^2e^{-a}\,da\ >\ \xi B\Bigl(\frac1m-\frac1f\Bigr),
```

then no rule with one minimum size is best at $`f`$.

*Proof.* If fishing at full rate starts at $`a_m`$, births are less than $`rfe^{-a_m}f^3/(1+\varphi)\le1`$. So $`c>a_m`$, and $`\ell_c\ge m`$; and $`c<\infty`$ because $`\rho(f)>1`$. The adults have $`\int Sx^3=B`$, so their share of $`E`$ lies in $`[B/f,B/m]`$, and $`x_*\le X\le\xi`$. If $`x_*\le0`$, condition (i) fails. If $`x_*>0`$, the right side of (i) is $`x_*(E_{\text{adult}}-B/X_h)\le\xi B(1/m-1/f)`$, and the left side is at least the integral above. ∎

At $`\rho(f)=1`$ only "never fish" is possible, which is why $`\rho(f)>1`$ is needed.

**Theorem 5' (when the rule with three switches wins).** Let $`x_b=0`$.

(a) Let $`A`$ be finite and $`R_\varphi(f)<1<\rho(f)`$. The best rule at $`f`$ is either one minimum size or leave, fish, leave, fish. Nothing else can occur.

(b) If the condition of Theorem 5 holds at every food level with $`\rho(f)>1`$, $`f<f_1`$, and there is one, then for every large enough finite age limit the best rule of the whole model is leave, fish, leave, fish.

*Proof.* (a) $`p\le0`$ gives one minimum size, by Theorem 1. If $`p>0`$, then $`W(0)=-pB<0`$ and $`W(A)=S(A)x(A)^3>0`$. So the number of switches is odd: 1, or 3 in the order above.

(b) Write $`Y^{\text{one}}_A`$ and $`Y_A`$ for the best yield of a single size and of any rule with age limit $`A`$, over all food levels.

*Step 1: $`Y_\infty>Y^{\text{one}}_\infty`$.* A single size is given by $`(f,c)`$ with $`c\in[0,\infty]`$. The integrals $`N,R,E`$ are continuous in $`(f,c)`$ on this compact set, by domination with $`e^{-a}`$, and $`E`$ is bounded below. So $`Y^{\text{one}}_\infty`$ is attained, and it is positive. At its food level $`f<f_1`$ and $`\rho(f)>1`$, so by Theorem 5 another rule with the same $`f`$ is strictly better.

*Step 2: $`\limsup_{A\to\infty}Y^{\text{one}}_A\le Y^{\text{one}}_\infty`$.* Let $`(f_A,c_A)`$ be the best single sizes. Along a subsequence $`f_A\to f`$ and $`c_A\to c\in[0,\infty]`$. Continue each rule beyond the age $`A`$. This changes $`N,R,E`$ by at most $`\int_A^\infty e^{-a}da\to0`$. So in the limit $`R=1/(rf)`$, and the limit is a possible single size for $`A=\infty`$, with yield $`\lim Y^{\text{one}}_A`$.

*Step 3: $`\liminf Y_A\ge Y_\infty`$.* Take a best rule $`S`$ at $`f`$ for $`A=\infty`$. Its yield is positive, so $`\rho(f)>1`$. Cut it at $`A`$: births per newborn drop to $`B-\varepsilon_A`$ with $`\varepsilon_A\to0`$. Mix $`S`$ with the unfished cohort $`e^{-a}`$, whose births tend to $`\rho(f)B>B`$. A weight tending to 0 restores $`R=B`$. $`N`$ and $`E`$ converge.

So for large $`A`$ no single size is best. Let $`f`$ be the food level of a best rule for the age limit $`A`$. The yield is positive, so $`f<f_1`$ and the rule is not "never fish". An unfished fish has a larger lifetime output without the age limit than with it, so $`\rho(f)>1`$ for $`A=\infty`$, and the condition of Theorem 5 holds at $`f`$. It excludes full fishing at all ages, as in the proof of Theorem 5, and the age limit only makes $`R`$ smaller. So $`R_\varphi(f)<1<\rho(f)`$ also with the age limit, and (a) applies. ∎

For $`A=\infty`$ the last piece can be missing, and the best rule can be leave, fish, leave. With a long finite age limit, the last piece can start at a very old age and matter little.

**Example (certified, C6).** $`k=\frac12`$, $`\varphi=10`$, $`m=0.7`$, $`x_b=0`$, $`r=150`$, $`h=0.05`$: the condition of Theorem 5 holds at every food level with $`\rho(f)>1`$. Linear programmes with age limits 6 and 9 give leave, fish, leave, fish at every food level tried (evidence).

## 4. No upper limit on fishing

$`A=\infty`$ in this section. That a best harvest without a limit on the fishing rate can be taken at no more than two ages is a classical kind of result (Murphy and Smith 1991; Arditi and Dacorogna 1992; Dacorogna, Weissbaum and Arditi 1994). Parts (a) and (b) below say it for this model. They are included because (c) and (d) need them.

Let $`\varphi=\infty`$ mean: $`S=e^{-a}P`$ with $`P`$ nonincreasing and values in $`[0,1]`$, and yield $`\int e^{-a}x^3d(-P)`$, including a jump at birth. Integration by parts gives yield $`=x_b^3+\int P(e^{-a}x^3)'da`$. Let $`Y_\varphi`$ and $`Y_\infty`$ be the best yields over all $`f`$.

**Theorem 6.**

(a) $`Y_\varphi`$ increases to $`Y_\infty`$. If $`f_\varphi,P_\varphi`$ are optimal, every limit point for $`\varphi\to\infty`$ is optimal for $`\varphi=\infty`$.

(b) An optimal rule without a limit harvests at no more than two sizes: $`x_*`$ (or the birth size) among juveniles, and $`x_2=(3kf-q)/(1+3k-p)`$ among adults, possibly with survivors that are never harvested.

(c) If the optimum $`(f^*,P^*)`$ without a limit is unique and harvests everything at one size $`\ell_*`$, then $`rf^*\int_{a_m}^{c_*}e^{-a}x^3da=1`$ with $`x(c_*)=\ell_*`$ (so $`\ell_*>m`$), and $`f_\varphi\to f^*`$. If the best rules are single sizes for large $`\varphi`$ (for example by Theorem 3), then their sizes converge to $`\ell_*`$.

(d) If it is unique and harvests a part $`1-t`$, $`0<t<1`$, at $`x_*>x_b`$ and the rest at $`x_2`$, then for large $`\varphi`$ the best rule is leave, fish, leave, fish. Its first two switches tend to $`x_*`$, $`\varphi`$ times the time between them tends to $`\ln(1/t)`$, and the third tends to $`x_2`$.

*Proof.* (a) Rules with a limit are special rules without one, and the sets grow with $`\varphi`$. Let $`P`$ be a rule without a limit at $`f`$ with $`R=B`$. Put $`P^\varphi(a)=e^{-\varphi a}+\varphi\int_0^aP(t)e^{-\varphi(a-t)}dt`$. Then $`(P^\varphi)'=\varphi(P-P^\varphi)`$, so $`P^\varphi\ge P`$, it is nonincreasing, it is allowed for the limit $`\varphi`$, and it tends to $`P`$ where $`P`$ is continuous. Its $`R`$ is at least $`B`$. Mix it with $`e^{-\varphi a}`$, whose $`R`$ tends to 0, to get $`R=B`$; the weight of the mixture tends to 0. All integrals converge by domination, so $`\liminf Y_\varphi\ge Y(P)`$. Limit points exist by Helly's theorem. $`f`$ stays in a compact set on which $`E`$ is bounded below, and the integrals and $`B`$ are continuous jointly in $`f`$ and $`P`$. So the limit has yield $`Y_\infty`$ (and $`f<f_1`$, since the yield is positive).

(b) Lemma 1 holds as before. The payoff is $`\int H(a)\,d(-P)`$ with

```math
H(a)=e^{-a}x^3-q\int_0^ae^{-t}x^2dt+p\int_0^ae^{-t}x^3\mathbf 1_{x\ge m}dt,\qquad H'=-e^{-a}x^2G,
```

and $`H(\infty)`$ for fish that are never caught. Its maximum is $`pB`$. $`H(0)=x_b^3`$, so $`p\ge x_b^3/B\ge0`$. If $`p=0`$, then $`x_b=0`$ and $`\max H=0=H(0)`$. $`G`$ is then one increasing line, so either $`H`$ rises first, which contradicts $`\max H=0`$, or it falls throughout and all fish are taken at birth, which leaves no births. So $`p>0`$. The harvest sits at global maxima of $`H`$. $`G`$ has at most the signs $`(-,+,-,+)`$, so $`H`$ has at most one local maximum on juveniles, where $`G=0`$ (or at birth), and one on adults, or its supremum at $`\infty`$. If $`G=0`$ on all adults, then $`G>0`$ on juveniles, $`H`$ falls from birth on, and the whole stock would be taken at birth: no births, excluded.

(c), (d) By (a) and uniqueness, $`P_\varphi\to P^*`$ except at the jumps, and $`f_\varphi\to f^*`$. In (c), $`R=B`$ for $`P^*=\mathbf 1_{[0,c_*]}`$ is the stated equation. A single-size $`P_\varphi`$ is 1 before its switch age and falls at rate $`\varphi`$ after it, so the switch age tends to $`c_*`$. In (d), $`P_\varphi`$ is constant except on its fishing intervals. It must fall from near 1 to near $`t`$ around $`x_*`$, stay near $`t`$ until $`x_2`$, and then fall to 0. One interval cannot do both, because $`P_\varphi`$ would fall at the relative rate $`\varphi`$ all the way between the two ages and tend to 0 there. So there is one interval at each of the two ages. With at most three switches (Theorem 1) there is no other: a further interval would need more switches. The first does not start at birth, because then $`P_\varphi=e^{-\varphi a}`$ would tend to 0 before the age of $`x_*`$. This is the stated form, and the first interval has length $`\ln(1/t)/\varphi+o(1/\varphi)`$. ∎

## 5. Other growth laws

### 5a. Growth that is intake minus upkeep

Fix the food level. Let a fish have weight $`w(a)>0`$ and food intake $`c(a)>0`$, natural death rate 1, births proportional to $`w`$ from age $`a_m`$ on and none before, and fishing rate at most $`\varphi`$. Let growth be intake minus upkeep:

```math
w'=\alpha c-\beta w,\qquad \alpha>0,\ \beta\ge0\ \text{constant},\qquad \varrho:=w/c\ \text{strictly increasing in age}.
```

When $`A=\infty`$ **we assume** that all integrals converge and that $`Sw\to0`$. Every intake law $`c=w^\theta`$, $`\theta<1`$, with growing $`w`$ is included. The model of Section 1 is $`c=x^2`$, $`w=x^3`$, $`\alpha=3kf`$, $`\beta=3k`$, $`\varrho=x`$.

**Theorem 7.** In this class Theorem 1, Lemmas 3 and 4, and Theorems 2 and 3 hold with the replacements $`x\to\varrho`$, $`1+3k\to1+\beta`$, $`3kf\to\alpha`$, $`x_b^3\to w(0)`$, $`dE=Sc\,da`$, $`m\to\varrho(a_m)`$, $`x_*\to\varrho_*=(\alpha-q)/(1+\beta)`$.

*Proof.* As in Lemma 2, $`(S(w-V))'=-ScG`$ with $`G=(1+\beta)\varrho-\alpha+q-p\varrho\mathbf 1_{a\ge a_m}`$. Integrating $`(Sw)'=-(1+u)Sw+S(\alpha c-\beta w)`$ gives $`N=w(0)+\alpha E-(1+\beta)\int Sw`$, which is Lemma 3. For $`A=\infty`$ the quotient $`s`$ need not be bounded now. But with the largest survival $`\tilde S(a)\le e^{-a}`$, and $`S(t)\le S(a)e^{-(t-a)}`$ for $`t\ge a`$, we have $`\tilde S(a)|s(a)|\le\int_a^\infty e^{-t}c|G|\,dt`$. Since $`c|G|`$ is at most a constant times $`c+w`$, this tends to 0, so the end term at infinity vanishes as before. The proofs of Theorems 1 to 3 and of Lemma 4 use nothing else about $`x`$ except that it is positive and strictly increasing with age, and that $`dE`$ has a positive density. Theorem 3 uses that $`P`$ is nonincreasing and that $`1-\varrho(a_m)/\varrho`$ increases. The exceptional case is $`p=1+\beta`$, $`q=\alpha`$, treated as in Theorem 1. ∎

Theorems 4, 5, 6 and 9 are **not** claimed for this class. If food changes $`\alpha,\beta,c,w`$ and $`a_m`$ in some way, the best rule of the whole model is still a best rule at its own food level, so it has at most three switches if the class condition holds there.

### 5b. Arbitrary functions

Let the death rate be $`M(a)`$, the birth contribution $`b(a)\ge0`$, the intake $`c(a)>0`$, the weight $`w(a)>0`$ absolutely continuous, and the limit $`0<\varphi(a)\le`$ const. Maximise $`\int uSw/\int Sc`$ with $`\int Sb=B`$ and $`S'=-(M+u)S`$. For $`A=\infty`$ we again assume that all integrals converge and that $`Sw\to0`$.

**Theorem 7'.** Lemmas 1 and 2 hold with $`G=g-pb+qc`$, $`g=Mw-w'`$, $`(Ss)'=-SG`$, $`s=w-V`$. If $`G`$ vanishes on no interval, the number of switches is at most the number of sign changes of $`G`$, with one $`+`$ appended when $`A`$ is finite. Put $`T=b/c`$ (births per food) and $`\Gamma=g/c`$ (loss from waiting, per food). Then $`G/c=\Gamma-pT+q`$. On an interval with $`b=0`$, $`G`$ has at most one more sign change than $`\Gamma'`$. On an interval where $`T`$ is strictly monotone, write $`\Gamma=\Psi(T)`$: $`G`$ has at most 1 sign change if $`\Psi`$ is a straight line, and at most 2 plus the number of inflections of $`\Psi`$ in general.

*Proof.* $`s'=(M+u)s-G`$ as in Lemma 2, and the count is as in Theorem 1. A straight line meets a function with $`j`$ inflections in at most $`j+2`$ points, or on an interval, which is excluded. ∎

So the number of switches is governed by one function, $`\Psi`$: the loss from waiting as a function of births, both per unit of food. The class in 5a is the case of a straight line.

**Theorem 8 (no bound without shape conditions).** Let $`w'>Mw>0`$ for ages in $`[0,a_0]`$. For every $`n`$ there are a continuation of $`w`$ and $`M`$ beyond $`a_0`$, an intake function $`c>0`$, an age limit $`A`$ and a birth requirement $`B`$ for which the best rule is unique and has at least $`n`$ switches.

*Proof.* Take $`p=0`$, $`q=1`$. A function $`V`$ with $`V(0)=V(A)=0`$ is the value function for the intake $`c:=V'-MV+\varphi(w-V)^+`$, provided $`c>0`$; and $`V(0)=pB=0`$ is what Lemma 1 asks. Let $`V`$ rise steeply from 0 to near $`w`$, and then cross $`w`$ transversally $`n`$ times before $`a_0`$, while $`V`$ and $`V'`$ stay so close to $`w`$ and $`w'`$ that $`V'>MV`$. After the last crossing, into $`w>V`$, $`s=w-V`$ solves $`s'=(M+\varphi)s+(w'-Mw)-c`$. Continue $`w`$ with $`w'=Mw`$ beyond $`a_0`$ and take $`c`$ small: $`s/w`$ grows like $`e^{\varphi a}`$ until $`s=w`$, that is $`V=0`$. That age is $`A`$. The rule fishes exactly where $`s>0`$, and it is unique, since $`s`$ vanishes at isolated ages. Choose any $`b\ge0`$, positive somewhere before $`A`$, and set $`B=\int Sb`$ for this rule; $`p=0`$ is then a valid multiplier. ∎

`checks/check_many.py` builds such an example, and a linear programme finds the six switches it should have.

## 6. The size of the gain

**Theorem 9.** Fix $`\varphi`$, $`m`$, $`h`$ with $`m<f_1=1/(1+h)`$, $`A=\infty`$, $`x_b=0`$, and the lifetime output $`R_1=\rho(f_1)>1`$; $`r`$ is adjusted with $`k`$. As $`k=K/M\to0`$,

```math
\frac{\text{best yield}}{\text{best yield of a rule "leave below one size, fish at one constant rate}\ F\le\varphi\ \text{above it"}}\ \ge\ \frac Ck
```

with $`C>0`$ independent of $`k`$.

*Proof.* The $`C_i`$ are positive constants that do not depend on $`k<k_0`$.

*Single sizes.* Let $`f`$ be a possible food level and $`c`$ the switch age. $`a_m=-\ln(1-m/f)/k\ge C_1/k`$. For $`a\le1`$, $`C_2ka\le x\le ka`$. Since $`S\ge e^{-(1+\varphi)a}`$, $`E\ge C_3k^2`$.

* If $`c\ge a_m/2`$, the yield per newborn is at most $`e^{-c}\le e^{-C_1/2k}`$, so $`q\le Ck^2`$.
* If $`c<a_m/2`$, write $`S=e^{-a}P`$. Adults have $`P\le e^{-F(a_m-c)}`$, and births need the mean of $`P`$ over adults to be $`1/\rho(f)\ge1/R_1`$. So $`Fa_m/2\le\ln R_1`$ and $`F\le C_4k`$. The yield per newborn is at most $`F\int e^{-a}(ka)^3da\le C_5k^4`$, and again $`q\le C_6k^2`$.

*A band of juveniles.* Suppose $`\rho(f)\ge\sqrt{R_1}`$. Fish at full rate between the ages 1 and $`1+w`$, $`w=\ln\rho(f)/\varphi\le\ln R_1/\varphi`$, and not at all otherwise. Then $`R=B`$, once $`1+w<a_m`$. The yield per newborn is at least $`C_7k^3`$ and $`E\le2k^2`$, so $`q\ge C_8k`$.

*Food levels.* With $`\mu=m/f`$, $`\rho(f)=(rf^4/k)\int_\mu^1y^3(1-y)^{1/k-1}dy`$, so

```math
(\ln\rho)'=\frac4f+\frac\mu f\cdot\frac{\mu^3(1-\mu)^{1/k-1}}{\int_\mu^1y^3(1-y)^{1/k-1}dy},
```

and the last integral lies between $`\mu^3k(1-\mu)^{1/k}`$ and $`k(1-\mu)^{1/k}`$. So $`C_9/k\le(\ln\rho)'\le C_{10}/k`$ near $`f_1`$. Hence the possible food levels lie within $`k\ln R_1/C_9`$ of $`f_1`$, and the level $`f_2`$ with $`\rho(f_2)=\sqrt{R_1}`$ has $`f_1-f_2\ge k\ln R_1/(2C_{10})`$. Since $`1-z=1-hf/(1-f)`$ vanishes at $`f_1`$ with a bounded nonzero slope, $`(1-z)/f`$ at $`f_2`$ is at least $`C_{11}`$ times its largest value over the possible $`f`$. So the ratio of yields is at least $`C_{11}C_8k/(C_6k^2)`$. ∎

This is a limit of very slow growth compared with death. That a rule with one age limit can be much less profitable than the best one is known (Arditi and Dacorogna 1992).

## 7. Certificates

Two programs that share no code: `checks/cert.cpp` (C++, interval arithmetic on doubles) and `checks/iv_checks.py` (Python, the interval type of mpmath). `cert.cpp` takes exp and log from the C library and widens every value by a relative $`10^{-12}`$. So it still assumes that the library's relative error is below $`10^{-12}`$. That is thousands of times weaker than what such libraries deliver; `checks/libm_margin.cpp` finds errors near $`10^{-16}`$ at two million random points. This is a test and not a proof.

How it works: at each cell of food levels a pair $`(p,q)`$ gives an upper bound for the yield, by Lemma 1. Cells whose bound is below a proved yield are discarded. On the others the signs of $`W`$ are proved by interval evaluation of closed formulas. One step, which carries a bound from one food level to lower ones with the factor $`(f_2/f)^3`$, rests on a short argument. The program could not notice a mistake in that power, so here it is. Take a rule with $`R=1/(rf)`$ at $`f\le f_2`$ and use it, as a function of age, at $`f_2`$. By $`x(a)=f(1-e^{-ka})+x_be^{-ka}`$ no length falls, and each grows by at most the factor $`f_2/f`$. So $`N`$ does not fall, $`E`$ grows by at most $`(f_2/f)^2`$, and $`R\ge1/(rf)\ge1/(rf_2)`$. Let $`p\ge0`$ and $`q_2`$ satisfy $`N+pR-q_2E\le p/(rf_2)`$ for all rules at $`f_2`$. Then $`N\le q_2E`$ at $`f_2`$ for our rule, so its yield per food at $`f`$ is at most $`q_2(f_2/f)^2`$. The program works with $`q/f`$, which gives the third factor $`f_2/f`$.

**C1. Three switches are needed.** $`k=1`$, $`\varphi=5`$, $`m=0.6`$, $`x_b=0`$, $`r=100`$, $`h=0.05`$, $`A=\infty`$. The best yield is in $`[0.583719486,\ 0.583719718]`$. Every food level that can be best is in $`[0.849528,\ 0.850115]`$, and there every best rule is leave, fish, leave, fish. Floating point: $`f=0.84982`$, sizes 0.4192, 0.5265, 0.7153.

**C2. Plaice parameters of the source.** $`k=5/6`$, $`m=0.266`$, $`x_b=0.01`$. The inequality of Theorem 3 holds at every food level with $`\rho(f)\ge1`$, up to $`f=1`$, for $`(A=\infty,\ r=108.858)`$, $`(A=\infty,\ r=124.2)`$ and $`(A=3.6,\ r=124.2)`$, the last with births $`=n(0)`$. So in this model one minimum size is best for every $`h`$ and every $`\varphi`$. The least margins found are $`4.9\cdot10^{-6}`$, $`2.3\cdot10^{-6}`$ and $`2.3\cdot10^{-6}`$; these are proved lower bounds on cells, not the true margins.

**C3, C4.** See Sections 8 and 9.

**C5. Plaice without an upper limit on fishing.** $`h=0.25`$, $`A=\infty`$, $`r=108.858`$. The best rule takes everything at one size (Theorem 3). Its food level is unique and lies in $`[0.6525758,\ 0.6538067]`$, and its size in $`[0.449632,\ 0.449724]`$. By Theorem 6(c) the best minimum size for large $`\varphi`$ converges to that size. (For $`f\in[0.7999,0.8]`$ the yield is at most $`((1-z)/f)(3kf+x_b^3/E)<0.002`$ by Lemma 3.)

**C6.** The example after Theorem 5'.

## 8. Maturity size is not a monotone influence

**C3 (certified).** $`k=0.2`$, $`\varphi=0.3`$, $`x_b=0`$, $`h=0.003`$, $`r=156`$, $`A=\infty`$.

* $`m=0.2`$: the best rule of the whole model is one minimum size. Best yield in $`[0.088634800,\ 0.088634825]`$, food level in $`[0.945699,\ 0.946024]`$.
* $`m=0.38`$: an explicit rule leave, fish, leave, fish yields at least 0.0500535861. Every single minimum size, fished at full rate, at every food level, yields less than 0.0499534530.
* $`m=0.48`$: again one minimum size is best. Best yield in $`[0.005481702,\ 0.005481732]`$, food level in $`[0.992284,\ 0.992367]`$.

So "one minimum size is best" fails and then holds again as $`m`$ grows. In this example the lifetime output falls as $`m`$ grows, because $`r`$ is fixed, and at $`m=0.48`$ the stock is close to extinction. With the lifetime output at the food level held fixed, no such case was found ([CONJECTURES.md](CONJECTURES.md)).

## 9. The food level

**Lemma 5.** $`x_b=0`$, $`A=\infty`$. Write $`y=x/f`$, $`\mu=m/f`$, $`\widehat B=1/(rf^4)`$, $`Q=q/f`$, $`\widehat E=\int Sy^2da`$, $`S_m=S(a_m)`$. Where the best rule and $`p`$ are unique, the best yield $`Y(f)`$ satisfies

```math
\frac{d\ln Y}{d\ln f}=-\frac{hf}{(1-f)(1-f-hf)}+\frac{p}{Q\widehat E}\Bigl(4\widehat B+\frac{S_m\mu^4}{k(1-\mu)}\Bigr).
```

At a best food level the loss of food production balances the value of the extra births, from faster growth (first term in the bracket) and earlier maturity (second term).

*Proof.* $`Y=(1-z)Q`$ gives the first term. In scaled form, $`f`$ enters the linear programme only through $`\widehat B`$ and $`\mu`$. By the envelope theorem $`\widehat E\,dQ=p(d\widehat R-d\widehat B)`$ with $`\widehat R=\int_{a>a_m}Sy^3`$. Moreover $`d\widehat B/d\ln f=-4\widehat B`$, $`da_m/d\mu=1/(k(1-\mu))`$ and $`d\mu/d\ln f=-\mu`$. ∎

**C4 (certified): the conditions of Lemma 1 decide at a fixed food level, but not over food levels.** $`k=8.7861`$, $`\varphi=23.077`$, $`m=0.54465`$, $`x_b=0.01`$, $`r=87.025`$, $`h=0.53928`$, $`A=\infty`$. The best yield is at least 0.633305 at $`f=0.565`$, at most 0.630977 at $`f=0.570`$, and at least 0.638811 at $`f=0.5816`$. It is 0 at both ends of the possible range. By upper semicontinuity there are two separate local maxima over food. The lower one satisfies every first-order condition. (The program finds leave, fish, leave at $`f=0.565`$ and leave, fish, leave, fish at $`f=0.5816`$.)

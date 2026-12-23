# Proof that K ≤ 2.53 R for every metric

This file is self-contained. It proves the upper bound of the [main page](README.md) and, in section 8, the lower bound 3/2. The last step of the upper bound is an inequality in six real numbers that is checked by computer. Earlier versions of the same idea gave 2.707, then 2.645 and, in Lean, 8/3, and they are not needed here.

## 1. The two quantities as flows

The items are numbered $`1,\dots,n`$ in the reference order. Item $`i`$ has rank $`s(i)`$ in the other ranking. The numbers $`d(i,j)\ge0`$ are symmetric, zero for $`i=j`$, and satisfy the triangle inequality. Different items may have distance zero. Put

```math
K=\sum_{i<j,\ s(i)>s(j)}d(i,j),\qquad
R=\sum_i\Big|\sum_{j:\,s(j)\le s(i)}d(i,j)-\sum_{j\le i}d(i,j)\Big| .
```

Write $`i\prec j`$ if $`i<j`$ and $`s(i)>s(j)`$, so if the pair is inverted. This relation is a strict partial order. In the difference inside $`R`$, only the items inverted with $`i`$ survive. An item $`j`$ with $`i\prec j`$ is ahead of $`i`$ in the new ranking only and counts with a plus. An item $`j`$ with $`j\prec i`$ counts with a minus. So

```math
R=\sum_i|b_i|,\qquad b_i=\sum_{j:\,i\prec j}d(i,j)-\sum_{j:\,j\prec i}d(j,i) .
```

Every inverted pair enters $`\sum_ib_i`$ once with plus and once with minus. Hence $`\sum_ib_i=0`$, and with $`t^+=\max(t,0)`$

```math
R=2P,\qquad P:=\sum_ib_i^+ .
```

**Theorem 1.** Let $`\prec`$ be any strict partial order on a finite set, with a cost $`d(x,y)\ge0`$ for each pair $`x\prec y`$. Suppose that for every chain $`x\prec y\prec z`$

```math
d(x,y)\le d(x,z)+d(y,z),\qquad d(y,z)\le d(x,y)+d(x,z). \qquad\text{(1)}
```

Let $`K`$ be the sum of all costs, and define $`b`$, $`R`$ and $`P`$ as above. Then $`K\le\frac{253}{50}P=\frac{253}{100}R`$.

The third triangle inequality, the one for the long side $`d(x,z)`$, is never used.

**Item weights.** The bound extends to items with masses $`m_i\ge0`$, that is, to $`K_m=\sum_{i\prec j}m_im_jd(i,j)`$ and $`R_m=\sum_im_i|\sum_{j\succ i}m_jd(i,j)-\sum_{j\prec i}m_jd(i,j)|`$. For whole masses replace item $`i`$ by $`m_i`$ copies in a row, in both rankings, at distance zero from each other. Rational masses follow by scaling and real masses by continuity.

## 2. Cutting the order into two halves

From here on, "below" and "above" refer to $`\prec`$. Let $`a(x)`$ be the number of elements below $`x`$ and $`e(x)`$ the number above $`x`$. Going up along the order, $`a`$ grows and $`e`$ falls strictly. Put

```math
L=\{x:a(x)\le e(x)\},\qquad U=\{x:a(x)>e(x)\}.
```

So $`L`$ contains everything below its members, and $`U`$ everything above its members. For $`x\in L`$ let $`S(x)`$ be the set of elements of $`U`$ above $`x`$ and $`c(x)`$ its size. For $`z\in U`$ let $`c(z)`$ be the number of elements of $`L`$ below $`z`$, and write $`b(z)=e(z)`$ for the number of elements above $`z`$. These are all in $`U`$, as the elements below $`x\in L`$ are all in $`L`$.

**Facts.** (i) If $`x\prec y`$ in $`L`$ then $`S(y)\subseteq S(x)`$, so $`c(y)\le c(x)`$. (ii) $`c(x)\ge a(x)`$ for $`x\in L`$. (iii) $`c(z)\ge b(z)`$ for $`z\in U`$. (iv) If $`c(x)=0`$ for some $`x\in L`$, then nothing is above or below $`x`$, and $`c(z)>0`$ for every $`z\in U`$.

*Proof.* (i) is clear. For (ii) let $`y`$ be a maximal element of $`L`$ with $`y=x`$ or $`x\prec y`$. Everything above $`y`$ is in $`U`$, so $`c(x)\ge c(y)=e(y)\ge a(y)\ge a(x)`$. For (iii) take a minimal element $`y`$ of $`U`$ with $`y=z`$ or $`y\prec z`$. Then $`c(z)\ge c(y)=a(y)>e(y)\ge b(z)`$. This also gives $`c(z)>0`$. If $`c(x)=0`$, the chain of inequalities in (ii) gives $`e(y)=a(y)=0`$, so $`y=x`$. ∎

Elements with nothing above or below them have $`b=0`$ and no cost. We drop them. Then all $`c`$ are positive.

After this, only (i) to (iii) and the closure of $`L`$ and $`U`$ are used. They stay true if the order is turned upside down and $`L`$ and $`U`$ are exchanged. So every statement below about $`L`$ has a mirror image about $`U`$. In the mirror image the two inequalities (1) change places and $`b_i`$ changes sign.

**Costs.** Let $`A`$ be the total cost inside $`L`$, $`A'`$ the total cost inside $`U`$, and $`C`$ the total cost of pairs $`x\prec z`$ with $`x\in L`$, $`z\in U`$, called *crossing pairs*. Then $`K=A+C+A'`$. Put

```math
M=\sum_{x\in L}(-b_x)^+,\qquad N=\sum_{z\in U}b_z^+ .
```

Summing $`b`$ over $`L`$, the costs inside $`L`$ cancel and $`C`$ remains. So $`\sum_{L}b_x^+=C+M`$, and

```math
P=C+M+N. \qquad\text{(2)}
```

**Plan.** We bound $`A`$ and $`A'`$ by charging them to crossing pairs. If every crossing pair is charged at most $`\frac{253}{50}`$ times its cost, its own cost included, then the theorem follows from (2).

## 3. The cost inside L

Fix once and for all

```math
p=\frac{83}{200},\qquad \lambda=\frac{23}{40}.
```

**First averaging.** For a chain $`x\prec y\prec z`$ inside $`L`$, the number $`d(x,z)+d(y,z)-d(x,y)`$ is nonnegative by (1). Multiply it by $`p/c(z)`$ and add it to $`A`$, for all such chains. In the new sum, consider the coefficient of $`d(x,y)`$ for a pair $`x\prec y`$ in $`L`$.

* It loses $`p\,q_y`$, where $`q_y=\sum 1/c(z)`$ over all $`z\in L`$ above $`y`$.
* It gains $`p/c(y)`$ for every element strictly between $`x`$ and $`y`$, and $`p/c(y)`$ for every element below $`x`$. Together these are fewer than $`a(y)`$ elements.

So with $`D_y=\big(1+p\,a(y)/c(y)-p\,q_y\big)^+`$ and $`I_y=\sum_{x\prec y}d(x,y)`$

```math
A\le\sum_{y\in L}D_yI_y,\qquad 0\le D_y\le1+p. \qquad\text{(3)}
```

The upper bound on $`D_y`$ uses fact (ii). Let $`O_y`$ be the cost from $`y`$ up to elements of $`L`$ and $`C(y)`$ the cost from $`y`$ up to elements of $`U`$. By definition $`b_y=O_y+C(y)-I_y`$. Therefore

```math
A\le\sum_{y\in L}D_y\big(C(y)+O_y-b_y\big)\le(1+p)M+\sum_{y\in L}D_yC(y)+\sum_{y\in L}D_yO_y. \qquad\text{(4)}
```

**Second averaging, with unequal weights.** For $`z\in U`$ put $`\beta(z)=b(z)/c(z)\le1`$ and $`\rho(z)=1-\lambda\beta(z)>0`$. For $`v\in L`$ put $`c_\rho(v)=\sum_{z\in S(v)}\rho(z)`$. If $`u\prec v`$ in $`L`$, then $`u\prec v\prec z`$ for all $`z\in S(v)`$. Average the first inequality (1) over these $`z`$ with weights $`\rho`$:

```math
d(u,v)\le\sum_{z\in S(v)}\frac{\rho(z)}{c_\rho(v)}\big(d(u,z)+d(v,z)\big). \qquad\text{(5)}
```

*Why unequal weights help.* A crossing pair ending at $`z`$ is charged too often only if $`z`$ has many elements above it, compared with the number of elements of $`L`$ below it. No $`v`$ sees only such $`z`$. So those $`z`$ get less weight.

Use (5) for every pair counted in $`\sum D_yO_y`$, with $`y`$ in the role of $`u`$. Then (4) becomes

```math
A\le(1+p)M+\sum_{x\prec z\ \text{crossing}}\ell(x,z)\,d(x,z),
```

```math
\ell(x,z)=D_x\Big(1+\sum_{y\in Y}\frac{\rho(z)}{c_\rho(y)}\Big)+\frac{\rho(z)}{c_\rho(x)}\sum_{u\prec x}D_u,\qquad
Y=\{y\in L:x\prec y\prec z\}.
```

Indeed $`d(x,z)`$ occurs in (5) either as $`d(u,z)`$, with $`u=x`$ and $`v=y\in Y`$, or as $`d(v,z)`$, with $`v=x`$ and $`u\prec x`$.

## 4. One crossing pair: notation and counts

Fix a crossing pair $`x\prec z`$. Write

```math
a=a(x),\quad X=c(x),\quad\alpha=\frac aX,\qquad b=b(z),\quad Z=c(z),\quad\beta=\frac bZ .
```

Besides $`Y`$ let $`W`$ be the set of all $`w\in U`$ with $`x\prec w\prec z`$, and let

```math
q=\sum_{y\in Y}\frac1{c(y)},\qquad r=\sum_{w\in W}\frac1{c(w)} .
```

Passing to the mirror image exchanges $`a,X,\alpha,Y,q`$ with $`b,Z,\beta,W,r`$. **We may therefore assume $`a\ge b`$.** The case $`a=b=0`$ is treated in section 6, so let $`a>0`$ now.

**Lemma 2.** 

1. $`X\ge a`$, $`\ X\ge b+|W|`$ and $`Z\ge a+|Y|`$.
2. $`|Y|/X\le q\le|Y|/a`$, and $`|W|\le rZ`$.
3. $`\displaystyle(a+|Y|)\,r\le|W|+\frac{(X-a)|Y|}a`$.

*Proof.* 1. The first is fact (ii). The elements above $`z`$ and those of $`W`$ are all in $`S(x)`$, and no element is in both groups. Likewise the elements below $`x`$ and those of $`Y`$ are all in $`L`$ and below $`z`$.

2. For $`y\in Y`$ we have $`a\le a(y)\le c(y)\le X`$. For $`w\in W`$ the mirror image of fact (i) gives $`c(w)\le Z`$.

3. Let $`y\in Y`$. Then $`S(y)`$ is a subset of $`S(x)`$ with at least $`a(y)\ge a`$ elements. So at most $`X-a`$ elements $`w\in W`$ fail to be above $`y`$. For $`w\in W`$ let $`f(w)`$ be the number of $`y\in Y`$ that are not below $`w`$. Then $`\sum_wf(w)\le(X-a)|Y|`$. All elements below $`x`$ are below $`w`$, so $`c(w)\ge a+|Y|-f(w)`$ and $`c(w)\ge a`$. Hence $`(a+|Y|)/c(w)\le1+f(w)/c(w)\le1+f(w)/a`$. Sum over $`w\in W`$. ∎

## 5. The charge of one crossing pair

**Lemma 3 (the average of $`\beta`$).** Let $`\delta=X-|Y|/q\ge0`$, with $`\delta=0`$ if $`Y`$ is empty, and $`t=\max(b,a-\delta)`$. Then for $`v=x`$ and for every $`v\in Y`$

```math
\sum_{w\in S(v)}\big(1-\beta(w)\big)\ \ge\ G:=b\Big(1-\frac b{2Z}\Big)+(a-b)-\frac{a^2-b^2}{2a}+\frac{|Y|}{a(a+|Y|)}\cdot\frac{t^2-b^2}2. \qquad\text{(6)}
```

*Proof.* For $`w\in U`$ let $`n(w)`$ be the number of $`y\in Y`$ below $`w`$. Count the pairs $`y\prec w`$ in two ways and use the Cauchy–Schwarz inequality:

```math
\sum_{w\in S(x)}n(w)=\sum_{y\in Y}c(y)\ge\frac{|Y|^2}q,\qquad\text{so}\qquad\sum_{w\in S(x)}\big(|Y|-n(w)\big)\le\delta|Y| .
```

The terms on the right are nonnegative and $`S(v)\subseteq S(x)`$. So the last bound also holds for the sum over any subset of $`S(v)`$.

The set $`S(v)`$ contains everything that is above one of its members. It contains $`z`$ and so the $`b`$ elements above $`z`$. List $`S(v)`$ so that every element comes after all elements above it, and so that the $`b`$ elements above $`z`$ come first. Then the $`i`$-th element has at most $`i-1`$ elements above it. All terms $`1-\beta(w)`$ are nonnegative.

*The first $`b`$ elements.* They are above $`z`$, so each has at least $`Z`$ elements of $`L`$ below it. Thus $`\beta\le(i-1)/Z`$ for the $`i`$-th one. Together they contribute at least $`b-\frac{b(b-1)}{2Z}\ge b\big(1-\frac b{2Z}\big)`$.

*The elements numbered $`b+1`$ to $`a`$.* They exist since $`c(v)\ge a(v)\ge a`$. Let $`w`$ be the $`i`$-th one. Below it are the $`a`$ elements below $`x`$ and the $`n(w)`$ elements of $`Y`$ just counted. So $`c(w)\ge a+n(w)`$. Put $`f_i=n(w)/|Y|`$, and $`f_i=0`$ if $`Y`$ is empty. The function $`1/(a+n)`$ is convex, so it lies below its chord on $`[0,|Y|]`$:

```math
\beta(w)\le\frac{i-1}{a+n(w)}\le(i-1)h_i,\qquad h_i=\frac1a\Big(1-\frac{|Y|}{a+|Y|}f_i\Big)\ge0 .
```

Since $`i-1\le\int_{i-1}^iu\,du`$, these elements contribute at least

```math
(a-b)-\frac{a^2-b^2}{2a}+\frac{|Y|}{a(a+|Y|)}\int_b^au\,\varphi(u)\,du ,
```

where $`\varphi=f_i`$ on $`(i-1,i]`$. Here $`0\le\varphi\le1`$, and if $`Y`$ is not empty then $`\int_b^a(1-\varphi)\le\delta`$ by the count above. Under these conditions the integral is least when $`\varphi`$ is zero on the top part of $`[b,a]`$, of length $`\min(\delta,a-b)`$, and one elsewhere. Its value is then $`\int_b^tu\,du=(t^2-b^2)/2`$. ∎

**Weights.** Since $`\rho=1-\lambda\beta=(1-\lambda)+\lambda(1-\beta)`$, (6) gives $`c_\rho(v)\ge(1-\lambda)c(v)+\lambda G`$ for $`v\in Y\cup\{x\}`$. The function $`\tau\mapsto\tau/((1-\lambda)+\lambda G\tau)`$ is increasing and concave. Jensen's inequality with the numbers $`\tau=1/c(y)`$ gives

```math
\sum_{y\in Y}\frac{\rho(z)}{c_\rho(y)}\le\widetilde q:=\frac{(1-\lambda\beta)\,q}{(1-\lambda)+\lambda Gq/|Y|},\qquad
\frac{\rho(z)}{c_\rho(x)}\le\frac kX,\quad k:=\frac{1-\lambda\beta}{(1-\lambda)+\lambda G/X},
```

with $`\widetilde q=0`$ if $`Y`$ is empty.

**The sum of $`D_u`$ below $`x`$.** Let $`V`$ be the set of $`u\prec x`$ with $`D_u>0`$, and $`\theta=|V|/X`$. Then $`|V|\le a`$, so $`0\le\theta\le\alpha`$. For $`u\in V`$

```math
D_u=1+p\frac{a(u)}{c(u)}-p\,q_u .
```

The sum $`q_u`$ contains $`1/c(y)`$ for all $`y\in Y`$, which gives $`q`$, and also $`1/c(v)`$ for every $`v\in V`$ above $`u`$. Summed over $`u\in V`$, these last terms are $`\sum_{v\in V}\#\{u\in V:u\prec v\}/c(v)`$. They cancel the part of $`a(v)/c(v)`$ that comes from elements of $`V`$ below $`v`$. The remaining elements below $`v`$ are below $`x`$ and outside $`V`$, so there are at most $`a-|V|`$ of them, and $`c(v)\ge X`$. Hence

```math
\sum_{u\prec x}D_u\le|V|(1-pq)+p|V|\frac{a-|V|}X=X\,\theta\,(1-pq+p\alpha-p\theta).
```

Also $`q_x\ge q`$, so $`D_x\le(1+p\alpha-pq)^+`$. Altogether

```math
\ell(x,z)\le E_1:=(1+p\alpha-pq)^+(1+\widetilde q)+k\max_{0\le\theta\le\alpha}\theta\,(1-pq+p\alpha-p\theta)^+. \qquad\text{(7)}
```

**The other side.** The mirror image of section 3 bounds $`A'`$ by $`(1+p)N`$ plus a sum of charges $`\ell'(x,z)d(x,z)`$. The weights are now $`1-\lambda a(u)/c(u)`$ for $`u\in L`$. For $`w=z`$ and every $`w\in W`$ let $`T(w)`$ be the set of elements of $`L`$ below $`w`$. It contains the $`a`$ elements below $`x`$. The first part of the proof of Lemma 3 applies to these $`a`$ elements, each with at least $`X`$ elements of $`U`$ above it, and gives

```math
\sum_{u\in T(w)}\Big(1-\frac{a(u)}{c(u)}\Big)\ge G':=a\Big(1-\frac\alpha2\Big).
```

The rest is the same. So $`\ell'(x,z)\le E_2`$ with

```math
E_2:=(1+p\beta-pr)^+(1+\widetilde r)+k'\max_{0\le\theta\le\beta}\theta\,(1-pr+p\beta-p\theta)^+,
```

```math
\widetilde r:=\frac{(1-\lambda\alpha)\,r}{(1-\lambda)+\lambda G'r/|W|},\qquad k':=\frac{1-\lambda\alpha}{(1-\lambda)+\lambda G'/Z} .
```

$`E_2`$ increases with $`|W|`$. By Lemma 2 we may put the larger number $`\min(X-b,rZ)`$ in place of $`|W|`$.

## 6. The inequality in six variables

**Claim.** $`1+E_1+E_2\le\frac{253}{50}`$ for every crossing pair.

*If $`a=b=0`$.* Then $`\alpha=\beta=0`$, the maxima in $`E_1`$ and $`E_2`$ are zero, and only $`c_\rho\ge(1-\lambda)c`$ is needed. Each side is at most $`(1-pq)^+(1+mq)`$ with $`m=1/(1-\lambda)=\frac{40}{17}`$. The maximum of this over $`q`$ is $`1+\frac{(m-p)^2}{4pm}<1.97`$. The total is below $`4.94`$.

*If $`a>0`$.* All quantities stay the same if $`a,b,X,Z,|Y|,|W|`$ are divided by $`a`$. So let $`a=1`$ and $`0\le b\le1`$, and allow all real values. Put

```math
y=\frac1{1+|Y|},\qquad\zeta=\frac1Z .
```

Lemma 2 becomes

```math
X\ge1,\quad\zeta\le y,\quad\frac{|Y|}X\le q\le|Y|,\quad0\le r\le X-1+(1-b)y. \qquad\text{(8)}
```

For the last one use $`|W|\le X-b`$ in part 3 of Lemma 2. The two numbers $`G`$ and $`G'`$ are now

```math
G=\tfrac12\big(1+b^2(y-\zeta)+(1-y)t^2\big),\quad t=\max\Big(b,\,1-X+\frac{|Y|}q\Big),\qquad G'=1-\frac1{2X} .
```

If $`Y`$ is empty, then $`y=1`$ and the last term of $`G`$ is zero.

If $`q\ge1/p+\alpha`$, then $`E_1=0`$, and $`E_2`$ does not depend on $`q`$. The same holds with $`E_1,\alpha,q`$ and $`E_2,\beta,r`$ exchanged. Since $`1/p+1<8`$, the value 8 of $`q`$ or $`r`$ can stand for all larger values. So the claim concerns a function of the six numbers

```math
(b,\ 1/X,\ y,\ \zeta,\ q,\ r)\in[0,1]^4\times[0,8]^2 .
```

This is checked by computer, in three ways that share no code.

* **Exact fractions.** [propose_split.cpp](checks/propose_split.cpp) cuts the box into small boxes, using ordinary floating-point numbers. Nothing in it is trusted. [check_split.py](checks/check_split.py) reads the list of cuts, checks that they cover the whole box, and shows with exact rational numbers that each small box either contains no point satisfying (8) or has a bound of at most $`\frac{253}{50}`$. For $`b`$, $`1/X`$, $`y`$ and $`\zeta`$ it puts the worse endpoint into each monotone factor. For $`q`$ and $`r`$ it also uses the exact maximum of a concave quadratic, after replacing the convex maximum over $`\theta`$ by its chord. This takes 330,765,916 boxes in eight slabs.
* **Interval arithmetic.** For fixed $`b,1/X,y,\zeta`$ the variables $`q`$ and $`r`$ no longer interact. So the claim is $`1+\max_qE_1+\max_rE_2\le\frac{253}{50}`$ on a box of dimension four. The referee's [interval_check.cpp](checks/interval_check.cpp) covers it with 1,237,221 boxes, with all rounding directed outward.
* **Whole numbers.** [second_check.cpp](checks/second_check.cpp) treats the same four-variable form in whole-number arithmetic, with 1,589,101 boxes.

The largest value of the left side found numerically is about 5.034, so there is a little room below $`5.06`$. See the [remark on 2.52](constant-252.md).

## 7. End of the proof

Sections 3 and 5 and the claim give

```math
K=C+A+A'\le\sum_{x\prec z\ \text{crossing}}\big(1+\ell(x,z)+\ell'(x,z)\big)d(x,z)+(1+p)(M+N)\le\frac{253}{50}C+(1+p)(M+N).
```

Since $`1+p<\frac{253}{50}`$, equation (2) gives $`K\le\frac{253}{50}(C+M+N)=\frac{253}{50}P=\frac{253}{100}R`$. ∎

**With other numbers in Lean.** With $`p=\frac7{16}`$ and $`\lambda=\frac9{16}`$ the same argument bounds the charge by $`\frac{26}5`$. This gives $`K\le\frac{13}5R`$. Lean checks that version completely, from the definitions of $`K`$ and $`R`$ to the inequality in six variables, see [lean/faithfulness.md](lean/faithfulness.md).

**A test of the counting.** [check_steps.py](checks/check_steps.py) compares Lemmas 2 and 3, the bounds (7) and the final charge with their definitions, in exact arithmetic, for all permutations of up to six items and for random longer ones. This is a test and not part of the proof. The largest charge it met is about 4.957. So with this choice of weights, charging pair by pair cannot give a constant much below 2.5.

## 8. The lower bound 3/2

This example is from our [earlier page](../generalized-kendall-footrule/README.md). Let $`n=2m+2`$. The permutation exchanges items $`1`$ and $`n`$, and exchanges $`2r`$ and $`2r+1`$ for $`r=1,\dots,m`$. Two items have distance $`1`$ if their numbers have the same parity and $`h\ge1`$ otherwise. This is a metric.

* *Inversions.* Items $`1`$ and $`n`$ are inverted, at cost $`h`$. Each of them is inverted with all $`2m`$ items in between, $`m`$ of each parity. The $`m`$ neighbouring pairs cost $`h`$ each. So $`K=(3m+1)h+2m`$.
* *Prefix changes.* Items $`1`$ and $`n`$ have $`|b_i|=(m+1)h+m`$. Every other item has $`|b_i|=1`$, since two costs $`h`$ cancel. So $`R=2(m+1)h+4m`$.

For large $`h`$ the ratio tends to $`\frac{3m+1}{2m+2}`$, and this tends to $`\frac32`$ for large $`m`$. So no constant below $`\frac32`$ works for all metrics. The value $`\frac32`$ is approached by these examples and not attained. ∎

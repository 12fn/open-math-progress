# Proof: the least number of circuits of a simple matroid with given rank and size

> **Status (23 December 2026): AI-generated, no human review.** Written by an AI agent (Claude). Read line by line by two other AI sessions, one of them on our other machine, each with its own programs. No human has read it. It is not formalised in Lean. The proof is by hand. No step rests on a computer.

[Back to the overview](README.md)

## 0. Statements

All matroids are finite and simple (no loops, no parallel pairs) unless weights are mentioned. We write $`c(M)`$ for the number of circuits, $`r`$ for the rank and $`m`$ for the number of points. A set of $`m`$ pairwise non-parallel nonzero vectors spanning $`\mathbb R^n`$ is a simple matroid of rank $`n`$ on $`m`$ points, and its simplexes are the circuits.

* A *line* is a flat of rank 2, a *plane* is a flat of rank 3.
* $`L_k`$ is the line with $`k`$ points. It has $`\binom k3`$ circuits. $`L_2`$ is two coloops.
* $`P_v`$, for $`v\ge4`$, is the plane with $`v`$ points made of a line of $`v-2`$ points and a 3-point line that share one point.
* $`K_4`$ is the cycle matroid of the complete graph on 4 vertices: 6 points, 7 circuits.
* $`F_7`$ is the Fano plane: 7 points, 14 circuits.
* $`\oplus`$ is the direct sum. The circuits of a sum are the circuits of its parts.

For an integer $`q\ge1`$ put

```math
S_q(M)=c(M)-\binom q2 m+\binom{q+1}3 r,\qquad T_q=\binom q3-q+2 .
```

$`S_q`$ is additive over direct sums.

**Theorem 1.** $`S_q(M)\ge0`$ for every simple matroid $`M`$ and every $`q\ge1`$.

**Theorem 2.** Let $`q\ge2`$ and let $`M`$ be simple of odd rank. Then $`S_q(M)\ge T'_q`$. Here $`T'_q=T_q`$, except $`T'_4=1`$, $`T'_5=4`$ and $`T'_6=14`$, while $`T_4=2`$, $`T_5=7`$ and $`T_6=16`$. If $`M`$ has no $`F_7`$-minor (for example if $`M`$ is representable over a field of characteristic other than 2), the same holds with $`T'_q=T_q`$ except $`T'_4=1`$.

**The configuration of 1998.** Let $`n\ge2`$, $`t=\lfloor n/2\rfloor`$ and $`m\ge n`$. Let $`\mathrm{conj}(n,m)`$ be the number of circuits of the configuration conjectured by Laflamme and Szalkai.

* For even $`n`$ it is $`L_{k_1}\oplus\cdots\oplus L_{k_t}`$, with sizes as equal as possible.
* For odd $`n`$ and $`m>n`$ it is $`P_{k+2}`$ plus $`t-1`$ lines. Here $`k`$ and the $`t-1`$ line sizes sum to $`m-2`$, are as equal as possible, and $`k`$ is the smallest.
* We put $`\mathrm{conj}(n,n)=0`$.

The sizes sum to $`m-2`$ because the $`t`$ planes of the 1998 description contain $`u_1,\ldots,u_{n-1}`$ and the $`m-n-1`$ remaining vectors. The words "lower indices having precedence" make the last of these planes a smallest one.

**Theorem 3 (the minimum).** Let $`s(n,m)`$ be the least number of circuits over all simple matroids of rank $`n`$ on $`m`$ points, and $`s_{\mathbb R}(n,m)`$ the same for vectors in $`\mathbb R^n`$.

* $`n`$ even: $`s=s_{\mathbb R}=\mathrm{conj}`$ for all $`m\ge n`$.
* $`n`$ odd: $`s_{\mathbb R}=\mathrm{conj}`$, except $`s_{\mathbb R}=\mathrm{conj}-1`$ when $`2n\le m\le(5n-3)/2`$.
* $`n`$ odd: $`s=s_{\mathbb R}`$, except $`s=\mathrm{conj}-3`$ when $`(5n-1)/2\le m\le3n-2`$, and $`s=\mathrm{conj}-2`$ when $`3n-1\le m\le(7n-7)/2`$ (empty for $`n=3`$).

Explicitly, for $`n=2t`$ and $`m=tq+j`$ with $`0\le j<t`$,

```math
\mathrm{conj}=\binom q2 m-\binom{q+1}3 n=t\binom q3+j\binom q2 ,
```

and for $`n=2t+1`$ and $`m=tq+2+j`$ with $`0\le j<t`$, $`q\ge2`$,

```math
\mathrm{conj}=\binom q2 m-\binom{q+1}3 n+T_q .
```

For $`n`$ odd and $`m=n`$ the minimum is 0. Every $`m>n`$ is $`tq+2+j`$ for exactly one pair $`q\ge2`$, $`0\le j<t`$.

**Theorem 4 (minimisers).** Uniqueness is up to isomorphism of matroids. For real vectors it means that the set has exactly the shape described in the conjecture, for a suitable choice of $`u_1,\ldots,u_n`$.

* $`n`$ even, $`m\ge2n`$: the conjectured configuration is the only minimiser, among all simple matroids.
* $`n`$ odd: the conjectured configuration is the only minimiser if $`m\ge3n-1`$ and there is no $`F_7`$-minor (in particular for real vectors), or if $`m\ge(7n-3)/2`$ for any simple matroid.
* $`n`$ odd, $`2n\le m\le(5n-3)/2`$, any simple matroid: the only minimiser is $`K_4`$ plus $`t-1`$ lines of 4 or 5 points.
* $`n`$ odd, $`(5n-1)/2\le m\le3n-2`$, real vectors: the minimiser is never unique.

So the conjecture as printed in 1998, with no condition on $`m`$, is right about the value for all even $`n`$, right about it for all odd $`n`$ outside $`2n\le m\le(5n-3)/2`$, and wrong by exactly 1 there. The remaining minimisers for $`m\ge2n`$ are listed in [all-minimisers.md](all-minimisers.md).

## 1. Notation for the proofs

Fix $`q`$ and put $`N=q+1`$ and $`K=\binom N3`$. For an integer $`z`$ let $`\binom zj_+`$ be $`\binom zj`$ if $`z\ge0`$ and 0 if $`z<0`$. For integers $`a\ge0`$ let

```math
\varphi(a)=\binom{N-a}3_+,\qquad \psi(a)=K-\varphi(a).
```

Then $`\psi(0)=0`$, $`\psi(1)=K-\binom q3=\binom q2`$, $`0\le\psi(a)\le K`$, and $`\varphi`$ is non-increasing.

A *weighted* matroid $`(M,a)`$ is a simple matroid with an integer weight $`a_x\ge1`$ on each point. Let $`W(M,a)`$ be the sum over all circuits $`D`$ of $`\prod_{x\in D}a_x`$, and

```math
S_q(M,a)=W(M,a)-\sum_x\psi(a_x)+K\,r(M).
```

With all weights 1 this is $`S_q(M)`$. For a list $`y=(y_1,\ldots,y_l)`$ let $`e_2(y)`$ and $`e_3(y)`$ be the elementary symmetric functions.

## 2. Two inequalities on integers

**Lemma 1 (one group).** For integers $`x\ge1`$, $`l\ge1`$ and $`y_1,\ldots,y_l\ge1`$ with sum $`Y`$ put

```math
d(y;x)=(l-1)K+\varphi(Y)-\sum_j\varphi(y_j)-x\,e_2(y)-e_3(y).
```

Then $`d\le\varphi(x)`$, and if $`N-x\ge2`$ also $`d\le(N-x-2)\,e_2(y)`$.

*Proof.* We first show, for all integers $`a,b,c\ge0`$,

```math
\varphi(a)+\varphi(b)+\varphi(c)+abc\ \ge\ K+\varphi(a+b)+\varphi(b+c).\qquad\text{(T)}
```

By Pascal's rule $`\varphi(u)-\varphi(u+b)=\sum_{j=0}^{b-1}\binom{N-u-j-1}2_+`$ for $`u\ge0`$ (both sides are 0 once $`N-u-j-1<2`$). Apply this to $`K-\varphi(b)`$, $`\varphi(a)-\varphi(a+b)`$ and $`\varphi(c)-\varphi(b+c)`$. Then (T) is the sum over $`j=0,\ldots,b-1`$, with $`i=N-j-1`$, of

```math
\binom{i-a}2_++\binom{i-c}2_++ac\ \ge\ \binom i2_+ .
```

If $`i<0`$ this is clear. If $`i\ge0`$, replacing $`a`$ by $`\min(a,i)`$ and $`c`$ by $`\min(c,i)`$ leaves the binomial terms unchanged and does not increase $`ac`$. So take $`a,c\le i`$. Then the difference of the two sides is $`w(w-1)/2`$ with $`w=i-a-c`$, which is $`\ge0`$ for every integer $`w`$. This proves (T).

The claim $`d\le\varphi(x)`$ says

```math
\varphi(x)+\sum_j\varphi(y_j)+x\,e_2(y)+e_3(y)\ \ge\ (l-1)K+\varphi(Y).
```

Induct on $`l`$. For $`l=1`$ it is $`\varphi(x)\ge0`$. For $`l\ge2`$ let $`y'=(y_1,\ldots,y_{l-1})`$ with sum $`Y'`$, and $`b=y_l`$. The case $`l-1`$ with $`x+b`$ in place of $`x`$ gives

```math
\varphi(x+b)+\sum_{j<l}\varphi(y_j)+(x+b)e_2(y')+e_3(y')\ \ge\ (l-2)K+\varphi(Y').
```

We have $`e_2(y)=e_2(y')+bY'`$ and $`e_3(y)=e_3(y')+b\,e_2(y')`$. So the left side wanted equals

```math
\varphi(x)+\varphi(b)+xbY'+\Bigl[\sum_{j<l}\varphi(y_j)+(x+b)e_2(y')+e_3(y')\Bigr]
\ \ge\ \varphi(x)+\varphi(b)+xbY'+(l-2)K+\varphi(Y')-\varphi(x+b),
```

and this is $`\ge(l-1)K+\varphi(Y'+b)`$ by (T) with $`(a,b,c)=(x,b,Y')`$.

*Second bound.* Second differences of $`\varphi`$ give

```math
K+\varphi(a+b)-\varphi(a)-\varphi(b)=\sum_{0\le i<a,\ 0\le j<b}\binom{N-2-i-j}1_+\ \le\ ab(N-2),
```

as $`N\ge2`$. From the same formulas for $`e_2`$ and $`e_3`$,

```math
d(y;x)=d(y';x)+\bigl[K+\varphi(Y'+b)-\varphi(Y')-\varphi(b)-xY'b\bigr]-b\,e_2(y')\ \le\ d(y';x)+(N-2-x)Y'b .
```

Induct from $`d=0`$ at $`l=1`$: $`d\le(N-2-x)e_2(y)`$. ∎

**Lemma 2 (several groups).** Let $`x\ge1`$ and let $`y^1,\ldots,y^s`$ be lists as in Lemma 1. Then

```math
\sum_g d(y^g;x)\ \le\ \varphi(x)+\sum_{g<h}e_2(y^g)\,e_2(y^h).
```

*Proof.* Lists of length 1 have $`d=0`$ and $`e_2=0`$. Drop them. Let $`z=N-x`$. If $`z\le2`$, then $`\varphi(x)=0`$ and every $`d\le0`$ by Lemma 1. Let $`z\ge3`$ and $`B=z(z-1)/6\ge1`$, so $`\varphi(x)=(z-2)B`$. Let $`E_g=\min(e_2(y^g),B)`$, a real number in $`[1,B]`$. Lemma 1 gives $`d(y^g;x)\le(z-2)E_g`$. So it is enough that

```math
f=(z-2)\sum_gE_g-\sum_{g<h}E_gE_h\ \le\ (z-2)B .
```

The function $`f`$ is affine in each $`E_g`$, so we may take $`a`$ of them equal to 1 and $`b`$ equal to $`B`$.

* $`b=0`$: $`f=(z-2)a-\binom a2\le\binom{z-1}2`$, with the maximum at $`a=z-2`$ and $`z-1`$, and $`\binom{z-1}2=\frac{(z-1)(z-2)}2\le\frac{z(z-1)(z-2)}6`$.
* $`b\ge1`$: $`f-(z-2)B=a\bigl[(z-2)-\tfrac{a-1}2-bB\bigr]+(b-1)B\bigl[(z-2)-\tfrac{bB}2\bigr]`$. Here $`B\ge z-2`$, because $`z(z-1)-6(z-2)=(z-3)(z-4)\ge0`$. So the first bracket is $`\le0`$ when $`a\ge1`$, and the second is $`\le0`$ when $`b\ge2`$. ∎

## 3. Contraction

Let $`F`$ be a flat of the simple matroid $`M`$. The points outside $`F`$ fall into the parallel classes $`G_1,\ldots,G_s`$ of $`M/F`$, with sizes $`b_1,\ldots,b_s`$. Each $`F\cup G_j`$ is a flat of rank $`r(F)+1`$. Let $`M'=\mathrm{si}(M/F)`$, which has one point for each class.

**Lemma 3.** For every circuit $`D`$ of $`M'`$ and every transversal $`X`$ of the classes in $`D`$ (one point from each), there is a circuit $`C`$ of $`M`$ with $`X\subseteq C\subseteq X\cup F`$. If $`X`$ is dependent in $`M`$, then $`X`$ itself is a circuit of $`M`$.

*Proof.* $`X`$ is a circuit of $`M/F`$. With $`I`$ a basis of $`F`$, the set $`X\cup I`$ is dependent in $`M`$, so it contains a circuit $`C`$. As $`C`$ is not inside $`I`$, the set $`C\setminus F`$ is non-empty, and it is dependent in $`M/F`$, being a union of circuits of $`M/F`$. As $`C\setminus F\subseteq X`$, we get $`C\setminus F=X`$. Proper subsets of $`X`$ are independent in $`M/F`$, so also in $`M`$. ∎

**Proof of Theorem 1, for weighted matroids: $`S_q(M,a)\ge0`$.** Induct on $`r(M)`$. Rank 0 is trivial. In rank 1 there is one point, and $`S=K-\psi(a)=\varphi(a)\ge0`$.

Let $`r\ge2`$. Choose any point $`e`$, let $`x`$ be its weight, and apply Lemma 3 with $`F=\{e\}`$. The classes are the lines through $`e`$, without $`e`$. Let $`y^g`$ list the weights in class $`g`$, let $`Y^g`$ be its sum, and give the point $`g`$ of $`M'`$ the weight $`Y^g`$. We count these circuits of $`M`$, with weights.

1. Inside the line of class $`g`$: the triples $`\{e,u,u'\}`$ and $`\{u,u',u''\}`$. Their total weight is $`x\,e_2(y^g)+e_3(y^g)`$.
2. $`\{u,u',w,w'\}`$ with $`u\ne u'`$ in class $`g`$ and $`w\ne w'`$ in class $`h`$, $`g<h`$. The total is $`e_2(y^g)e_2(y^h)`$. This set is a circuit. $`M/e`$ has rank 2 on it, so its rank is at most 3. It is not contained in a line, and no three of its points are collinear, because the line through $`u,u'`$ is the line of $`g`$, which does not contain $`w`$.
3. For each circuit $`D`$ of $`M'`$ and each transversal $`X`$, one circuit $`C`$ with $`C\setminus e=X`$. Its weight is at least that of $`X`$. The total is at least $`W(M',Y)`$.

The three kinds are distinct: the first meets one class, the second meets two, the third at least three. Hence

```math
\begin{aligned}
S_q(M,a)&\ge S_q(M',Y)+K-\psi(x)+\sum_g\Bigl[x\,e_2(y^g)+e_3(y^g)+\psi(Y^g)-\sum_j\psi(y^g_j)\Bigr]+\sum_{g<h}e_2(y^g)e_2(y^h)\\
&=S_q(M',Y)+\varphi(x)-\sum_gd(y^g;x)+\sum_{g<h}e_2(y^g)e_2(y^h)\ \ge\ 0
\end{aligned}
```

by Lemma 2 and induction, as $`r(M')=r-1`$. ∎

**Extensions.** For a simple matroid $`F`$ let $`\delta(F)`$ be the least number of circuits through $`y`$, over all matroids $`F+y`$ in which $`y`$ is not a loop and lies in the closure of $`F`$. The point $`y`$ may be parallel to a point $`p`$ of $`F`$. Then $`\{y,p\}`$ is counted too, and the count is 1 plus the number of circuits of $`F`$ through $`p`$.

**Lemma 4.** Let $`F`$ be a flat of $`M`$ and $`D`$ a set outside $`F`$ which is a circuit of $`M/F`$ and independent in $`M`$. Then at least $`\delta(F)`$ circuits $`C`$ of $`M`$ satisfy $`C\setminus F=D`$.

*Proof.* Choose $`u\in D`$ and put $`Z=D\setminus u`$ and $`Q=M/Z`$. Since $`r(F\cup Z)=r(F)+|Z|`$, the matroid $`Q`$ restricted to $`F`$ is $`M|F`$. In $`Q`$ the point $`u`$ is in the closure of $`F`$ and is not a loop, as $`D`$ is independent. So $`Q|(F+u)`$ is an extension as above and has at least $`\delta(F)`$ circuits $`A\cup\{u\}`$ with $`A\subseteq F`$. For each there is a circuit $`C`$ of $`M`$ with $`A\cup\{u\}\subseteq C\subseteq A\cup D`$. The set $`C\setminus F`$ is non-empty and dependent in $`M/F`$, so $`C\setminus F=D`$ and $`C=A\cup D`$. Different $`A`$ give different $`C`$. ∎

Two points of the same class form such a set $`D`$. So with $`E_j=\binom{b_j}2`$, the number $`\omega_j`$ of circuits of $`M`$ in $`F\cup G_j`$ but not in $`F`$ satisfies

```math
\omega_j\ \ge\ \delta(F)\,E_j .\qquad\text{(*)}
```

Put $`\mathrm{def}(b)=b\,\psi(1)-\psi(b)`$.

**Lemma 5.** $`\mathrm{def}(1)=0`$, $`\mathrm{def}(b)\le(q-1)\binom b2`$, and $`\mathrm{def}(b)=q\binom b2-\binom{b+1}3`$ for $`1\le b\le q+1`$.

*Proof.* By Pascal's rule $`\psi(j+1)-\psi(j)=\binom{q-j}2_+`$ for $`j\ge1`$, so $`\mathrm{def}(b)=\sum_{j=1}^{b-1}\bigl[\binom q2-\binom{q-j}2_+\bigr]`$. For $`j\le q`$ the bracket is $`jq-j(j+1)/2\le j(q-1)`$. For $`j>q`$ it is $`\binom q2\le j(q-1)`$. Sum up. ∎

**Lemma 6.** For a flat $`F`$ of $`M`$, with $`E_j`$ and $`\omega_j`$ as above,

```math
S_q(M)\ \ge\ S_q(F)+\sum_j\bigl[\omega_j-\mathrm{def}(b_j)\bigr]+S_q(M',b),\qquad S_q(M',b)\ge0 .
```

If $`F`$ is a line with at least 3 points, $`\sum_{i<j}E_iE_j`$ can be added on the right. Consequently:

* (a) if $`\delta(F)\ge q-1`$, then $`S_q(M)\ge S_q(F)`$;
* (b) if every $`b_j=1`$, then $`S_q(M)\ge S_q(F)+S_q(M/F)`$.

*Proof.* Count the circuits inside $`F`$, those meeting exactly one class ($`\sum\omega_j`$ of them), and one circuit for each pair $`(D,X)`$ of Lemma 3. The last kind meets at least 3 classes, once each, and there are $`W(M',b)`$ of them. Then use $`m=|F|+\sum b_j`$ and $`r(M)=r(F)+r(M')`$. Theorem 1 gives $`S_q(M',b)\ge0`$. Part (a) follows from (\*) and Lemma 5, part (b) from $`\mathrm{def}(1)=0`$.

*Extra term.* Let $`F=L`$ be a line with at least 3 points, $`u,u'`$ in class $`i`$ and $`w,w'`$ in class $`j\ne i`$. We find a circuit $`C`$ with $`C\setminus L=\{u,u',w,w'\}`$. Such circuits meet exactly two classes, twice each, so they were not counted. The planes $`A_i=L\cup G_i`$ and $`A_j=L\cup G_j`$ are flats that meet in $`L`$. The lines $`uu'`$ and $`ww'`$ differ from $`L`$, so each has at most one point on $`L`$. Choose $`a\in L`$ on neither. The five points $`u,u',w,w',a`$ lie in the closure of $`L\cup\{u,w\}`$, which has rank 4, so they contain a circuit $`C`$. Suppose $`C`$ misses one of $`u,u'`$, say $`u'`$. If $`u\in C`$, then $`u`$ is in the closure of $`\{a,w,w'\}`$, inside $`A_j`$, which is false. So $`C`$ is inside $`\{a,w,w'\}`$, and $`a`$ lies on the line $`ww'`$, which is false. So $`C`$ contains $`u`$ and $`u'`$, and by symmetry $`w`$ and $`w'`$. ∎

## 4. Planes

For $`k\ge2`$ write $`g=\binom{k-1}2`$. In this section and the next, $`g`$ is this number and no longer the index of a class.

**Lemma 7.** $`\delta(L_k)=1+g`$ for $`k\ge2`$.

*Proof.* If $`y`$ is parallel to $`p`$ in the line, the circuits through $`y`$ are $`\{y,p\}`$ and the $`\binom{k-1}2`$ triples through $`p`$ with $`p`$ replaced by $`y`$. Otherwise $`y`$ is a new point on the line, with $`\binom k2=g+k-1\ge g+1`$ circuits. ∎

**Lemma 8.** Let $`P`$ be a plane, $`L`$ a line in $`P`$ with $`k\ge3`$ points, $`b=|P\setminus L|\ge2`$ and $`E=\binom b2`$. Then

```math
\delta(P)\ \ge\ \min\{\,1+g+E,\ 1+(b-1)(g+1)\,\}\ \ge\ g+2 .
```

*Proof.* Let $`P+y`$ be an extension.

*$`y`$ in the closure of $`L`$.* There are at least $`1+g`$ circuits through $`y`$ in $`L+y`$, by Lemma 7. Let $`u,w`$ be two points of $`P\setminus L`$. The set $`\{u,w\}`$ is independent, and $`y`$ is not parallel to $`u`$ or $`w`$. If $`\{u,w,y\}`$ is dependent, it is a circuit. Otherwise choose $`a\in L`$ not parallel to $`y`$ and not on the line $`uw`$, which is possible as $`k\ge3`$. The triples $`uwy`$, $`uwa`$, $`uya`$, $`wya`$ are independent, because $`a`$ and $`y`$ span the closure of $`L`$, which contains neither $`u`$ nor $`w`$. So $`\{u,w,y,a\}`$ is a circuit. These circuits contain $`y`$ and meet $`P\setminus L`$ in $`\{u,w\}`$, so they give $`E`$ further ones.

*$`y`$ not in the closure of $`L`$.* For a point $`u`$ of $`P\setminus L`$ not parallel to $`y`$ look at $`(P+y)/u`$. There $`L`$ is still a simple line of rank 2, and $`y`$ is in its closure and is not a loop. By Lemma 7 there are at least $`g+1`$ sets $`A\subseteq L`$ with $`A\cup\{y\}`$ a circuit of $`(P+y)/u`$. The set $`A\cup\{y\}`$ is not dependent in $`P+y`$, since $`y`$ is not in the closure of $`L`$ and $`A`$ is independent. So $`A\cup\{y,u\}`$ is a circuit of $`P+y`$. At least $`b-1`$ points $`u`$ are available. If exactly $`b-1`$ are, then $`y`$ is parallel to a point of $`P\setminus L`$, and that pair is one more circuit. If all $`b`$ are available, $`b(g+1)\ge1+(b-1)(g+1)`$.

Finally $`E\ge1`$ and $`b-1\ge1`$. ∎

Let $`f(v)=\binom{v-1}3-v+4`$. This equals $`c(P_v)=\binom{v-2}3+1+\binom{v-3}2`$.

**Proposition 9.** Let $`P`$ be a simple matroid of rank 3 on $`v\ge4`$ points. Then $`c(P)\ge f(v)`$, except $`c(K_4)=7=f(6)-1`$ and $`c(F_7)=14=f(7)-3`$. For $`v=5`$ and for $`v\ge8`$ equality holds only for $`P_v`$. For $`v=6`$, $`K_4`$ is the only matroid with $`c(P)\le7`$.

*Proof.* Let $`k`$ be the size of a longest line $`L`$ and $`b=v-k\ge1`$.

*Case $`k\ge4`$.* If $`b=1`$, then $`c(P)=\binom{v-1}3=f(v)+v-4>f(v)`$. Let $`b\ge2`$. We count these circuits:

* $`\binom k3`$ in $`L`$;
* at least $`g+1`$ for each pair off $`L`$ (Lemmas 4 and 7);
* for each triple off $`L`$ at least one circuit with exactly that part off $`L`$: the triple itself if it is collinear, and otherwise the triple with a point $`a`$ of $`L`$ on none of the three lines it spans. Each of these lines meets $`L`$ in at most one point, and $`k\ge4`$.

So $`c(P)\ge\binom k3+\binom b2(g+1)+\binom b3`$. By Vandermonde $`\binom{k+b-1}3=\binom k3+(b-1)\binom k2+k\binom{b-1}2+\binom{b-1}3`$, so $`c(P)-f(v)\ge X(b)`$, where

```math
X(b)=\binom b2(g+1)-(k-1)\binom{b-1}2-(b-1)\binom k2+k+b-4 .
```

With $`\binom k2=g+k-1`$ we get $`X(2)=0`$, $`X(3)=g-2k+5=(k-3)(k-4)/2\ge0`$ and $`X(b+1)-X(b)=b(g+2-k)+1-g`$. As $`g+2-k=(k-2)(k-3)/2>0`$, for $`b\ge3`$ the last expression is at least $`2g-3k+7=(k-3)^2>0`$. So $`c(P)\ge f(v)`$. Equality with $`b\ge2`$ needs $`b=2`$, or $`(b,k)=(3,4)`$ and $`v=7`$. For $`b=2`$ it needs the line through the two points off $`L`$ to meet $`L`$ in a point, since otherwise that pair counts $`\binom k2>g+1`$. Then $`P=P_v`$.

*Case $`k\le3`$.* Let $`\tau`$ be the number of 3-point lines. The 4-sets that are not circuits are those containing a 3-point line, so $`c(P)=\tau+\binom v4-\tau(v-3)=\binom v4-\tau(v-4)`$. Counting pairs, $`\tau\le v(v-1)/6`$. Also each point is on at most $`(v-1)/2`$ such lines.

* $`v\ge8`$: $`c(P)-f(v)\ge(v-3)(v-4)(v^2-7v-6)/24>0`$.
* $`v=7`$: $`\tau\le7`$, with equality only for $`F_7`$ (a Steiner triple system on 7 points), where $`c=14`$. If $`\tau\le6`$, then $`c\ge17=f(7)`$.
* $`v=6`$: each point is on at most 2 of the lines, so $`\tau\le4`$ and $`c=15-2\tau`$. If $`\tau=4`$, every point is on two of four lines that pairwise meet, which is $`K_4`$, and $`c=7`$. If $`\tau\le3`$, then $`c\ge9>f(6)=8`$.
* $`v=5`$: two 3-point lines share a point and cover all 5 points, so any further line has at most one point on each of them, hence at most 2 points. So $`\tau\le2`$ and $`c=5-\tau\ge3=f(5)`$, with equality for two 3-point lines sharing a point, $`P_5`$.
* $`v=4`$: $`c=1=f(4)`$. ∎

**Corollary 10.** Let $`q\ge2`$ and let $`P`$ be simple of rank 3. Then $`S_q(P)\ge T_q`$, except $`S_4(K_4)=1`$ (where $`T_4=2`$), $`S_5(F_7)=4`$ (where $`T_5=7`$) and $`S_6(F_7)=14`$ (where $`T_6=16`$). So $`S_q(P)\ge T'_q`$. As for equality:

* for $`q\ge7`$, $`S_q(P)=T_q`$ only for $`P=P_{q+2}`$;
* for $`q=6`$ and $`P\ne F_7`$, $`S_6(P)=T_6`$ only for $`P=P_8`$;
* for $`q=4`$, $`S_4(P)=1`$ only for $`P=K_4`$.

*Proof.* For $`v=3`$ we have $`S=3K-3\binom q2=3\binom q3`$, which is $`>T_q`$ for $`q\ge3`$ and equals $`0=T_2`$ for $`q=2`$. Let $`v\ge4`$ and $`h(v)=f(v)-\binom q2v+3K`$. Then

```math
h(v+1)-h(v)=\binom{v-1}2-1-\binom q2 .
```

This is $`\le-1`$ for $`v\le q+1`$, equals $`-1`$ at $`v=q+1`$, and is $`\ge q-1\ge1`$ for $`v\ge q+2`$. From $`\binom q2(q+1)=3K`$ we get $`h(q+2)=K-q+2-\binom q2=T_q`$. So $`h(v)\ge T_q`$, with equality only at $`v=q+2`$.

For $`K_4`$: $`S=h(6)-1\ge T_q`$ unless $`q=4`$, where it is 1. For $`F_7`$: $`S=h(7)-3`$.

* $`q=2,3`$: $`h(7)\ge T_q+3`$ directly, as $`h(7)`$ is 13 and 8, against $`T_q=0`$.
* $`q=4`$: $`h(7)=T_4+3`$.
* $`q=5`$: $`S=T_5-3=4`$.
* $`q=6`$: $`h(7)=T_6+1`$, so $`S=14`$.
* $`q\ge7`$: $`h(q)-h(q+1)=1+\binom q2-\binom{q-1}2=q`$, so $`h(7)\ge T_q+1+q\ge T_q+8`$.

*Equality.* For $`q\ge6`$, any $`P`$ other than $`K_4`$ and $`F_7`$ with $`v\ne q+2`$ has $`S\ge T_q+1`$. $`K_4`$ is not an equality case: $`h(6)=h(7)+6=T_6+7`$ at $`q=6`$, and $`h(6)\ge T_q+8`$ for $`q\ge7`$, so $`S(K_4)\ge T_q+6`$. $`F_7`$ appears only as listed. At $`v=q+2\ge8`$ Proposition 9 gives $`P_{q+2}`$. For $`q=4`$, $`S=1<T_4`$ forces the exceptional case, $`K_4`$. ∎

## 5. Main step

**Proposition 11.** Let $`q\ge4`$, and let $`M`$ be simple of rank at least 3. Then one of these holds.

* (I) $`M`$ has a plane $`P`$ with $`S_q(M)\ge S_q(P)`$ and $`\delta(P)\ge q-1`$.
* (II) $`S_q(M)>T_q`$.
* (III) $`M`$ has a line $`L`$ with $`k\ge3`$ points such that $`M/L`$ is simple, and $`S_q(M)\ge S_q(L)+S_q(M/L)`$.

*Proof.* If every line of $`M`$ has two points, take a point $`e`$. Then $`M/e`$ is simple and $`\delta(\{e\})=1`$, and Lemma 6(b) with Theorem 1 gives $`S_q(M)\ge S_q(\{e\})=\binom q3>T_q`$. This is (II).

Otherwise let $`L`$ be a line with 3 points if there is one, and else a line of least size at least 4. Put $`k=|L|`$ and $`g=\binom{k-1}2`$. If all planes through $`L`$ have only one point outside $`L`$, then (III) holds by Lemma 6(b).

Call a plane through $`L`$ with $`b\ge2`$ points outside $`L`$ *heavy*, and assume there is one. If a heavy plane $`P`$ has $`\delta(P)\ge q-1`$, we are in case (I) by Lemma 6(a). So assume

```math
\delta(P)\le q-2\quad\text{for every heavy plane }P.\qquad\text{(1)}
```

By Lemma 8, $`g+2\le q-2`$, so $`q\ge g+4`$. Put $`A=q-2-g\ge2`$. For the heavy planes, with $`b_j\ge2`$ and $`E_j=\binom{b_j}2`$, let $`\lambda_j=\mathrm{def}(b_j)-\omega_j`$. By Lemma 6, with the extra term, $`S_q(M)\ge S_q(L)-\Lambda`$, where $`\Lambda=\sum_j\lambda_j-\sum_{i<j}E_iE_j`$. It is enough to show $`\Lambda<R`$, where

```math
R=S_q(L)-T_q=\binom k3-k\binom q2+2K-\binom q3+q-2=\binom q3-(k-2)\binom q2+\binom k3+q-2 .
```

By (\*), Lemma 7 and Lemma 5, $`\lambda_j\le A\,E_j`$, and by Lemma 8 and (1), for each heavy plane

```math
E_j\le A-1\quad\text{or}\quad b_j-1\le\frac{q-3}{g+1}.\qquad\text{(2)}
```

**Bound on $`\Lambda`$.** If every $`E_j\le A`$, then $`\Lambda\le A\sum E_j-\sum_{i<j}E_iE_j`$, which is affine in each $`E_j\in[1,A]`$. With $`a`$ of them equal to 1 and $`s`$ equal to $`A`$ this is

```math
Aa-\binom a2-asA+sA^2-\binom s2A^2 .
```

For $`s\ge1`$ it is $`\le A^2\bigl(s-\binom s2\bigr)\le A^2`$. For $`s=0`$ it is $`a(2A+1-a)/2\le A(A+1)/2\le A^2`$. If some $`E_1>A`$, then $`\lambda_j\le A\,E_j\le E_1E_j`$ for all $`j\ne1`$, so $`\Lambda\le\lambda_1`$, and plane 1 satisfies the second part of (2). So

```math
\Lambda\le A^2,\quad\text{or}\quad\Lambda\le\lambda_1\ \text{ with }\ E_1>A\ \text{ and }\ h:=b_1-1\le\frac{q-3}{g+1}.\qquad\text{(3)}
```

**The case $`k=3`$.** Here $`g=1`$, $`q\ge5`$, $`A=q-3`$ and $`R=\binom q3-\binom q2+q-1`$, so $`R-A^2=(q-3)(q-4)(q-5)/6`$.

* For $`q\ge6`$ this is positive.
* For $`q=5`$ we have $`A=2`$, and (2) says $`E_j\le1`$ or $`b_j\le2`$. So all $`E_j=1`$ and $`\Lambda\le2a-\binom a2\le3<4=R`$.
* In the second case of (3), $`h\le z:=(q-3)/2`$, so $`b_1\le q`$. By Lemma 5 and (\*), $`\lambda_1\le qE_1-\binom{b_1+1}3-2E_1=h(h+1)(3q-8-h)/6`$. This increases in $`h`$ on $`[0,z]`$, because both $`h+1`$ and $`h(3q-8-h)`$ do, and neither is negative there. With $`q=2z+3`$ it is therefore $`\le z(z+1)(5z+1)/6`$, while $`R=z(8z^2+12z+4)/6`$. The difference is $`z(3z^2+6z+3)/6>0`$.

**The case $`k\ge4`$.** Then $`M`$ has no 3-point line.

*First $`q=g+4`$, so $`A=2`$.* Now (2) says $`E_j\le1`$ or $`b_j-1\le1`$, so every $`b_j=2`$. The line through the two points $`u,u'`$ of the heavy plane outside $`L`$ has 2 points or at least 4, and the latter would need $`b_j\ge3`$. So it does not meet $`L`$ in a point, and $`\omega_j\ge\binom k2`$, because $`u`$, $`u'`$ and any two points of $`L`$ form a circuit. (In terms of Lemmas 4 and 7: the extension point is parallel to a point $`a`$ of $`L`$ only if $`a`$ lies on that line.) So $`\lambda_j\le(q-1)-\binom k2=g+3-(g+k-1)=4-k\le0`$. Hence $`\Lambda\le0`$, and

```math
R=\tfrac q6(q-1)\bigl(q-2-3(k-2)\bigr)+\binom k3+q-2,\qquad q-3k+4=\tfrac{(k-3)(k-6)}2 .
```

This gives $`R=2`$ for $`k=4`$ (where $`q=7`$), $`R=3`$ for $`k=5`$ (where $`q=10`$), and $`R>0`$ for $`k\ge6`$.

*Now $`q\ge g+5`$, first case of (3).* As functions of $`q`$ for fixed $`k`$,

```math
R(q+1)-R(q)=\tfrac{q(q+3-2k)}2+1,\qquad A(q+1)^2-A(q)^2=2(q-2-g)+1 .
```

For $`q=g+4+i`$ with $`i\ge0`$ we have $`q+3-2k=(k^2-7k+16)/2+i\ge2+i`$ and $`q\ge7`$, so $`R(q+1)-R(q)\ge q+1+qi/2`$. At $`q=g+5`$ this gives $`R\ge R(g+4)+(g+4)+1`$, which is at least $`2+7+1=10`$ for $`k=4`$ and at least $`3+10+1`$ for $`k=5`$. For $`k\ge6`$ it is larger still, since $`R(g+4)>0`$ and $`g+4\ge14`$. So $`R>9=A^2`$. For $`i\ge1`$, $`q+1+qi/2\ge2(2+i)+1`$, because $`q\ge7`$. So $`R>A^2`$ for all $`q\ge g+5`$.

*Second case of (3).* $`E_1=h(h+1)/2>A=q-2-g`$ and $`q-3\ge h(g+1)`$, so $`h(h+1)>2\bigl(h(g+1)+1-g\bigr)`$, that is

```math
h^2-(2g+1)h+2g-2>0 .
```

The left side is $`-2`$ at $`h=1`$ and at $`h=2g`$. So the integer $`h\ge1`$ is at least $`2g+1`$, and $`q\ge3+(2g+1)(g+1)=2g^2+3g+4`$. Now

```math
\lambda_1\le A\,E_1\le\frac{q(q-3)(q+g-2)}{2(g+1)^2}\le\frac{q(q-1)(q+g)}{32},
```

as $`g\ge3`$. And $`R>\binom q3-(k-2)\binom q2=q(q-1)(q-3k+4)/6\ge q(q-1)(q-3g+1)/6`$, since $`k-1\le g`$ for $`k\ge4`$ gives $`3k-4\le3g-1`$. Finally $`32(q-3g+1)-6(q+g)=26q-102g+32>0`$, since $`q\ge3g+2g^2\ge9g`$. So $`\lambda_1<R`$.

In all cases $`\Lambda<R`$, which is (II). ∎

**Proof of Theorem 2.** For $`q=2,3`$ we have $`T'_q=0`$, and this is Theorem 1. Let $`q\ge4`$ and induct on the odd rank $`r`$. For $`r=1`$, $`S=K-\binom q2=\binom q3\ge T_q\ge T'_q`$. For $`r\ge3`$ use Proposition 11. In case (I) Corollary 10 gives $`S_q(M)\ge T'_q`$. Case (II) is clear. In case (III) $`S_q(L)\ge0`$ and $`M/L`$ has rank $`r-2`$. If $`M`$ has no $`F_7`$-minor, neither has $`M/L`$ nor $`P`$, so the $`F_7`$ exceptions do not arise. ∎

## 6. Equality

**Lemma 12.** Let $`q\ge4`$ and $`S_q(M)=0`$. Then $`M`$ is a direct sum of lines with $`q`$ or $`q+1`$ points, or $`r(M)=0`$.

*Proof.* Induct on $`r`$. In rank 1, $`S=\binom q3>0`$. In rank 2, $`S_q(L_k)=\binom k3-\binom q2k+2K`$ changes by $`\binom k2-\binom q2`$ from $`k`$ to $`k+1`$ and is 0 at $`k=q`$, so it is 0 only for $`k=q`$ and $`k=q+1`$. In rank at least 3, case (I) of Proposition 11 is impossible, as $`S_q(P)\ge T'_q>0`$, and so is (II), as $`T_q>0`$. So (III) holds with $`S_q(L)=S_q(M/L)=0`$. The line $`L`$ has $`q`$ or $`q+1`$ points, and $`M/L`$ is a sum of such lines.

If some circuit $`D`$ of $`M/L`$ were independent in $`M`$, Lemma 4 would give $`\delta(L)\ge2`$ circuits with $`C\setminus L=D`$ where Lemma 6 counts one, and $`S_q(M)>0`$. So every circuit of $`M/L`$ is dependent in $`M`$, hence a circuit of $`M`$ (Lemma 3). So $`r(M\setminus L)\le r(M/L)=r(M)-2`$, and $`M=L\oplus(M\setminus L)`$ with $`M\setminus L=M/L`$. ∎

**Lemma 13.** Let $`r(M)`$ be odd and $`S_q(M)=T'_q`$, and let $`q=4`$, or $`q\ge7`$, or $`q=6`$ and $`M`$ without $`F_7`$-minor (then $`T'_6`$ means $`T_6`$). Then $`M=Q\oplus`$ lines of $`q`$ or $`q+1`$ points, with $`Q=K_4`$ if $`q=4`$ and $`Q=P_{q+2}`$ otherwise.

*Proof.* Induct on $`r`$. For $`r=1`$, $`S=\binom q3>T'_q`$. Case (II) is impossible, since $`T'_q\le T_q`$.

*Case (I).* $`S_q(P)=T'_q`$, as it is at least $`T'_q`$ and at most $`S_q(M)`$. So $`P=Q`$ by Corollary 10. We have $`\delta(P)\ge q`$ by Lemma 8. For $`K_4`$ with a 3-point line, $`k=3`$, $`b=3`$ and $`g=1`$ give $`\min\{5,5\}\ge4`$. For $`P_{q+2}`$ with its line of $`q`$ points, the bound is $`\binom{q-1}2+2\ge q`$. In Lemma 6 with $`F=P`$, if some $`b_j\ge2`$, then $`\omega_j-\mathrm{def}(b_j)\ge E_j>0`$, so $`S_q(M)>S_q(P)`$, a contradiction. So $`M/P`$ is simple and $`S_q(M/P)=0`$. As in Lemma 12, since $`\delta(P)\ge2`$, we get $`M=P\oplus M/P`$, and Lemma 12 describes $`M/P`$.

*Case (III).* $`M/L`$ has odd rank, so $`S_q(M/L)\ge T'_q`$. Hence $`S_q(L)=0`$ and $`S_q(M/L)=T'_q`$. As in Lemma 12, $`M=L\oplus M/L`$, and induction applies to $`M/L`$. ∎

## 7. Proof of Theorems 3 and 4

By definition $`c(M)=\binom q2m-\binom{q+1}3n+S_q(M)`$. So for fixed $`n`$ and $`m`$, minimising $`c`$ is minimising $`S_q`$.

**Even rank, $`n=2t`$.** Let $`m=tq+j`$ with $`0\le j<t`$ and $`q\ge2`$. The sum of $`j`$ lines $`L_{q+1}`$ and $`t-j`$ lines $`L_q`$ has $`S_q=0`$, and it is the conjectured configuration. Theorem 1 gives $`s=\mathrm{conj}`$, over the reals as well, since lines of any size and direct sums exist there. The condition $`m\ge2n`$ means $`q\ge4`$, and Lemma 12 gives uniqueness, as $`j`$ is determined by $`m`$.

**Odd rank, $`n=2t+1`$, $`t\ge1`$, $`m>n`$.** As $`m-2\ge2t`$, we have $`m=tq+2+j`$ with $`q\ge2`$ and $`0\le j<t`$. The conjectured configuration is $`P_{q+2}`$ plus $`j`$ lines $`L_{q+1}`$ and $`t-1-j`$ lines $`L_q`$. It has $`S_q=T_q`$ by Corollary 10. (For $`q=2`$, $`P_4`$ has $`c=1`$ and $`S=0`$.) This is the configuration of the 1998 paper: $`m-2=tq+j`$ vectors spread evenly over $`t`$ planes, the last of them, a smallest one, sharing a vector with the plane of 3 vectors.

*Upper bounds.*

* $`K_4`$ plus $`j`$ lines $`L_5`$ and $`t-1-j`$ lines $`L_4`$: here $`q=4`$, $`m=6+4(t-1)+j=4t+2+j`$ and $`S_4=1`$. $`K_4`$ is a set of 6 real vectors.
* $`F_7`$ plus $`j`$ lines $`L_6`$ and $`t-1-j`$ lines $`L_5`$: here $`m=5t+2+j`$ and $`S_5=4`$.
* $`F_7`$ plus $`i`$ lines $`L_7`$ and $`t-1-i`$ lines $`L_6`$, $`1\le i\le t-1`$ (so $`n\ge5`$): here $`m=6t+1+i`$ and $`S_6=14`$.

Lines and direct sums of matroids are matroids.

*Lower bounds.* Use Theorem 2.

* $`q=4`$, that is $`4t+2\le m\le5t+1`$, that is $`2n\le m\le(5n-3)/2`$: $`s=s_{\mathbb R}=\mathrm{conj}-(T_4-1)=\mathrm{conj}-1`$.
* $`q=5`$, that is $`5t+2\le m\le6t+1`$, that is $`(5n-1)/2\le m\le3n-2`$: $`s_{\mathbb R}=\mathrm{conj}`$ and $`s=\mathrm{conj}-3`$.
* $`q=6`$, that is $`6t+2\le m\le7t+1`$: $`s_{\mathbb R}=\mathrm{conj}`$, and $`s=\mathrm{conj}-2`$ for $`m\le7t=(7n-7)/2`$.
* $`m=7t+1`$: use the inequality for $`q=7`$. Here $`\binom72m-\binom83n=21(7t+1)-56(2t+1)=35t-35`$ and $`\mathrm{conj}=15(7t+1)-35(2t+1)+16=35t-4`$, so the conjectured configuration has $`S_7=31=T_7+1`$. By Lemma 13, $`S_7(M)=T_7`$ would force $`M`$ to be $`P_9`$ plus lines of 7 or 8 points, so $`m\ge9+7(t-1)=7t+2`$. So $`S_7(M)\ge31`$ and $`s=\mathrm{conj}`$.
* For all other $`q`$, $`T'_q=T_q`$ and $`s=s_{\mathbb R}=\mathrm{conj}`$.

*Uniqueness.* Use Lemma 13 for $`q\ge7`$, that is $`m\ge7t+2=(7n-3)/2`$; for $`q=6`$ without $`F_7`$-minors, that is $`m\ge6t+2=3n-1`$; and for $`q=4`$, with $`K_4`$. For $`q=5`$ over the reals, replace $`P_7`$ in the conjectured configuration by two 4-point lines sharing a point. This plane has 7 points and $`4+4+\binom32^2=17=f(7)`$ circuits, so it gives a second minimiser. ∎

**Remark (ties for small $`m`$, even $`n`$).** $`S_3`$ vanishes also for $`P_5`$ (5 points, rank 3, 3 circuits). So for $`n=6`$ and $`m=10`$ both $`L_3\oplus L_3\oplus L_4`$ and $`P_5\oplus P_5`$ have 6 circuits. For $`m=n+1`$ any single circuit plus coloops has $`c=1`$. So the uniqueness in the conjecture fails for some small $`m`$. That minimisers need not be unique was known: the 1998 paper draws two for four vectors and three for seven vectors in rank 3.

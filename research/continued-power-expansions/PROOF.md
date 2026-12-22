# Proofs

The [README](README.md) explains the question in plain language and has the credits and the checking status. The proofs are by hand. Interval arithmetic is used only as a check of a few constants.

**Notation.** Martin writes α for the exponent and $`\alpha_0=4.1410415\ldots`$ for the threshold. Here the exponent is **s** and the threshold $`s_0`$, because it stands in many exponents. Page numbers of Martin's paper are those of [arXiv:math/0206166](https://arxiv.org/abs/math/0206166).

## 0. Definitions and statements

Let $`f_s(t)=t^{-s}`$ with $`s>0`$. For $`a\ge1`$ and $`x\in[0,1]`$ put

```math
T_a(x)=f_s(a+x)=(a+x)^{-s}.
```

$`T_a`$ is strictly decreasing and maps $`[0,1]`$ into $`(0,1]`$. The following is as in Martin's paper, pp. 2–3.

* $`C_i`$ is the set of infinite sequences $`[a_0;a_1,a_2,\dots]`$ of integers with $`a_j\ge1`$ for $`j\ge1`$. $`C_t`$ is the set of finite ones, $`[a_0;a_1,\dots,a_n]`$, where the last term must be at least 2 if $`n\ge1`$. $`C`$ is the union of the two.
* **Expansion** $`E(x)`$: put $`x_0=x`$, $`a_j=\lfloor x_j\rfloor`$, $`x_{j+1}=f_s^{-1}(x_j-a_j)`$, and stop when $`x_j`$ is an integer.
* **Value** $`V`$: $`V([a_0;\dots,a_n])=a_0+T_{a_1}\cdots T_{a_n}(0)`$. For an infinite sequence write $`V_n`$ for this number, taken from the first terms up to $`a_n`$, and let V be the limit of the $`V_n`$ if it exists.
* $`f_s`$ is **faithful** if V is defined on all of C, and $`E:\mathbb R\to C`$ and $`V:C\to\mathbb R`$ are inverse to each other.

For $`s>1`$ let $`M(s)=(s-1)^{s+1}/s^s`$.

**Lemma 0.** M is strictly increasing on $`(1,\infty)`$, and $`M(s_0)=1`$ for exactly one $`s_0`$. It lies between 4 and 5.

*Proof.* $`(\ln M)'=\ln(1-\frac1s)+\frac2{s-1}\ge-\frac1{s-1}+\frac2{s-1}>0`$, and $`M(4)=243/256<1<4096/3125=M(5)`$. ∎

The equation $`M(s)=1`$ is Martin's $`y^y=(y-1)^{y+1}`$. Interval arithmetic gives $`4.14104152541078<s_0<4.14104152541080`$.

**Theorem A.** $`f_s`$ is faithful if and only if $`0<s\le s_0`$.

The part $`0<s<s_0`$ is Martin's conjecture (p. 10). The end point is not mentioned there. The failure for $`s>s_0`$ is stated there.

**Theorem B.** Let $`s>s_0`$, and let the digits be integers as above.

1. For an infinite sequence the limit V exists if and only if $`a_j\ge2`$ for infinitely many j.
2. $`E:\mathbb R\to C`$ is onto. An element of C is the expansion of exactly one real number, unless all its terms from some place on are 1. Then it is the expansion of all numbers in a compact interval of positive length, and of no others. For $`[1;1,1,\dots]`$ this interval is $`[1+u,1+v]`$, where $`u<v`$ are the two outer fixed points of $`T_1T_1`$.

## 1. Two lemmas

Let $`J_n=T_{a_1}\cdots T_{a_n}([0,1])`$, and let $`|J|`$ be the length of an interval J.

**Lemma 1.** $`J_1\supseteq J_2\supseteq\cdots`$, and $`V_m-a_0`$ lies in $`J_n`$ for $`m\ge n`$. If $`|J_n|\to0`$, then V exists, $`V-a_0`$ is the only common point of all $`J_n`$, and $`|V_n-V|\le|J_n|`$.

*Proof.* $`T_a`$ maps $`[0,1]`$ into itself, and $`V_m-a_0=T_{a_1}\cdots T_{a_n}\bigl(T_{a_{n+1}}\cdots T_{a_m}(0)\bigr)`$. ∎

**Lemma 2 (key inequality).** Let $`D(y)=s^2\,(y+y^{1-s})^{-(s+1)}`$. For $`a,b\ge1`$, $`x\in[0,1]`$ and $`y=b+x`$ we have

```math
0<(T_aT_b)'(x)=s^2\,(ay+y^{1-s})^{-(s+1)}\le D(y),
```

with equality if a = 1. Moreover:

* **(i)** If $`0<s\le2`$ and $`y\ge1`$, then $`D(y)\le q(s):=s^2/2^{s+1}\le\frac12`$.
* **(ii)** If $`s>1`$ and $`y>0`$, then $`D(y)\le\lambda(s):=M(s)^{(s-1)/s}`$, with equality only at $`y_0=(s-1)^{1/s}`$. D increases on $`(0,y_0]`$ and decreases on $`[y_0,\infty)`$.

*Proof.* The formula is the chain rule: $`(T_aT_b)'(x)=s^2(a+y^{-s})^{-s-1}y^{-s-1}`$. Let $`g(y)=y+y^{1-s}`$, so $`g'(y)=1-(s-1)y^{-s}`$.

(i) For $`y\ge1`$ and $`s\le2`$ we have $`g'(y)\ge0`$. So $`g(y)\ge g(1)=2`$, which gives $`D(y)\le s^2/2^{s+1}`$. The logarithmic derivative of $`q`$ is $`2/s-\ln2>0`$ for $`s\le2`$, so $`q(s)\le q(2)=\frac12`$.

(ii) The weighted inequality between the arithmetic and the geometric mean, with the weights $`(s-1)/s`$ and $`1/s`$, gives in one line

```math
y+y^{1-s}=\frac{s-1}s\cdot\frac{s\,y}{s-1}+\frac1s\cdot s\,y^{1-s}\ \ge\ \Bigl(\frac{s\,y}{s-1}\Bigr)^{\frac{s-1}s}\bigl(s\,y^{1-s}\bigr)^{\frac1s}=s\,(s-1)^{-\frac{s-1}s},
```

because the powers of y cancel. Hence $`D(y)\le s^{1-s}(s-1)^{(s-1)(s+1)/s}=M(s)^{(s-1)/s}`$. Equality holds only if $`y/(s-1)=y^{1-s}`$, that is $`y=y_0`$. The last statement follows from the sign of $`g'`$. ∎

For $`s\ge2`$ we have $`1\le y_0\le2`$, so the bound in (ii) is attained by $`T_1T_1`$ on $`[0,1]`$. For $`1<s<2`$ the point $`y_0`$ is below 1. Then (ii) is true but not sharp for $`y\ge1`$, and (i) is the better bound.

## 2. The lengths tend to 0 up to the threshold

**Proposition 3.** For every sequence of *real* numbers $`a_j\ge1`$, with $`k=\lfloor n/2\rfloor`$:

* for $`0<s\le2`$: $`|J_n|\le q(s)^k\le2^{-k}`$;
* for $`2\le s<s_0`$: $`|J_n|\le\lambda(s)^k`$, and $`\lambda(s)<1`$;
* for $`s=s_0`$: $`|J_n|\le(1+k/15)^{-1/2}`$.

*Proof.* Take the maps in pairs from the left and apply the pairs from the inside. If one innermost map is left over, it sends $`[0,1]`$ into $`[0,1]`$. The first two lines follow from Lemma 2, because $`M(s)<1`$ for $`s<s_0`$.

*The end point.* Let $`s=s_0`$. Now $`D\le1`$ with equality only at $`y_0`$, so there is no fixed factor, and we need a lower bound for the loss $`1-D`$. The constants below hold for all s between 4.141 and 4.142. They can be checked with a pocket calculator, and [intervals.py](intervals.py) checks them with intervals.

* $`1.31<y_0<1.33`$. As $`D(y_0)=1`$, $`g(y_0)=s^{2/(s+1)}<1.75`$.
* On $`[1,2]`$, $`g''(y)=s(s-1)y^{-s-1}\ge s(s-1)2^{-s-1}>0.36`$, and $`g'(y_0)=0`$. With $`d=y-y_0`$ this gives $`g(y)\ge g(y_0)+0.18\,d^2\ge g(y_0)(1+d^2/10)`$.
* As $`s+1>5`$, Bernoulli's inequality gives $`D(y)=(g(y)/g(y_0))^{-(s+1)}\le1/(1+d^2/2)`$. On $`[1,2]`$ we have $`|d|<0.69`$, so $`d^2/2<0.2381`$ and

```math
1-D(y)\ \ge\ \frac{d^2/2}{1.2381}\ \ge\ 0.4\,(y-y_0)^2\qquad(1\le y\le2).
```

* For $`y\ge2`$, D is decreasing, so $`1-D(y)\ge1-D(2)\ge0.4\cdot0.67^2>\frac16`$.

Let $`I\subseteq[0,1]`$ be an interval of length h. The numbers $`y=b+x`$ with x in I fill an interval of length h. Let its part in $`[1,2]`$ have length $`h_1`$ and its part above 2 have length $`h_2`$, so $`h_1+h_2=h`$. (Both can be positive only if b is not an integer.) By Lemma 2 the length of $`T_aT_b(I)`$ is at most h minus the integral of $`1-D`$ over this interval. The integral of $`(y-y_0)^2`$ over an interval of length $`h_1`$ is at least $`h_1^3/12`$. So the loss is at least

```math
0.4\,\frac{h_1^3}{12}+\frac{h_2}6=\frac{h_1^3}{30}+\frac{h_2}6 .
```

As $`h^3-h_1^3=h_2(h^2+hh_1+h_1^2)\le3h_2`$, this is at least $`(h^3-3h_2)/30+h_2/6\ge h^3/30`$. Hence

```math
|T_aT_b(I)|\le h-\frac{h^3}{30}\qquad\text{for all }a,b\ge1 .
```

The function $`h-h^3/30`$ increases on $`[0,1]`$. If $`0<h'\le h(1-h^2/30)`$, then $`1/h'^2\ge h^{-2}(1-h^2/30)^{-2}\ge h^{-2}+\frac1{15}`$. We start with a length of at most 1. So after k pairs the length is at most $`(1+k/15)^{-1/2}`$. ∎

**The order $`n^{-1/2}`$ is right.** For $`s=s_0`$ and all digits 1,

```math
|J_n|\,\sqrt n\ \longrightarrow\ 2\,y_0\,\sqrt{\frac6{s_0^2-1}}=1.60723\ldots
```

*Proof.* Let $`G=T_1T_1`$ and $`w=1/(s_0-1)`$. As $`M(s_0)=1`$, $`T_1(w)=w`$ and $`1+w=y_0`$. So $`G(w)=w`$, $`G'(w)=D(y_0)=1`$, $`G''(w)=D'(y_0)=0`$ and

```math
G'''(w)=D''(y_0)=-(s_0+1)\,\frac{g''(y_0)}{g(y_0)}=-\frac{s_0^2-1}{y_0^2},
```

because $`g(y_0)=y_0\,s_0/(s_0-1)`$ and $`g''(y_0)=s_0(s_0-1)y_0^{-s_0-1}=s_0/y_0`$. So $`G(w+t)=w+t-ct^3+O(t^4)`$ with $`c=(s_0^2-1)/(6y_0^2)`$.

As $`G'<1`$ except at w, the iterates $`G^k(0)`$ and $`G^k(1)`$ tend to w from the two sides. The recursion $`t\mapsto t-ct^3+O(t^4)`$ gives $`1/t^2\mapsto1/t^2+2c+o(1)`$, so $`|G^k(x)-w|\sim(2ck)^{-1/2}`$. For $`n=2k`$ the length of $`J_n`$ is the sum of the two distances, $`2(cn)^{-1/2}`$ asymptotically. For odd n apply $`T_1`$ once more. This does not change the limit, as $`|T_1'(w)|=G'(w)^{1/2}=1`$. ∎

So at the threshold no geometric rate holds for all sequences, and the exponent −1/2 in Proposition 3 cannot be improved.

## 3. From lengths to faithfulness

**Proposition 4.** If $`|J_n|\to0`$ for all sequences of integers $`a_j\ge1`$, then $`f_s`$ is faithful.

*Proof.* V is defined on all of C by Lemma 1.

*$`E(V(c))=c`$.* Let c be infinite and $`K_j=V([a_j;a_{j+1},\dots])`$. As $`f_s`$ is continuous, $`K_j=a_j+f_s(K_{j+1})`$. All $`K_j`$ are finite, so $`f_s(K_{j+1})>0`$ and $`K_j>a_j\ge1`$ for $`j\ge1`$. So $`0<f_s(K_{j+1})<1`$ for all $`j\ge0`$. Hence $`\lfloor K_j\rfloor=a_j`$, $`K_j`$ is not an integer, and $`f_s^{-1}(K_j-a_j)=K_{j+1}`$. This means $`E(K_0)=c`$. If c is finite, the same argument works with $`K_n=a_n\ge2`$ as the last number. For n = 0 there is nothing to show.

*$`V(E(x))=x`$.* If $`E(x)`$ stops at $`x_n=a_n`$, unwind the definition. If not, then $`x-a_0=T_{a_1}\cdots T_{a_n}(f_s(x_{n+1}))`$ with $`f_s(x_{n+1})\in(0,1)`$. So $`x-a_0`$ is in every $`J_n`$, and $`x=V(E(x))`$ by Lemma 1. ∎

Propositions 3 and 4 prove Theorem A for $`0<s\le s_0`$. For $`s>s_0`$ the sequence of ones has no limit (Lemma 6 below), so $`f_s`$ is not faithful.

The proof of Proposition 4 treats one sequence c at a time. For c it uses only that $`|J_n|\to0`$ for c and for its tails. This is needed in Section 4.

## 4. Above the threshold

Let $`s>s_0`$ and $`G=T_1T_1`$ on $`[0,1]`$. By Lemma 2, $`G'(x)=D(1+x)`$, and $`\lambda(s)>1`$. We have $`1<y_0<2`$, because $`1<s-1<2^s`$. So $`G'`$ increases on $`[0,y_0-1]`$ and decreases on $`[y_0-1,1]`$.

**Lemma 5.** G has exactly three fixed points $`u<w<v`$ in $`[0,1]`$, and $`T_1(w)=w`$, $`T_1(u)=v`$, $`T_1(v)=u`$. Moreover $`0<u<y_0-1<v<1`$ and $`\mu:=G'(u)=G'(v)<1`$.

*Proof.* $`T_1`$ decreases from 1 to $`2^{-s}`$ on $`[0,1]`$. So it has exactly one fixed point w, and $`0<w<1`$. Here $`G'(w)=T_1'(w)^2=\bigl(sw/(1+w)\bigr)^2`$. This is greater than 1 if and only if $`w>z:=1/(s-1)`$, that is $`T_1(z)>z`$, that is $`((s-1)/s)^s>1/(s-1)`$, that is $`M(s)>1`$. This holds.

Let $`\varphi(x)=G(x)-x`$. Then $`\varphi(0)>0`$, $`\varphi(w)=0`$, and $`\varphi(1)<0`$, as $`G(1)=T_1(2^{-s})<1`$. Since $`G'`$ first increases and then decreases, the set where $`G'>1`$ is an interval with ends $`p<q`$. It contains w and $`y_0-1`$. So $`\varphi`$ decreases strictly on $`[0,p]`$, increases strictly on $`[p,q]`$ and decreases strictly on $`[q,1]`$.

If p were 0, $`\varphi`$ would increase from $`\varphi(0)>0`$ to $`\varphi(w)=0`$, which is impossible. So $`p>0`$, $`G'(p)=1`$ and $`p<y_0-1`$. As $`\varphi(q)>\varphi(w)=0>\varphi(1)`$, we have $`q<1`$, $`G'(q)=1`$ and $`q>y_0-1`$. As $`\varphi(p)<\varphi(w)=0<\varphi(0)`$, $`\varphi`$ has exactly one zero u in $`[0,p]`$, and $`0<u<p`$. In the same way it has exactly one zero v in $`[q,1]`$, and $`q<v<1`$. On $`[p,q]`$ the only zero is w.

$`T_1`$ permutes the zeros of $`\varphi`$, reverses their order and fixes w. So it exchanges u and v. By the chain rule $`G'(u)=T_1'(v)\,T_1'(u)=G'(v)`$. As $`u<p<y_0-1`$ and $`G'`$ increases strictly there, $`G'(u)<G'(p)=1`$. ∎

**Lemma 6 (all digits 1).** If $`a_j=1`$ for all $`j\ge1`$, the $`J_n`$ decrease to $`[u,v]`$, and $`V_n`$ has no limit.

*Proof.* G is increasing. So $`G^k(0)`$ increases to the smallest fixed point u, and $`G^k(1)`$ decreases to the largest one, v. So $`J_{2k}=[G^k(0),G^k(1)]`$ decreases to $`[u,v]`$, and $`J_{2k+1}=T_1(J_{2k})`$ decreases to $`T_1([u,v])=[u,v]`$. Finally $`V_{2k}-a_0=G^k(0)\to u`$ and $`V_{2k+1}-a_0=T_1(G^k(0))\to v`$. ∎

**Lemma 7.** Let $`A=[0,u]`$ and $`B=[v,1]`$. For every *integer* $`a\ge1`$, $`T_a`$ maps B into A, and maps A into A or into B. For $`a\ge2`$, $`T_a([0,1])\subseteq A`$. If I is an interval inside A or inside B, then $`|T_aT_b(I)|\le\mu|I|`$ for all integers $`a,b\ge1`$.

*Proof.* $`T_1(A)=[v,1]=B`$ and $`T_1(B)=[2^{-s},u]\subseteq A`$. For $`a\ge2`$, $`T_a([0,1])\subseteq(0,2^{-s}]`$, and $`2^{-s}=T_1(1)\le T_1(v)=u`$.

By Lemma 2 it is enough to show $`D(b+x)\le\mu`$ for x in A or B.

* b = 1, x in A: $`1+x\le1+u<y_0`$, and D increases there. So $`D(1+x)\le D(1+u)=\mu`$.
* b = 1, x in B: $`1+x\ge1+v>y_0`$, and D decreases there. So $`D(1+x)\le D(1+v)=\mu`$.
* b ≥ 2: $`b+x\ge2>1+v>y_0`$. So again $`D(b+x)\le\mu`$. ∎

**Proposition 8.** Let $`s>s_0`$ and let $`a_1,a_2,\dots`$ be integers $`\ge1`$ with $`a_m\ge2`$. For $`n\ge m`$, $`|J_n|\le\mu^{\lfloor(m-1)/2\rfloor}`$.

*Proof.* $`J_n\subseteq T_{a_1}\cdots T_{a_{m-1}}(I)`$ with $`I=T_{a_m}([0,1])\subseteq A`$ and $`|I|\le2^{-s}`$. By Lemma 7 all images of I on the way lie in A or in B. Take the m − 1 maps in pairs from the inside. Each pair gives a factor $`\mu`$. One map may be left over, with $`|T_a'|\le s`$. As $`s\,2^{-s}<1`$, the bound follows. ∎

The bound depends only on the *place* m of a digit that is at least 2. Long runs of ones before it do no harm.

*Proof of Theorem B.* **Part 1.** If $`a_m\ge2`$ for infinitely many m, then $`|J_n|\to0`$ by Proposition 8, and V exists. If $`a_j=1`$ for all $`j>m`$, then $`V_n=a_0+T_{a_1}\cdots T_{a_m}(z_n)`$, where $`z_n`$ has the two limit points u and v by Lemma 6. The map in front is continuous and injective. So $`V_n`$ has two limit points.

**Part 2.** If c is finite, or has infinitely many terms $`\ge2`$, then so do its tails, and the proof of Proposition 4 applies word for word. So c is the expansion of exactly one number.

Now let $`a_j=1`$ for all $`j>m`$, with m as small as possible. First take $`c=[1;1,1,\dots]`$. For z in (0, 1) we have $`E(1+z)=c`$ if and only if z lies in $`T_1^n((0,1))`$ for all n. As $`T_1^2([0,1])\subseteq(0,1)`$,

```math
T_1^{n+2}([0,1])\subseteq T_1^n((0,1))\subseteq T_1^n([0,1]).
```

So the set of these z is the intersection of the $`J_n`$, which is $`[u,v]`$ by Lemma 6. (For z = 0 the expansion is finite.) In general, $`E(x)=c`$ if and only if $`x=a_0+T_{a_1}\cdots T_{a_m}(z)`$ with z in $`[u,v]`$. The map is injective and continuous, so this is a compact interval of positive length. ∎

**Periodic sequences.** So every periodic sequence of digits, except 1, 1, 1, …, converges for *every* $`s>0`$, and it is the expansion of exactly one number. Martin reports computational evidence for this on p. 10. Sequences such as $`[3;2,1,1,1,\dots]`$, with ones from some place on, fail above the threshold too.

## 5. Two remarks

**Conjugacy.** By Martin's Theorem 11 (p. 8) a function is faithful if and only if it is "chorus-line conjugate" to $`1/x`$. So $`x^{-s}`$ is chorus-line conjugate to $`1/x`$ exactly for $`0<s\le s_0`$. Martin derives this from the conjecture for $`s\ne s_0`$ (p. 10).

**Real terms.** Proposition 3 holds for real terms $`\ge1`$. More generally let $`s>1`$ and let all $`a_j\ge c>0`$ be real. Then $`T_a`$ maps $`[0,c^{-s}]`$ into itself for $`a\ge c`$, and the same line with the two means gives

```math
(T_aT_b)'\le s^2\,(cy+y^{1-s})^{-(s+1)}\le\lambda(s)\,c^{-(s-1)(s+1)/s}.
```

This is below 1 if and only if $`c>Q_s:=(s-1)/s^{s/(s+1)}`$. So all sequences of real terms $`\ge c>Q_s`$ converge, with a geometric rate. $`Q_s`$ is the number in Schönefuss's criterion for constant terms, see Section 6. Theorem B is for integer digits only. Its proof uses that a digit is either 1 or at least 2.

## 6. How close this is to earlier work

**Jones 2025.** Dixon J. Jones, *Divergence conditions for continued reciprocal powers*, Aust. J. Math. Anal. Appl. 22 (2025), no. 2, Art. 15, studies for $`p>1`$ the map

```math
\Psi(x)=u+(v+x^{-p})^{-p}.
```

Formulas (6.3) to (6.5) (p. 10) compute its derivative and show that the largest value is above 1 exactly when $`v<Q_p=(p-1)/p^{p/(p+1)}`$. Proposition 6.5(i) (pp. 12–13) says that for $`v>Q_p`$ and every $`u\ge0`$ there is "one strongly attracting point", because then $`\Psi`$ is a contraction. This is Lemma 2(ii) in other letters, for one map, so for sequences of period two.

**The missing sentence.** The derivative of $`\Psi`$ becomes smaller when v grows, and $`Q_p<1`$ exactly for $`p<s_0`$. So for integer digits all two-step maps contract by one common factor, and every sequence converges. This is the convergence half of Theorem A for $`1<s<s_0`$. The paper is about divergence. It does not draw this conclusion and does not mention Martin's conjecture. Proposition 6.5(vi), with one repelling and two attracting points, is in substance our Lemma 5.

**Schönefuss 1992, as quoted by Jones (p. 4).** We could not read the text itself.

* Corollary 2.4: constant terms $`a>0`$ converge if and only if $`a\ge Q_p`$. With a = 1 this is the threshold $`s_0`$ for the sequence of ones, end point included.
* Theorem 2.6 gives convergence if $`p^{n+1}\prod_{i\le n}(a_ia_{i+1}^p+1)^{-1}\to0`$. Apply it to the digits from $`a_1`$ on (the integer $`a_0`$ in front plays no role). Each factor is then at least 2, so all sequences converge for $`1<p<2`$. For all ones and $`p\ge2`$ the condition fails.

**Contraction in one step.** For $`0<s<1`$, $`|T_a'|\le s`$. Martin notes that Kakeya's theorem is relevant there. Laugwitz 1990, Korollar 2 (p. 94), gives convergence whenever $`|f'|\le q<1`$ on the range of the terms. For $`x^{-s}`$ it is enough that all terms stay above a bound larger than $`s^{1/(1+s)}`$. This covers $`s<1`$, and digits $`\ge2`$ for every s. For $`s<1`$ and positive terms Jones has a necessary and sufficient condition in an earlier paper, *Continued reciprocal roots*, Ramanujan J. 38 (2015), 435–454. We know it only from its zbMATH summary and from a thesis that uses it (see the README). The case s = 1 is classical.

**General theory.** That an f-expansion is valid when some iterate expands uniformly is a standard argument, and so is the $`n^{-1/2}`$ law at a neutral fixed point of this kind. We say this from general knowledge and did not look up references. Proposition 4 is routine.

**Divergence.** That sequences with ones from some place on diverge for $`s>s_0`$ follows from Martin's observation on $`[1;1,1,\dots]`$ and Jones's Proposition 2.1 (p. 3): a sequence converges if and only if one of its tails does. The proof of Jones's Theorem 7.1 (pp. 14–17) covers this case too.

**What we did not find elsewhere:** the end point for all sequences, and the rest of Theorem B: convergence whenever infinitely many digits are at least 2, and the description of E.

## 7. What the computer does

The proof needs numbers only for the constants at $`s=s_0`$ in Proposition 3. [intervals.py](intervals.py) checks them for all s between 4.141 and 4.142. It also proves $`D<1`$ on $`1\le s\le4.1405`$, $`y\ge1`$ again with boxes, without the formula for $`\lambda`$. Between 4.1405 and $`s_0`$ only the proof speaks. [bounds.py](bounds.py) tests the bounds of Propositions 3 and 8 on extreme sequences and recomputes numbers printed by Martin.

# Star sizes for bottom reversals

This page proves Theorem 2 of the [README](README.md). The source is [Boldi, Furia and Vigna, §8, Figure 6 and Table 2](https://arxiv.org/pdf/2207.06218#page=14).

## Setting

Take the path $`0,3,2,1`$. Add $`k\ge1`$ vertices to 0 so that they form a clique with it, and call them class 4. Do the same at 2, and call those class 6. Attach $`s\ge0`$ leaves to 1, and call them class 5. Then insert the edge 01. The numbers 0 to 6 are the labels of the paper.

The score of a vertex is its entry in the positive eigenvector of the adjacency matrix for the largest eigenvalue. A larger score means a higher rank. Vertices of one class have equal scores, so the eigenvector satisfies seven equations in which $`s`$ is only a coefficient. For real $`s`$ that is not an integer we mean these seven equations. An actual graph needs an integer $`s`$.

We write $`x_i`$ for the score of class $`i`$ before the insertion and $`x'_i`$ for the score after it, both scaled so that $`x_0=x'_0=1`$.

## Theorem

Put

```math
d(t)=1+t-k,\qquad Y(t)=\frac{(t-k)t(t+1)}{d(t)}-1,\qquad
S(t)=t^2\left(1-\frac{Y(t)}{Y(t)^2-1}\right).
```

As shown below, $`t`$ is the eigenvalue before the insertion, $`Y(t)`$ is the score of vertex 2, and $`S(t)`$ is the star size that leads to this eigenvalue. Let $`l,u>k`$ be the solutions of

```math
Y(l)=\sqrt{1+l/d(l)},\qquad Y(u)=\sqrt{1+u},
```

and define

```math
L=S(l),\quad U=S(u),\quad p=k+\frac{2}{\sqrt{(k-1)^2+4}+k-1},
\quad P=(k-1)^2-d(p)^2.
```

So $`p`$ is the root above $`k`$ of $`(p-k)(p-1)=1`$. A star size $`s`$ gives the **strict reversal** $`x_4<x_1<x_0`$ before and $`x'_1<x'_4`$ after exactly when

```math
L<s<\min(U,P).
```

* For $`k\le3`$ there is no such $`s`$. For $`k=4`$ the upper end is $`P`$. For every $`k\ge5`$ it is $`U`$.
* For integers $`s`$ the same condition describes **all** bottom violations caused by this insertion, in the sense of Definitions 2 and 3 of the paper, with its rules for ties and for either endpoint.
* For each $`k`$ at most one integer works.

Put $`m=\sqrt k`$ and $`B=k^2-k^{3/2}-\sqrt k/2`$. For every $`k\ge36`$,

```math
B-1/2<L<B<U<B+1/2.                         \tag{1}
```

So $`B`$ itself is a size that works. The only integer that can work is the one nearest to $`B`$, and neither works if there are two nearest ones. For $`k=m^2`$ with an integer $`m\ge6`$, an integer size exists exactly when $`m`$ is even, and it is $`s=m^4-m^3-m/2`$. Moreover,

```math
L=B-\tfrac12+\frac{13}{8m}+O(m^{-2}),\qquad
U=B+\frac{17}{8m}+O(m^{-2}).                              \tag{2}
```

The set of positive integers $`k`$ for which an integer size exists has natural density $`1/2`$.

## 1. The equations and the two comparisons

The graph is connected, so by Perron–Frobenius a positive eigenvector belongs to the largest eigenvalue. That eigenvalue exceeds $`k`$, because the graph properly contains a clique with $`k+1`$ vertices (or by the clique equations and positivity). Symmetry gives equal entries on each class. With $`x_0=1`$, the equations before the insertion are

```math
t=x_3+kx_4,\quad tx_1=x_2+s x_5,\quad tx_2=x_1+x_3+kx_6,\quad
tx_3=1+x_2,\quad d x_4=1,\quad t x_5=x_1,\quad d x_6=x_2.
```

For $`s=0`$ the unused entry $`x_5`$ can still be defined by this equation. Since $`Y=t(t-k/d)-1`$, substitution gives

```math
x_2=Y,\quad x_1=(Y^2-1)/t,\quad x_4=1/d,\quad s=S(t).
```

Thus $`Y>1`$ and $`s\ge0`$ requires $`Y\ge\varphi=(1+\sqrt5)/2`$. Conversely, these formulas give a positive solution whenever $`Y>1`$ and $`s=S(t)\ge0`$. The function $`Y`$ increases from $`-1`$ to infinity. In fact $`Y'=2t+k(k-1)/d^2`$. The factor $`1-Y/(Y^2-1)`$ increases on $`Y>1`$, so $`S`$ increases from zero to infinity as $`t`$ runs over the values with $`Y\ge\varphi`$. So each real $`s\ge0`$ belongs to exactly one $`t`$.

In the equation for $`l`$ the right side is nonincreasing, and in the one for $`u`$ it has derivative less than one, while $`Y`$ has derivative more than one. This proves existence, uniqueness and $`l<u`$. The two strict comparisons $`x_4<x_1<1`$ are exactly $`l<t<u`$. If $`Y(l)<\varphi`$ then $`L<0`$ and the lower condition holds automatically. The upper bound $`U`$ is positive since $`u>\varphi`$ (for $`k=1`$, $`Y(\varphi)=\varphi^2-2<\varphi`$). So the condition before the insertion is $`L<s<U`$.

After the insertion let $`T`$ denote the largest eigenvalue. Symmetry gives $`x'_0=x'_2=1`$. The equations now give

```math
x'_3=2/T,\qquad x'_1=2T/(T^2-s),\qquad
Y(T)=1+2T^2/(T^2-s),\qquad x'_4=x'_6=1/d(T).
```

The equation for $`Y(T)`$ has a unique solution above $`\max(k,\sqrt s)`$, because the left side increases, the right side does not, and the limits at both ends have the right order. It gives a positive vector. Also $`T>t`$ since the right side evaluated at $`t`$ is $`1+2(Y^2-1)/Y>Y`$ for $`Y\ge\varphi`$, and $`T>2`$ since for $`k=1`$, $`Y(2)=2<3`$.

Now $`x'_1=(Y(T)-1)/T`$, and

```math
d(T)(Y(T)-1)-T=(T+2)((T-k)(T-1)-1).
```

Thus $`x'_1<x'_4`$ holds exactly when $`T<p`$. The star size for which $`T=p`$ is $`p^2-2p\,d(p)=P`$. If $`s\ge p^2`$ then $`T>p`$ and $`s>P`$, so both tests fail. Otherwise compare the two sides of the equation for $`Y(T)`$ at the point $`p`$. This gives $`T<p`$ if and only if $`s<P`$, with a tie exactly when $`s=P`$.

## 2. The condition after the insertion, and small cases

For $`k\ge4`$, $`u<k+1/4`$. Indeed at that argument $`Y=(k+1/4)(k+5/4)/5-1>\sqrt{k+5/4}`$, by the value at 4 and comparison of derivatives. For $`k\ge6`$,

```math
U=u^2-u\sqrt{1+u}<(k+1/4)^2-k\sqrt{k+1}
< k^2-2k-11/25 <P.
```

Here $`\sqrt7>2.6`$ and $`p-k<1/(k-1)`$. Also $`L>0`$ for $`k\ge4`$, since $`l/d(l)>4/(5/4)`$.

For small $`k`$ the comparisons follow from these bounds, rounded outward. The program `check_stars.py` checks them with much finer fractions.

| k | L lies between | U lies between | P equals or lies between |
|---|---|---|---|
| 1 | −2 and −1 | 0 and 1 | −4 |
| 2 | 0 and 1 | 1 and 2 | −2 and −1 |
| 3 | 2 and 3 | 3 and 4 | 2 |
| 4 | 6 and 7 | 7.9 and 8 | 7 and 7.4 |
| 5 | 12 and 13 | 13 and 14 | 14 and 15 |

The program also checks that $`U-L<1`$ for $`4\le k<36`$ and that neither $`L`$ nor $`U`$ is an integer for $`1\le k<36`$. With (1) this shows that at most one integer works for each $`k`$. A real size that works for every $`k\ge4`$ is the midpoint of the interval. [window-shape.md](window-shape.md) shows that $`B`$ also works for every $`k\ge4`$, and that the width $`U-L`$ decreases strictly to $`1/2`$.

## 3. Proof of the bounds (1) and (2)

Let $`m\ge6`$ be real, $`k=m^2`$, and $`t=l`$ or $`u`$. Write $`\delta=t-k`$. Then

```math
1<m^3\delta<1+\frac{3}{2m}\le\frac54.                      \tag{3}
```

Indeed $`d(1+Y)\ge1+m`$, while $`t(t+1)<m^4(1+2/m^2)`$. This gives the lower bound by $`\delta t(t+1)=d(1+Y)`$. For the upper bound $`1+Y< m+1+1/m=:A`$ by $`t<k+1/4`$. Hence $`\delta<A/(m^4+m^2-A)<A/m^4`$, as required.

Set $`F(t)=t^2-t\sqrt{1+t}`$ and $`H(t,v)=t\sqrt{tv+v^2}`$. We have

```math
U=F(u),\qquad L=F(l)-J,\qquad J=H(l,d(l))-H(l,1).
```

The elementary bounds $`1+z/2-z^2/8\le\sqrt{1+z}<1+z/2`$ for $`0<z\le1`$ follow by squaring. They give $`0<F(k)-B\le1/(8m)`$. On $`[k,k+1/4]`$,

```math
(8/5)k<F'(t)=2t-\sqrt{1+t}-t/(2\sqrt{1+t})<2k+1/2
```

since $`2\sqrt{k+5/4}<(2/5)k`$. By (3),

```math
\frac{8}{5m}< F(t)-B<\frac{27}{10m}\le0.45
\qquad(t=l,u).                                             \tag{4}
```

For $`1\le v\le d(l)<1.01`$,

```math
H_v(l,v)=\frac{l^{3/2}}{2\sqrt v}\frac{1+2v/l}{\sqrt{1+v/l}},
\qquad .49m^3<H_v(l,v)<\frac{m^3}2(1+4/m^2).
```

For the lower bound the last fraction is at least one. For the upper bound use $`(1+1/(4m^2))^{3/2}<1+1/(2m^2)`$ and $`2v<3`$. Integration and (3) give

```math
.49<J<\tfrac12(1+4/m^2)(1+3/(2m))<\tfrac12+\frac{6}{5m}.
```

Together with (4) these imply (1) with strict inequalities.

For (2), Taylor's theorem at zero gives $`F(k)=B+1/(8m)+O(m^{-3})`$. In the root equation $`Y=m+O(m^{-1})`$ by (3) and either boundary relation. Hence $`m^3\delta=1+1/m+O(m^{-2})`$. Uniformly between $`k`$ and either root, $`F'=2m^2+O(m)`$, and on the integration interval $`H_v=(m^3/2)(1+O(m^{-2}))`$. Thus the increase in $`F`$ is $`2/m+O(m^{-2})`$ and $`J=1/2+1/(2m)+O(m^{-2})`$, proving (2).

## 4. Ties and the other vertices

**Neither bound is an integer.** Suppose one of $`L,U`$ were an integer for some $`k\ge36`$. It is positive by (1). Then the corresponding $`t`$ is an eigenvalue of a symmetric integer adjacency matrix. It is an algebraic integer and every conjugate $`r`$ is real. The identities for $`d`$ and $`Y`$, the squared equation that defines $`l`$ or $`u`$, and the formula for the star size also hold for each conjugate, with all denominators nonzero. Put $`e=r-k`$, $`v=1+e`$, $`z=Y(r)`$. If $`|e|\ge1`$ then $`|v|\le 2|e|`$, and in both cases

```math
|r(r+1)|\le |v/e|(1+|z|)\le 2(1+\sqrt{1+|r|}).
```

For $`l`$ use $`|vz|^2\le |v|^2+|vr|`$. This inequality is impossible for $`|r|\ge4`$, since $`b(b-1)>2(1+\sqrt{1+b})`$ for $`b\ge4`$. For $`|r|<4`$, we have $`k-5<|v|<k+3`$ and $`|z|<3`$. The star size is $`r^2-rz`$ for $`u`$ and $`r^2-rvz`$ for $`l`$. Both then have absolute value at most $`16+12(k+3)`$, smaller than $`B-1/2`$ for $`k\ge36`$ (use $`B>k^2/2`$). Thus every conjugate satisfies $`|r-k|<1`$. The product of these differences would be a nonzero integer of absolute value below one by the monic integral minimal polynomial, a contradiction. For $`k<36`$ the program checks this directly.

**Endpoint 1.** By the last paragraph $`x_1\ne1`$ at integer sizes, so a bottom violation at endpoint 1 needs $`x_1<1`$. Class 2 starts above 1. Leaves stay below their center, and $`x'_3\le x'_1`$, with equality only at $`s=0`$ when $`x_3=(1+Y)/t>x_1=Y/t`$ initially. Class 6 starts above class 4 and finishes tied with it. Thus a loss against class 6 also forces $`x_1>x_4`$ and $`x'_1\le x'_4`$. For $`k\ge4`$ the value $`P`$ either lies above $`U`$ or, at $`k=4`$, strictly between 7 and 8. For $`k\le3`$ it lies below $`L`$. So no integer size with $`L<s<U`$ gives a tie after the insertion.

**Endpoint 0.** This endpoint cannot lose to 2, which starts above it, or to classes 3, 4, 6, which all finish below it. If a leaf initially has $`x_5\le1`$, then $`Y^2\le t^2+1`$, so

```math
T^2-s>t^2-s=t^2Y/(Y^2-1)\ge\sqrt{t^2+1}>2.
```

Indeed $`t>\sqrt3`$ since $`Y(\sqrt3)=1`$ at $`k=1`$, and $`t>k`$ otherwise. Thus $`x'_5=2/(T^2-s)<1`$. This covers every third vertex in Definition 2. It also shows that the top reversals in Table 2 are not at the same time bottom violations at 0.

**The size of the drop.** In every strict bottom example, vertex 1 drops exactly $`k`$ positions. Indeed $`k\ge4`$, $`t<u<k+1/4`$, and $`Y^2>1+t/d>4`$. Class 6 starts above vertex 1 and stays above it, since $`x_6=Y/d>1>x_1`$ before and $`x'_6=x'_4>x'_1`$ after. Class 3 starts below vertex 1 since $`Y^2-1>Y+1`$, and stays below since $`s>0`$. The leaves stay below, and vertices 0 and 2 stay above. Only the $`k`$ vertices of class 4 change sides.

## 5. How often an integer size exists

The argument is standard and is given for completeness. Write $`e(v)=\exp(2\pi i v)`$ in this section. For fixed nonzero integer $`h`$, put $`f(x)=-h(x^{3/2}+\sqrt x/2)`$. For every fixed positive integer $`q`$, let $`g(x)=f(x+q)-f(x)`$. From $`f''(x)=-h(3x^{-1/2}/4-x^{-3/2}/8)`$, $`g'`$ has fixed sign, decreasing magnitude and $`|g'(x)|\asymp_{h,q}x^{-1/2}`$ for $`x\ge2`$. Consequently

```math
\sum_{n=1}^M e(g(n))=O_{h,q}(\sqrt M).
```

Indeed replacing the sum by the integral on $`[1,M+1]`$ costs at most $`2\pi\int |g'|`$ by the fundamental theorem of calculus. Integrate by parts using $`(e(g))'=2\pi i g'e(g)`$. The boundary terms and total variation of $`1/g'`$ on $`[2,M+1]`$ are $`O_{h,q}(\sqrt M)`$.

For fixed $`H`$, the mean of $`e(f(n))`$ over $`1\le n\le M`$ differs by $`O(H/M)`$ from the mean of $`H^{-1}\sum_{j=1}^H e(f(n+j))`$. By Cauchy–Schwarz the squared modulus of the latter mean is at most the mean squared modulus. Expanding it gives limit $`1/H`$, since each off-diagonal average tends to zero by the previous bound. Send $`H`$ to infinity. Thus every nonconstant integer Fourier mode of $`B(n)`$ has mean zero in the limit, as $`hn^2`$ is integral. This implies uniform distribution modulo one. Explicitly, trigonometric polynomials have the right limiting means and approximate continuous periodic functions uniformly by convolution with $`H^{-1}|\sum_{j=1}^H e(jx)|^2`$, a nonnegative kernel of integral one tending uniformly to zero away from integers by the geometric sum formula. Continuous piecewise-linear upper and lower approximations to interval indicators then give the interval frequencies.

By (2) the interval contains an integer whenever the fractional part of $`B`$ lies in $`(\epsilon,1/2-\epsilon)`$ for all sufficiently large $`k`$, and contains none on $`(1/2+\epsilon,1-\epsilon)`$. Letting $`\epsilon`$ decrease to zero proves the density claim.

## 6. What the finite check does

For each $`k\le300`$ and each of $`l,u,p`$, the file `certificates/stars.json` gives an integer $`j`$ such that the number lies between $`k+j/2^{80}`$ and $`k+(j+1)/2^{80}`$. The program `check_stars.py` confirms this in exact fractions. It checks the signs at both ends after clearing denominators, with $`Y>1`$ for $`l`$ and $`u`$ and an exact left endpoint allowed at $`p=2,k=1`$. For a bracket $`[r,u_*]`$ with $`A=d(r)Y(r)`$, $`H=d(u_*)Y(u_*)`$, bounds on $`Y`$ are $`a=A/d(u_*)`$, $`b=H/d(r)`$ by monotonicity and positivity. Since $`v/(v^2-1)`$ decreases for $`v>1`$, bounds for the star size are

```math
r^2-u_*^2 a/(a^2-1),\quad u_*^2-r^2 b/(b^2-1).
```

These bounds confirm the integer parts of $`L`$ and $`U`$ and show that neither is an integer. For $`p`$ use the decreasing function $`(k-1)^2-d^2`$. The small exact entries for $`P`$ follow by substitution in the quadratic. The program lists every integer in the resulting intervals. It compares the list with the paper's Table 2 through a SHA-256 value, so that the table is not copied here.

For the five pairs that turn out to be top reversals (three in Table 2, two more in the authors' notebook), the program also brackets the largest eigenvalue before and after the insertion. Before it, the sign checked is that of $`(t^2-s)(Y^2-1)-t^2Y`$ with $`Y>1`$, which is the sign of $`S-s`$. After it, the sign checked is that of $`(Y-1)(T^2-s)-2T^2`$, evaluated at $`T`$ with $`T^2>s`$. The signs determine the roots by §1. The ratio $`(Y^2-1)/t`$ increases on $`Y>1`$ because $`tY'>Y`$ by the product expression for $`Y+1`$. The test after the insertion, $`T^2-s-2Td(T)>0`$ has a decreasing left side. Testing the ends of the brackets therefore proves the reported orders and roundings. No iteration with a stopping rule is involved.

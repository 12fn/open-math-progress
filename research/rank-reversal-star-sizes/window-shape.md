# How the interval of star sizes changes with k

This page supplements [star-sizes.md](star-sizes.md), called the main proof below. The notation $`L,U,P,B,l,u`$ is from there. The statements concern **integers** $`k\ge1`$. They are about the numbers $`L`$ and $`U`$ themselves, also for $`k\le4`$, where the condition after the insertion cuts the interval down or empties it.

* $`l-k,u-k`$ and the width $`U-L`$ decrease strictly.
* $`U-B`$ increases strictly up to $`k=2`$, then decreases strictly.
* $`L-B`$ increases strictly up to $`k=5`$, then decreases strictly.

In particular the width always exceeds $`1/2`$ by its limit. In fact the simple real size $`B`$ works for **every $`k\ge4`$**. Indeed $`U-B>0`$, since it is positive at 1, then rises to its maximum at 2, then falls and stays above its limit 0. Also $`L-B<0`$, since its maximum, at 5, is negative. At $`k=4`$ one also needs $`B<P`$, and indeed $`B=7<P`$.

## Up to 300

For $`k`$ up to 300 the program `check_stars.py` encloses the values at consecutive $`k`$ in intervals of fractions that do not overlap. Section 6 of the main proof explains the intervals for $`L`$ and $`U`$. Those for $`l-k`$ and $`u-k`$ are given directly, and $`\lfloor\sqrt{k\,2^{160}}\rfloor/2^{80}`$ brackets $`\sqrt k`$ from below with error less than $`2^{-80}`$. The program also checks the signs just used. Below we prove monotonicity for all real $`k\ge256`$, so the two ranges overlap.

## From 256 on

Put $`z=1/\sqrt k`$, so $`0<z\le1/16`$. For $`t=l`$ or $`t=u`$, set

```math
a=(t-k)/z^3,\quad r=1+z^5a,\quad d=1+z^3a.
```

By (3) in the main proof $`1<a<1.1`$. For $`l`$ take $`g=d`$, and for $`u`$ take $`g=1`$. The identity for $`Y+1`$ gives

```math
a=\frac{d(z+w)}{V},\qquad w=\sqrt{r/g+z^2},\quad V=r(r+z^2).
```

Both are differentiable in $`z`$ by implicit differentiation of the original equations for $`l,u`$, whose left sides minus right sides have strictly positive $`t`$-derivative.

We record bounds with slack to make the numerical constants reproducible by hand. To bound $`a'`$, substitute a trial derivative $`v\in[-2,2]`$ for $`a'`$ on the right. Then

```math
1\le r<1.000002,\quad 1\le d<1.0003,\quad
0\le r'=z^4(5a+zv)<.0001,\quad
0\le d'=z^2(3a+zv)<.014.
```

Thus $`.999<w<1.003`$, and $`2ww'=r'/g-rg'/g^2+2z`$ gives $`-.008<w'<.064`$. Also $`1\le V<1.005`$, $`0\le V'<.126`$. Therefore

```math
.84<\frac{d'(z+w)+d(1+w')-aV'}{V}<1.09.
```

For example the numerator lies between $`.992-1.1\cdot .126`$ and $`.014(1/16+1.003)+1.0003\cdot1.064`$. This expression is affine in the trial derivative. Subtracting $`v`$ gives opposite signs at $`-2,2`$, so its unique fixed point, the actual $`a'`$, satisfies the same bounds. Hence the distances $`t-k=z^3a`$ increase in $`z`$.

In both cases write $`E=F(t)-B`$ using the $`F`$ in the main proof. With $`b=\sqrt{r+z^2}`$, $`c=\sqrt{1+z^2}`$, rationalization gives

```math
E=2az+a^2z^6+\frac{z}{2(1+c)^2}-az^2Q,\qquad Q=b+1/(b+c).
```

Indeed $`rb-c=(r-1)Q`$. Now $`1\le b,c<1.003`$, $`0\le b',c'<.064`$, so $`0<Q<1.51,\ |Q'|<.1`$. In particular

```math
0<(a^2z^6)'<.001,\quad 0<(az^2Q)'<.22.
```

For the latter, $`Q\ge1`$ makes $`2Q+zQ'>0`$, and the upper bound is at most
$`(1.09/256+2.2/16)1.51+.11/256<.22`$.
The common term $`z/(2(1+c)^2)`$ has positive derivative since $`1+c>2zc'`$. Consequently $`E'>1.78`$ and

```math
E'_u-E'_l>-.26
```

using $`a_u>a_l`$, $`2z(a'_u-a'_l)>-.25/8`$, and cancellation of the common term.

For $`l`$, rationalizing the quantity $`J`$ of the main proof gives

```math
J=\frac{arM}{N},\qquad M=r+z^2(d+1),\qquad
N=\sqrt{rd+z^2d^2}+b .
```

Here $`1\le M<1.009`$, $`0\le M'<.26`$, $`2\le N<2.01`$, $`0\le N'<.14`$. For the last bound use

```math
N'\le (r'd+rd'+2zd^2+2z^2dd')/2+.064.
```

It follows that $`.37<J'<.71`$, using

```math
J'\ge .84/2.01-1.1(1.000002)(1.009)(.14)/4,\qquad
J'\le (1.09(1.000002)(1.009)+1.1(.0001)(1.009)+1.1(1.000002)(.26))/2 .
```

Thus $`E_u,E_l-J,E_u-E_l+J`$ all have positive derivative in $`z`$, which proves the claims, since $`z`$ decreases with $`k`$.

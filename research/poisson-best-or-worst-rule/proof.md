# Exact thresholds in the Poisson best-or-worst problem

## 1. The payoff and the claim

Write $x=\lambda>0$. A cutoff $`r\in\{0,1,\ldots\}`$ skips $r$ observations, then takes the first new relative maximum or minimum. This is the convention of Theorem 3 in Bayón, Fortuny, Grau, Oller-Marcén and Ruiz, [J. Comb. Optim. 38 (2019), 86–110](https://doi.org/10.1007/s10878-018-0367-6). We optimize the cutoff payoff defining $M$, over all nonnegative integers. Their Theorem 3 supplies the broader stopping-rule context.

The [printed p. 109](https://www.unioviedo.es/grau/ARTICULOS%20PUBLICADOS/articulo62.pdf#page=24), following a qualification about the extent of numerical checking, says

> $\lfloor\lambda/2-1\rfloor$ coincides with the exact value of $M(\lambda)$ for every integer value of $\lambda>1$.

The following display is also in [arXiv:1809.06390v2, p. 20](https://arxiv.org/pdf/1809.06390#page=20).

> **Conjecture 1** $M(\lambda)\approx M^\star(\lambda)\approx\lambda/2-1.$

The first assertion is false. We give a precise replacement for both statements.

Put $p_j=e^{-x}x^j/j!$ and $b_j=p_j/[j(j-1)]$ for $j\ge2$. By Proposition 2 and especially the two displays in [§5, p. 102](https://www.unioviedo.es/grau/ARTICULOS%20PUBLICADOS/articulo62.pdf#page=17) ([preprint, p. 15](https://arxiv.org/pdf/1809.06390#page=15)),

```math
F_r=2r\sum_{j\ge r+1}(j-r)b_j\quad(r\ge1),\qquad
F_0=p_1+p_2+\sum_{j\ge3}2p_j/j=F_1+p_1 .
```

We use the explicit infinite sum on the right of the paper's positive-cutoff display. The intermediate sum has a stray upper index $n$. Cutoff zero wins with one arrival. Cutoff one cannot. Both win with probability $2/j$ conditional on $j\ge2$, and both fail with zero arrivals. Thus $1$ is strictly dominated. Already at $x=4$ the printed answer $1$ loses to $0$ by $4e^{-4}$. This conclusion uses only the paper's own formulas. The remark after Proposition 5 in the paper takes $1/k$ for the success probability of accepting the first of $k\ge2$ candidates, which conflicts with the value $2/k$ in its Proposition 2 and §5. We use $2/k$. There is no need to extend its proportionality with the Postdoc payoff to small cutoffs.

## 2. Exact real and integer theorems

Use the ordered list $0,2,3,\ldots$. Write $a_2=0$ and $a_l=l-1$ for $l\ge3$. Define

```math
D_l(x)=(F_l-F_{a_l})/2
=\sum_{j\ge l}(j+1-2l)b_j-\mathbf1_{l=2}p_1/2 .\qquad\text{(1)}
```

Indeed subtraction for $l$ and $l-1$ gives the displayed coefficients, including $1-l$ at $j=l$. The singleton adjustment then gives (1).

**Theorem.** Each $D_l$, $l\ge2$, has exactly one positive zero $\tau_l$. Write $u_l=2l$ for $2\le l\le7$ and $u_l=2l+1$ for $l\ge8$. Then
```math
u_l<\tau_l<u_l+1 .
```
All maximizers, with both included at equality, are given by
```math
0\in\mathcal M(x)\ \Longleftrightarrow\ 0<x\le\tau_2,\qquad
r\in\mathcal M(x)\ \Longleftrightarrow\ \tau_r\le x\le\tau_{r+1}\quad(r\ge2),
```
where $\mathcal M(x)=\arg\max_{r\ge0} F_r$ over integers. The only ties occur at the $\tau_l$ and are exactly $`\{a_l,l\}`$.

In particular for **every positive integer** $m$ there is a unique answer,
```math
M(m)=
\begin{cases}
0&1\le m\le4,\\
\lfloor(m-1)/2\rfloor&5\le m\le15,\\
\lfloor m/2\rfloor-1&m\ge16 .
\end{cases}\qquad\text{(2)}
```
At mean zero, if included, all cutoffs tie at zero success.

**Single crossing.** The series are continuous for $x>0$ by absolute locally uniform convergence, by comparison on a bounded interval with a constant times the exponential series. In $e^xD_l(x)/x^{2l-1}$ all negative terms have strictly negative powers and all positive terms strictly positive powers. The term at $2l-1$ vanishes. Hence the expression increases strictly, with no cancellation in its increments. It suffices to establish opposite signs at the two indicated endpoints. The strips then order the roots strictly and force divergence. For fixed $x$, (1) gives successive strict increases for all edges with $`\tau_l<x`$, possibly one equality, then strict decreases. This proves the maximizer statement. Counting the strips passed gives (2). The exceptional pairs for the printed rule are therefore
```math
(4,0),\ (5,2),\ (7,3),\ (9,4),\ (11,5),\ (13,6),\ (15,7).
```

## 3. Endpoint signs for the infinite range

For $l\ge3$ let $B_l=\sum_{j\ge l}b_j$. The identity
$x b_{j-1}=j^2b_j/(j-2)=(j+2+4/(j-2))b_j$ gives
```math
D_l(x)=(x-2l-1)B_l+(l+2)b_l-4\sum_{j>l}\frac{b_j}{j-2}.\qquad\text{(3)}
```
This follows by shifting $xB_l$ one place and keeping the boundary term. At $x=2l+2$ we get strict positivity for $l\ge5$, since $4/(j-2)\le1$ in that sum. At $x=2l+1$ the main term vanishes. To prove negativity we compare the one summand at $2l$ with the boundary.

Set $H_l=(2l)^l l!/(2l)!$. We will use
```math
H_l>4l^2\quad(l\ge28),\qquad H_l>10l^3\quad(l\ge50).\qquad\text{(4)}
```
The bases are direct integer comparisons in `check.py`. To propagate either one,
```math
\frac{H_{l+1}}{H_l}
=\left(1+\frac1l\right)^l\frac{l+1}{2l+1}
>\frac12\left(2+\frac{l-1}{2l}\right)>\frac65
> (29/28)^3
```
for $l\ge28$, by the binomial theorem. For $x\ge2l$ and $l\ge28$,
```math
b_{2l}/b_l\ \ge\ H_l\,\frac{l-1}{2(2l-1)}> H_l/5 .
```
In particular at $x=2l+1$ this ratio exceeds $(l+2)(2l-2)/4$, since $4l^2/5>(l+2)(2l-2)/4$. This proves the required negative sign in (3) from $l=28$ onwards.

## 4. Exact finite certificate

Each row $l,a$ of `switches.txt` certifies
```math
a/Q<\tau_l<(a+1)/Q,\qquad Q=10^{32} .
```
The rows cover $2\le l\le203$, overlapping (4). For example the first switch is in $(4.83237962,4.83237963)$ and the switches into 7 and 8 lie respectively in $(14.99376280,14.99376281)$ and $(17.03544729,17.03544730)$.

Here is the full checking argument. At $x=A/Q$ let $g_k$ be the conditional success probability for cutoff $l$ minus that for $a_l$, given $k$ arrivals. Evaluate each directly by §1, using zero when the cutoff is at least $k$. The probabilities are in $[0,1]$ (for positive cutoffs use $2r(k-r)\le k^2/2\le k(k-1)$ when $k\ge2$). Take $N=\max(300,4l+200)$ and $C=\mathrm{lcm}(1,\ldots,1050)$. For $k\le N$, $Cg_k$ is integral since $k,k-1$ are coprime. Starting at $T_0=0$ compute
```math
T_k=kQ T_{k-1}+A^k(Cg_k).
```
Then $T_N=C N!Q^N\sum_{k=1}^N g_k x^k/k!$. The absolute omitted sum in those units is at most
```math
\frac{C A^{N+1}(N+2)}{(N+1)((N+2)Q-A)}
```
by the first omitted mass and ratio $`x/(N+2)<1`$. The positive factor $e^{-x}$ is suppressed. The checker requires $-T_N$ at $A=a$ and $T_N$ at $A=a+1$ to exceed this bound strictly by cross multiplication. It also checks each cell is contained in the claimed strip, the ordering comparisons used below, and the result for means 1 through 408 (the next switch is above 409). Thus every finite sign needed for the theorem is certified. The standalone checker uses no search code or floating-point values. The Lean proof independently checks coarser endpoints through 27 with a different recurrence, described in its faithfulness note.


## 5. Sharp switch delays

Put $z_l=2l+1$ and $d_l=\tau_l-z_l$. Then
```math
d_2>d_3<d_4<\cdots<d_{15}>d_{16}>d_{17}>\cdots\to0 .
```
The minimum is $d_3$ and the maximum $d_{15}$, with
```math
-0.40408921<d_3<-0.40408920,\qquad
0.11446385<d_{15}<0.11446386 .
```
The comparisons through $d_{50}$ and both enclosures follow from §4. In particular $`d_2<0`$ and $d_l>0$ from 8 onward. By (3) at the root, $`d_l<4/(l-1)`$ for $l\ge3$, proving the limit.

For the remaining comparisons take $l\ge50$ and $x=\tau_l$. Give $J\ge l$ probabilities $b_j(x)/B_l(x)$ and set $q=\Pr(J=l)$. From (1), $\mathbb E J=2l-1$. Equations (3) and (4) give
```math
d_l=\mathbb E\frac4{J-2}-(l+2+4/(l-2))q,\qquad
q<1/(2l^3).
```
At $x+2$ let $J'$ have the corresponding law starting at $l+1$. Compare $J'-1$ to $J$. The ratio of their masses at $j$ has ratio of successive values
```math
(1+2/x)\frac{j(j+1)^2}{(j-1)(j+2)^2}
>\frac{j(j+1)}{(j-1)(j+2)}>1,
```
using $`x<2l+2\le2j+2`$. The increasing mass ratio has mean one under the old law. Its covariance with a decreasing function is nonpositive, as seen by averaging the product of differences over two independent copies. Thus $\mathbb E[4/(J'-2)]\le\mathbb E[4/(J-1)]$. Consequently
```math
d_l-\mathbb E\frac4{J'-2}
\ge\mathbb E\frac4{(J-2)(J-1)}-(l+3)q
>\frac1{l^2}-\frac{l+3}{2l^3}>0 .
```
Here $4/((J-2)(J-1))>4/J^2$ and Jensen gives the bound with $\mathbb E J=2l-1$. At $x+2$ the first coefficient in (3) for $l+1$ is $d_l$, so that difference is positive. Hence $`\tau_{l+1}<x+2`$ as required.

For rounding $x/2-1$ to the nearest integer, the usual switch into $l$ is at $z_l$. On $`0<x<1`$ even the unconstrained nearest integer is negative. On $`1<x<3`$ it is 0 and on $`3<x<5`$ it is 1. At $1,3,5$ the neighboring integers tie for nearest. For $x>5$, the only open intervals of discrepancy occur between $z_l$ and $\tau_l$ for $l\ge3$, with the true switch earlier for $3\le l\le7$ and later for every $l\ge8$. Here and below an endpoint allows the respective tie. In particular on the region $x\ge16$ the sharp uniform absolute error of the unrounded estimate is $(1+d_{15})/2$. Indeed the error $M-(x/2-1)$ decreases with slope $-1/2$ between switches. Just before and after switch $l\ge3$ its limiting values are $-(1+d_l)/2$ and $(1-d_l)/2$. The error at 16 is zero. Over all $x>0$ the sharp absolute error is $\tau_2/2-1$, attained with cutoff zero at $\tau_2$, since before it the error is $1-x/2$, the error with cutoff two at that switch is $3-\tau_2/2\in(1/2,1)$, and subsequent switch errors have magnitude below one.

## 6. Rounding the quadratic surrogate

Theorem 7 in the paper maximizes the *untruncated* quadratic in the real variable $r$,
```math
f^\star(r,x)=2r(A-rB),\quad A=\sum_{j\ge2}j b_j,\quad B=B_2,\qquad
2M^\star(x)=R(x)=A/B .
```
Thus the switch for nearest-integer rounding of $M^\star$ into $l\ge2$ solves $R(s_l)=2l-1$. The law with mass $b_j/B$ has mean $R$ and
$R'(x)=\mathrm{Var}(J)/x>0$ by differentiation (the power series after removing $e^{-x}$ are entire). Also $R(0+)=2$ by the leading term and $R\to\infty$, since the mass up to any fixed index is dominated by the next power as $x\to\infty$. These switches exist uniquely.

At $s_2$, (1) gives $`D_2=-p_1/2<0`$, so $`s_2<\tau_2`$. For $l\ge3$ the removed terms in (1) are strictly negative, giving $`\tau_l<s_l`$. More precisely,
```math
\tau_l<s_l<2l+2<\tau_{l+1},\qquad s_l>2l+1\quad(l\ge3).
```
To see the bounds on $s_l$, shifting as in (3) but starting at 2 yields
```math
(R-x+2)B=4b_2-4\sum_{j\ge3} b_j/(j-2).
```
For $x\ge7$ the $j=3,4$ terms alone in the sum exceed $b_2$ since their ratio to $b_2$ is $x/9+x^2/144$. This proves the odd-endpoint bound. For the even endpoint we need $(R-x+3)B>0$. Its shifted expression is
```math
5b_2-3b_3-b_4-b_5/3+\sum_{j\ge7}(1-4/(j-2))b_j .
```
At 18, $b_8>9b_3+3b_4+b_5$, so this works throughout $x\ge18$ by comparing powers. For $x=8,10,12,14,16$, already $\sum_{j=2}^{40}(j-x+3)b_j>0$ and the remaining terms are positive. All these finite inequalities are in `check.py`, using common positive integer denominators after dropping $e^{-x}$.

Thus for $`x<\tau_2`$ the rounded surrogate (at least 1) always misses the true cutoff 0. From $\tau_2$ onwards the rounded surrogate and true sets of answers are disjoint exactly on the open intervals $(\tau_l,s_l)$ for $l\ge3$. There the surrogate lags by one. At endpoints use the exact tie sets. This describes the failure of nearest-integer rounding even at arbitrarily large real means.

At an integer $m\ge7$, the bounds $`2l+1<s_l<2l+2`$ for $l\ge3$ show that the nearest integer to $M^\star(m)$ is unique and equals $\lfloor m/2\rfloor-1$. By (2) this is the optimum at $8,10,12,14$ and every $m\ge16$, and not at $7,9,11,13,15$. For $m\le6$, $`4<s_2<5`$ gives the value 1 for $m\le4$ and 2 for $m=5,6$.

## 7. All algebraic orders and the exponentially small rounding window

As $x\to\infty$ the following are asymptotic series to every fixed order,
```math
A\sim\sum_{n\ge0}\frac{(n+1)!}{x^{n+1}},\qquad
B\sim\sum_{n\ge1}\frac{n\,n!}{x^{n+1}} .
```
Indeed $A$ and $A-B$ have integral representations
```math
\int_0^1 t^{-a}e^{-x}(e^{xt}-1-xt)\,dt,\qquad a=2,\ 1
```
respectively, by termwise integration of nonnegative terms. Below $1/2$ the integrand is bounded by $x^2 e^{-x/2}/2$ using the exponential remainder. Above $1/2$ the subtractions cost $O((1+x)e^{-x})$. Expand $(1-u)^{-a}$ at $u=1-t=0$ through degree $N$, with remainder bounded by $C_N u^{N+1}$ on $[0,1/2]$. Integrating against $e^{-xu}$ gives $n!/x^{n+1}$ for each monomial up to exponentially small errors from extending to infinity, and remainder $O_N(x^{-N-2})$. Subtraction yields $B$.

Division gives $R\sim x\sum_{n\ge0}c_n x^{-n}$, where
```math
c_n=(n+1)!-\sum_{i=1}^n(i+1)(i+1)!\,c_{n-i}.
```
In particular
```math
2M^\star=R=x-2-4/x-20/x^2-136/x^3+O(x^{-4}).
```
Also $R'=1+O(x^{-1})$. To justify this without differentiating a remainder, $\mathbb E[J^2]=(1-p_0-p_1+A)/B$ for the full law, by $j^2/[j(j-1)]=1+1/(j-1)$. The displayed expansions give $\mathbb E[J^2]=x^2-3x+O(1)$ and $R^2=x^2-4x+O(1)$, proving the assertion by the variance formula.

**Window width.** At $x=\tau_l$, $l\ge3$, (1) gives
```math
R(s_l)-R(x)=\frac{\sum_{j=2}^{l-1}(2l-1-j)b_j(x)}{B(x)}.
```
The numerator is asymptotic to $l b_l(x)$. In detail, write $h=l-j\ge1$. For each fixed $h$ the ratio $b_{l-h}/b_l$ tends to $2^{-h}$ since $x=2l+1+o(1)$. Uniformly for $3\le j\le l$, $b_{j-1}/b_j=(j+2+4/(j-2))/x\le(l+6)/x\le3/4$ for sufficiently large $l$. After dividing by $l b_l$ the terms are bounded by $2(3/4)^h$, extending by zero outside the range. Dominated convergence gives the sum $\sum_{h\ge1}2^{-h}=1$. Since $B(x)\sim x^{-2}$ and $R'\to1$, the mean value theorem and Stirling's formula now give
```math
s_l-\tau_l\sim 4l\,p_l(\tau_l)
\sim \frac{4}{\sqrt{2\pi e}}\sqrt l\,(2/e)^l .
```
In the last step $e^{-\tau_l}=e^{-2l-1+o(1)}$ and $(\tau_l/(2l))^l\to e^{1/2}$.

In particular $s_l$ and $\tau_l$ have the same expansion to every algebraic order. With $z=2l+1$ it begins
```math
\tau_l=z+\frac4z+\frac{20}{z^2}+\frac{120}{z^3}+O(z^{-4}).
```
Indeed substituting the right side in $R$ gives $z-2+O(z^{-4})$ (the coefficient at order three uses $136-4^2$). At each subsequent order $z^{-k}$ the new coefficient enters the residual with multiplier one from the leading term of $R$. Cancel it and apply the mean value theorem with $R'$ bounded below by $1/2$ eventually. This proves the recursion to arbitrary order with controlled remainder.

## 8. What the approximation can mean

The paper's proof of Theorem 7(iii) establishes a vanishing additive error for its real surrogate. Its Lemma 7 proof in the uniform section also uses a vanishing distance to motivate the same symbol. Conjecture 1 gives no tolerance or explicit rounding operation. For any choice at ties, $M^\star-(x/2-1)\to0$ and the three quantities are asymptotically equivalent in ratio. For **both** $M-(x/2-1)$ and $M-M^\star$ the set of real subsequential limits as $x\to\infty$ is exactly $[-1/2,1/2]$. This follows from the one-sided errors in §5, the linear variation between switches, and $d_l\to0$. Approaching each endpoint from within its interval avoids any tie convention. Restricted to integer means the limit set is $`\{-1/2,0\}`$ by (2). Thus the vanishing-additive-error reading for $M$ is false. Nearest-integer rounding of either estimate is also not an eventual exact rule on the reals, by Sections 5–7.


## 9. Explicit high-precision bound and shape of the switch spacings

The all-orders result can be made effective. Define
```math
P(z)=4/z+20/z^2+120/z^3+872/z^4+7536/z^5.
```
For $l\ge200$ and $z=2l+1$ we have
```math
|d_l-P(z)|<200000/z^6.\qquad\text{(5)}
```
This leads to a further exact shape theorem. Let $K_l=d_{l-1}-2d_l+d_{l+1}$ for $l\ge3$, the change in consecutive switch spacings. Then

* $K_3>0$, $`K_l<0`$ for $4\le l\le21$, and $K_l>0$ for $l\ge22$.
* $K_3>K_4$, followed by strict increase from $K_4$ to $K_{27}$ and strict decrease from $K_{27}$ to zero.

**Proof of (5).** At $x=z+P(z)\pm200000/z^6$ we have $`z<x<z+1`$, by bounding the fixed positive powers of $1/z$ at $z\ge400$. Put
```math
T_z(x)=\sum_{n=0}^9 (n+1-(z-2)n)n!\,x^{9-n}.
```
We claim
```math
|x^{10}D_l(x)-T_z(x)|<10^9 .
```

First approximate $A$ and $B$ by the sums in §7 through $n=9$. For either integral the weight, after setting $u=1-t$, is $(1-u)^{-2}$ or $u(1-u)^{-2}$. On $u\le1/2$ the Taylor remainder is bounded by $24u^{10}$ because $\sum_{k\ge0}(11+k)2^{-k}=24$. The integral error from this part is at most $24\cdot10!/x^{11}$. The polynomial tail on $u\ge1/2$ is bounded by
$e^{-x/4}\sum_{n=0}^9(n+1)!(2/x)^{n+1}\le e^{-x/4}$, by bounding half the exponential and integrating the other half. The original $`t<1/2`$ part costs at most $x^2 e^{-x/2}/4$, and the subtractions for $t\ge1/2$ at most $2(1+x)e^{-x}$. Together these last two costs are below $e^{-x/4}$ for $x\ge400$ (use $`x^2e^{-x/4}<1`$ there). Since $`2x^{11}e^{-x/4}<1`$ there too, the absolute error for each sum is below $10^8/x^{11}$. This bounds the error in $x^{10}(A-(z-2)B)$ by $10^8$, since $`z-1<x`$.

Truncation to $j\ge l$ costs at most $`x^{11}\Pr(X<l)`$ in the same units. For a Poisson variable $X$ of mean $x$, Markov's inequality applied to $2^{-X}$ gives
```math
\Pr(X<l)\le 2^l e^{-x/2}<e^{-3x/20}
```
since $`l<x/2`$ and $`\log 2<7/10`$. Now $`x^{11}e^{-3x/20}<10^6`$ for $x\ge400$. Both bounds with $x^{11}$ decrease on this interval, and the checker verifies them at 400 using $e>8/3$. The cubic exponential partial sum at $7/10$ exceeds 2. This proves the claimed bound.

The file `enclosure.txt` gives the five coefficients of $P$ in order followed by the error constant. Here is an integer certificate for the remaining polynomial comparison, with no analytic interpolation assumption. For $\epsilon=\pm1$ set $q=z^6$, $`p=q(z+P(z))+\epsilon\,200000`$. The integer polynomial
```math
W_\epsilon(z)=\epsilon\sum_{n=0}^9 (n+1-(z-2)n)n!\,p^{9-n}q^n-10^9q^9
```
has degree at most 63. The checker evaluates it at 400 through 463. Successive forward differences at 400 of orders 0 through 63 are all nonnegative, with strictly positive constant term. For an integer $s\ge0$,
$W_\epsilon(400+s)=\sum_{k=0}^{63}\binom{s}{k}\Delta^k W_\epsilon(400)$, by expanding the shift $(1+\Delta)^s$ (higher differences vanish). Thus $\epsilon T_z(p/q)>10^9$ for every integer $z\ge400$. The two opposite signs of $D_l$ give (5).

**Proof of the shape theorem.** Write $\Delta$ for the unit forward difference in $l$. For $m=2,3$ the $m$-fold fundamental theorem of calculus expresses $\Delta^m P(2l+1)$ as the integral of $P^{(m)}(z+t_1+\cdots+t_m)$ over $[0,2]^m$. Every term has sign $(-1)^m$. The leading term alone has integral of absolute value at least $2^m 4m!/(z+2m)^{m+1}$. The error from (5) is at most $2^m 200000/z^6$. The former is strictly larger since $z/(z+2m)>9/10$ and $`4m!\,400^{5-m}(9/10)^{m+1}>200000`$ for both orders. Thus $K_l>0$ and $`K_{l+1}<K_l`$ for $l\ge201$. Its limit follows from $d_l\to0$. For the remaining indices the checker takes differences of the left endpoints of the cells in §4. In units of $1/Q$ the strict error bounds are 2 for the second difference and 4 for the third, the sums of the positive binomial coefficients. These checks overlap the analytic range.

## 10. A detail on the one-term bound

The strength of the single $2l$ summand in §3 at $x=2l+1$, relative to the boundary term, is
```math
T_l^*=\frac{(2l+1)^l l!}{(2l)!(2l-1)(l+2)} .
```
It increases strictly from $l=8$ onward. Indeed its ratio at $l+1$ to that at $l$ is
```math
\left(1+\frac{2}{2l+1}\right)^l
\frac{1-4/(2l+1)^2}{2}\frac{l+2}{l+3}
\ge \left(1+\frac{16}{17}+\frac{112}{289}\right)
\frac{1-4/289}{2}\frac{10}{11}>1,
```
by the binomial theorem and monotonicity of $l/(2l+1)$ and $(l-1)/(2l+1)$. Direct factorial comparisons give $`T_{22}^*<1<T_{23}^*`$. Thus this particular one-term argument for the negative sign already works from 23. The proof and formalization above use 28 for convenience.


## Appendix. Connection to optimal stopping

Threshold optimality is Theorem 3 of Bayón et al. Their proof uses $1/k$ for accepting the first of $k\ge2$ candidates, where the value is $2/k$, so we do not rely on it at the first step. Here is a direct verification in the random-order, relative-rank model, with no arrival-time or advance last-arrival information. It also explains why the exceptional first step does not upset the argument.

Conditional on a horizon $k$, the relative ranks at steps $1,\ldots,k$ are independent uniforms on their respective rank sets. Insertion in rank order is a bijection from rank sequences to permutations. A history up to step $j$ thus changes the horizon distribution only by conditioning on $k\ge j$. Given either relative extreme at $j\ge2$, success on taking it has probability $j/k$ because the set of the first $j$ absolute ranks is a uniform subset independent of their relative order. Taking a nonextreme cannot win.

For clarity, the fixed-horizon payoff for $`1\le r<k`$ follows as well. With $r=1$ the second observation is always taken. With $r\ge2$ the probability of reaching step $j>r$ without taking an extreme is $r(r-1)/[(j-1)(j-2)]$ by multiplying the intervening factors $1-2/i$. Multiply by $(2/j)(j/k)$ and sum over $`r<j\le k`$ by telescoping to get $2r(k-r)/[k(k-1)]$.

Put $A_j=\sum_{k\ge j}p_k j/k$ for $j\ge2$. Use unnormalized continuation values, multiplying probabilities at step $j$ by $\Pr(X\ge j)$. The value from waiting for the first extreme starting at $j$ satisfies
```math
F_{j-1}=F_j+(2/j)(A_j-F_j).
```
The optimal recursion has map $v\mapsto v+(2/j)\max(0,A_j-v)$. This map is 1-Lipschitz. Any solution decaying to zero agrees with the true values by iteration to a distant terminal step, since the true values are bounded by the horizon tail. The recursion follows by conditioning on the rank and taking the better action, or first using a finite terminal step and letting its tail probability tend to zero.

On cutoffs $1,2,3,\ldots$ the sequence $F_r$ increases weakly to a maximum at some $w$ then decreases weakly. Indeed this has been proved from 2 onward, and if $`F_2<F_1`$ then $`F_2<F_0`$ forces all later edges to decrease. For $j>w$, $A_j\ge F_j$, so $F_{j-1}$ solves the optimal recursion there and tends to zero. For $2\le j\le w$, $A_j\le F_j\le F_w$, so keeping the continuation value constant at $F_w$ solves the recursion there. The best value after rejecting the first is therefore $F_w$. At the first observation compare this with $F_0$ in the same unnormalized units. Since $`F_1<F_0`$, this is exactly the optimization solved in §2.


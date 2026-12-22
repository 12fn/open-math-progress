# Distinct equilibria of the pseudo-Newtonian planar circular restricted three-body problem

**Result.** Away from three curves in the parameter plane, which have measure zero, the count is odd and lies between 1 and 13. This proves what the authors reported as strong numerical evidence. The exceptions are boundary values, where two equilibria merge, and the paper does not discuss the count there.

In detail, for unequal masses the count is even exactly on three curves where two collinear equilibria merge. Each curve is the maximum of a one-variable rational function. It is an algebraic curve, not a closed formula. The totals on them are exactly $2,6,8,10,12$. The sharp maximum over the whole parameter rectangle is **13**. At mass ratio parameter $\mu=1/4$ there is a unique value of $\epsilon$ in $(0.77487606,0.77487608)$ with exactly two distinct equilibria. One lies between the primaries. The other is the merger of two equilibria to the right. A total of five also occurs for $\epsilon>0$, on part of one further curve (§8).

All arguments below are hand proofs except the indicated citations and exact rational computations. The polynomial and sign checks are reproducible with [certificate.py](certificate.py), which prints the coefficients or bounds in [certificate.out](certificate.out). No floating-point search is used in the proof. No part is Lean-checked.

## 1. Source, scope and equations 〔citation and differentiation〕

H. I. Alrebdi, K. E. Papadakis, F. L. Dubeibe and E. E. Zotos, [*Equilibrium Points and Networks of Periodic Orbits in the Pseudo-Newtonian Planar Circular Restricted Three-body Problem*](https://doi.org/10.3847/1538-3881/ac31af), AJ **163**, 75 (2022), [§6, conclusion 1, p. 18](https://iopscience.iop.org/article/10.3847/1538-3881/ac31af/pdf#page=18).

> We have strong numerical evidence that the total number of the points of equilibrium of the system is always odd, varying from 1 to 13.

The authors explicitly call this **strong numerical evidence**. [§4.1, pp. 9–10](https://iopscience.iop.org/article/10.3847/1538-3881/ac31af/pdf#page=10) explains the role of reflection and the numerical inference about the axis. We count distinct positions with zero velocity and acceleration, including degenerate ones once. Figure 3, p. 3 identifies points by intersections of the two zero contours. The paper describes regions with smooth boundaries (§4.1, p. 10) and does not say how a boundary value is to be counted. We count distinct positions there.

Write $m=\mu\in(0,1/2]$, $a=1-m$, $q=3\epsilon/2\in[0,3/2]$. The mass-position pairs $(M,X)$ are $(a,-m),(m,a)$, as fixed by unit total mass, unit separation and barycenter zero. Exclude the two singular positions. With $r^2=(x-X)^2+y^2$, the effective potential in [(10), p. 4](https://iopscience.iop.org/article/10.3847/1538-3881/ac31af/pdf#page=4) is
```math
V^*=\tfrac12(x^2+y^2)+\sum_{M,X}\left(\frac M r-\frac{\epsilon M^3}{2r^3}\right).
```
Equations (11)–(14), pp. 4–5 give the equilibrium equations
```math
x-\sum w_M(x-X)=0,\qquad y(1-\sum w_M)=0,\qquad
w_M=\frac{M}{r^3}\left(1-\frac{q M^2}{r^2}\right).
```

## 2. Exact two-point certificate 〔hand proof and exact computation〕

For $y\ne0$, $\sum w_M=1$ and $\sum Xw_M=0$ force $w_a=a,w_m=m$. Equivalently the distance to each mass obeys
```math
h(r)=qM^2,\qquad h(r)=r^2(1-r^3).
```
Its maximum for positive $r$ is $H=3c^2/5$ at $c=(2/5)^{1/3}$ by differentiation. Throughout the bracket in the result, $qa^2>3/5>H$ at $m=1/4$. Hence all equilibria are collinear.

Define $B(u)=1-(1+u)^{-2}$. Outside a primary of mass $d$, at distance $u>0$ on the side away from the other body, the outward force is
```math
F_d(u)=u+(1-d)B(u)-d/u^2+q[d^3/u^4+(1-d)^3/(1+u)^4].
```
Indeed on the right $x=a+u$, and on the left reflect the horizontal equation and exchange masses. Write $P_d(u)=u^4(1+u)^4 F_d(u)$. For the right side take $d=m=1/4$ and define the **exact parameter** $`\epsilon_*`$ by
```math
\min_{u\ge0}P_{1/4}(u)=0,\qquad 0.77487606<\epsilon_*<0.77487608 .
```
Use the polynomial extension at zero. Equivalently solve $P=P'=0$ with $u>0$ in that bracket, or use $`\epsilon_*=2R(1/4)/3`$ in §3.

**Exact computation.** Take $b=36160559/10^8$. At the lower endpoint $`P(b)<-85/10^{11}`$. At the upper endpoint all ten coefficients of each of
```math
(1+z)^9 P\big(bz/(1+z)\big),\qquad P(b+z)
```
are strictly positive. For $P=\sum c_j u^j$ the coefficients of degree $i$ are respectively
$\sum_{j\le i}c_j b^j\binom{9-j}{i-j}$ and $\sum_{j\ge i}c_j b^{j-i}\binom ji$. These tests cover $[0,b)$ and $[b,\infty)$.

**Hand proof.** The minimum is continuous since the leading coefficient is 1, lower coefficients are uniformly bounded and one compact interval suffices. It increases strictly since $\partial_\epsilon P\ge3m^3/2$. This proves existence and uniqueness. The minimizer is positive since $P(0)=qm^3>0$. It is a double root and the sole positive root by the exterior count in §4. The left side has no root since its threshold is below $2/3$ in **q** units (§5). Between the primaries there is exactly one root by §4 and §5. Alternatively the interior coefficients in §4 have signs $++++++++--$ by substitution at both endpoints and affinity. This completes the certificate. The rational endpoints themselves give three and one positions, respectively.

**Isolating the position (exact computation and hand proof).** Let $n=d/u^2-u-(1-d)B(u)$ and $D=d^3/u^4+(1-d)^3/(1+u)^4$ with $d=1/4$. At $u=0.3616055903$ and $0.3616055904$ respectively, $n>1$ and $n'D-nD'$ is first above $3/10^9$ and then below $-3/10^9$. Since $n$ decreases, $n/D$ stays positive between these endpoints. There is a stationary point $`u_*`$ inside. Any positive stationary value would give a multiple root at $q=n/D$ and hence must be the unique maximum by §4. Thus the merged position is $`(3/4+u_*,0)`$ and the exact parameter is $`2n(u_*)/(3D(u_*))`$.

## 3. Explicit count for any parameter 〔hand proof in §§4–7〕

At $q=0$ there are five positions. For $q>0$ use the following curves, in $q$ units. In the paper's coordinates each ordinate must be multiplied by $2/3$.

```math
E_d(u)=\frac{d/u^2-u-(1-d)B(u)}{d^3/u^4+(1-d)^3/(1+u)^4},\qquad
L=\max_{u>0} E_a(u),\quad R=\max_{u>0} E_m(u).
```

For $`m<1/2`$ set $s=1-t$, $z=t/s$, $k=\sqrt{a/m}$ and define
```math
J(t)=\frac{a/t^2-m/s^2+m-t}{a^3/t^4-m^3/s^4},\qquad
I=\max_{0<z<k}J\left(\frac z{1+z}\right).
```
At $m=1/2$ set $I=17/32$, that is $\epsilon=17/48=0.35416\ldots$ This is the first critical value that [Zotos (2017), §3](https://arxiv.org/pdf/1710.03598#page=3) found numerically for equal masses. These are one-variable algebraic prescriptions. For each maximum of a quotient $N/D$ clear denominators, solve $N'D-ND'=0$ in the specified interval and take the largest value. Equivalently, each exterior branch is given by $P_d=P_d'=0$ with $u>0,q>0$ and the interior branch by $F=F'=0$ in §4 with $`0<z<k,q>0`$. The maxima occur at unique interior points for the indicated open intervals. They are nondegenerate, so the maximizing points vary smoothly locally by the implicit function theorem. The equal-mass value of $I$ is treated separately. Only parts with $`0<q\le3/2`$ are used. Numerically, $R\le3/2$ holds only for $m\ge0.1791877$, so the third merger lies in the parameter rectangle only for those masses.

For unequal masses $`I<L<R`$. Let $T(v)$ be 2 for $v>0$, 1 for $v=0$ and 0 for $`v<0`$. The number on the axis is
```math
C=1+T(I-q)+T(L-q)+T(R-q).
```
For equal masses $`I<L=R`$ and
```math
C=1+2\mathbf1_{q<I}+2T(L-q).
```
Let $S_M$ be the set of distinct positive roots of $h(r)=qM^2$. The complete answer is
```math
N=C+2K,\qquad K=\#\{(r,s)\in S_a\times S_m:r+s>1\}.
```
Indeed the radii are at most 1, so $`|r-s|<1`$. A strict triangle gives precisely the two reflected intersections, with $x=(r^2-s^2+1)/2-m$ and $y=\pm\sqrt{r^2-(x+m)^2}$. Equality in the sum gives no off-axis pair: the pair has then landed on the axis, at $x=r-m$. That point is an equilibrium which $C$ already counts, because both force factors equal their masses there and the horizontal equation holds. So nothing is lost or counted twice. This rule also handles a repeated radius, counted once. At $q=0$ each radius must be 1 and the horizontal force is strictly increasing on each of the three intervals between singularities and infinity, with opposite infinite endpoint limits. This proves the five-point assertion.

Thus the **exact exceptional curve for parity** is the union of the three graphs $q=I,L,R$ restricted to $`0<m<1/2`$ and the given rectangle. Each is a merger of two axial roots as $q$ increases. Other degeneracies, including changes in $K$, cannot by themselves change parity. Here is the count on the curve, with the radius test specifying which entry applies even at simultaneous changes.

| Branch | Axial positions | Possible $K$ | Possible totals |
|---|---:|---|---|
| $I$ | 6 | 2, 3 | 10, 12 |
| $L$ | 4 | 2, 3 | 8, 10 |
| $R$ | 2 | 0, 2, 3, 4 | 2, 6, 8, 10 |

## 4. Counting axial zeros 〔hand proof〕

We use Descartes' rule of signs with multiplicities and omit zero coefficients. Positive changes of variable with nonzero derivative and multiplication by positive nonvanishing factors preserve these multiplicities.

**Exterior.** $E_d$ tends to zero from above at zero and to $-\infty$ at infinity. For $q>0$ the polynomial $P_d$ has positive first two and last four coefficients in ascending order. Those of degrees 2 through 5 are
```math
d(6qd^2-1),\quad 4d(qd^2-1),\quad q[d^3+(1-d)^3]-6d,\quad 3-6d .
```
There are at most two sign changes. A nonpositive degree-2 coefficient forces degree 3 negative. If degree 5 is negative and degree 4 nonnegative, then $d>1/2$ and $qd^2\ge 6d^3/(d^3+(1-d)^3)>1$, so degrees 2 and 3 are positive. This works even for $q>3/2$. Since $P_d$ is positive at both ends, below the maximum there are two simple positive zeros, at it one double zero, above it none. In particular the maximum is unique and nondegenerate.

**Interior.** At $x=t-m$, $`0<t<1`$, the horizontal force is
```math
F(t)=t-m-a/t^2+m/s^2+q(a^3/t^4-m^3/s^4).
```
Multiplying by $z^4(1+z)$ gives
```math
(az-m)z^4+(1+z)^3(-az^2+mz^4)+q(1+z)^5(a^3-m^3z^4).
```
Degrees 0 and 1 are positive, 8 and 9 negative. Degrees 2 through 7 have coefficients
```math
10qa^3-a,\quad 10qa^3-3a,\quad q(5a^3-m^3)-3a,\quad
3m+q(a^3-5m^3),\quad 3m-10qm^3,\quad m-10qm^3 .
```
In each block of three the coefficients strictly decrease. Together with the endpoint signs each block therefore allows at most one downward sign change, with at most one upward change between the blocks. Thus at most three positive roots occur with multiplicity.

Suppose first $`m<1/2`$. At $z=k$ the Newtonian part is $t-m>0$ and the coefficient of $q$ is positive. The Newtonian part is strictly increasing in $t$. The coefficient of $q$ stays nonnegative up to $z=k^{3/2}$. Thus there is no root on $[k,k^{3/2}]$. To the right of this interval $q=J(t)$ becomes
```math
q=\frac{(t-m)s^4}{m^3-a^3/z^4}
+\frac{s^2(m-a/z^2)}{m^3-a^3/z^4}.
```
Both positive terms have strictly negative derivatives. For the first the logarithmic derivative with respect to $\log z$ is
```math
\frac{ts}{t-m}-4t-\frac4{z^4/k^6-1}
\le \frac{2z}{z^2-1}-4t-\frac4{z^4-1}<0 .
```
Indeed the two fractions on the right with their signs sum to $2(z^3+z-2)/(z^4-1)\le2$ since $(z-1)(z^3-1)\ge0$. For the second, with $w=z^2/k^2>1$, the logarithmic derivative is
```math
-2t+\frac2{w-1}-\frac4{w^2/k^2-1}\le -2t+\frac2{w+1}<0 .
```
For unequal masses the sum decreases from infinity to zero, giving one simple root. On $`0<z<k`$, $J$ has positive denominator, starts at zero from above and ends negative. Its positive maximum gives two simple roots below it for positive $q$, one double root at it and none above it, using the three-root bound and the simple root already found. This proves the formula for the interior and uniqueness of the maximum.

At equal masses the center is always a root. The same two derivative estimates hold for $z>1$, and $J$ now has limiting value $17/32$ at the center by differentiation of numerator and denominator. Equivalently $F'(1/2)=17-32q$. Reflection supplies the other side. At equality the central root is triple by antisymmetry and the three-root bound. It counts once. The simultaneous exterior mergers likewise leave odd parity.

## 5. Ordering the thresholds 〔hand proof with one polynomial check〕

**Left bound.** Wherever $E_a(u)>0$, $`u^3<a`$ and $B(u)/u=(2+u)/(1+u)^2\ge3/4$. Dropping the positive contribution of the other primary in the denominator gives
```math
E_a(u)\le \frac{u^2}{a^2}\left(1-\frac{(1+3m/4)u^3}{a}\right).
```
Rescaling to $h$ gives
```math
L\le\frac H{[a^2(1+3m/4)]^{2/3}}<\frac23,\qquad L<H/a^2.
```
Indeed $(1-m)^2(1+3m/4)$ decreases to $11/32$, and $`H^3=(3/5)^3(2/5)^2<(2/3)^3(11/32)^2`$. For the second inequality use $`a<1`$.

**Exterior order.** For $`m<a`$ compare the two quotients at the same scaled distance $v=u/d$. Write
```math
E_d(dv)=N_d/D_d,\quad
N_d=v^2-d^2v^5-d(1-d)v^4 B(dv),\quad
D_d=1+d(1-d)^3v^4/(1+dv)^4 .
```
Then $N_m-N_a\ge(a-m)v^5$ because $B$ increases. Also
```math
0<D_m-D_a\le ma v^4(a-m)(1+2v).
```
To see this, factor the difference of the squares of $a/(1+mv)^2$ and $m/(1+av)^2$. Their sum is at most 1 and the difference at most $(a-m)(1+2mv)$ by the derivative bound 2 for $(1+x)^{-2}$ on $x\ge0$. At the maximizing $v$ for $L$, $L\le v^2$ and $`L<2/3`$. Hence $`ma L(1+2v)<v`$ by using $v^2$ for $v\le1$ and $2/3$ for $v\ge1$. It follows that $N_m-LD_m>0$ and $R>L$.

**Interior versus left.** At equal masses $L\ge E_{1/2}(1/2)>17/32$. For unequal masses we prove $`J(t)<E_a(t)`$ on $`0<z<k`$. Put $A=a/m$, $p=1+t$, so $A>1$ and $A>z^2$. Cross-multiply the positive denominators. Specifically, divide the numerators by $m$ and denominators by $m^3$. Subtracting the interior numerator from the exterior one gives $s^{-2}+p^{-2}-2$, while the exterior denominator exceeds the interior one by $s^{-4}+p^{-4}$. Thus the sign needed is the sign of
```math
(s^{-2}+p^{-2}-2)(A^3/t^4+p^{-4})
-(s^{-4}+p^{-4})(A/t^2-t(1+A)-1+p^{-2}).
```
Multiplication by $s^4p^6t^2/2$ yields
```math
G(t,A)=(3-t^2)s^2(p^4 A^3+t^4)
-(1+6t^2+t^4)\big[(A-t^3(1+A)-t^2)p^2+t^2\big].
```

**Exact computation.** For $j=0,1$ respectively substitute
```math
t=\frac{1+jX}{2+X},\qquad A=(1+jX)^2+Y.
```
These cover $`0<t\le1/2`$ and $`1/2\le t<1`$ respectively with $X\ge0,Y>0$. Both polynomials $(2+X)^9G$ have nonnegative coefficients and coefficient 2763 at $X^0Y^1$. The complete rows are printed in [certificate.out](certificate.out). This can be checked by direct expansion. The script instead uses the degree bounds 15 in $X$ and 3 in $Y$ visible from the formula, and evaluates on $`\{0,\ldots,15\}\times\{0,\ldots,3\}`$. For each variable it expands $\sum_i\Delta^i f(0)\binom Xi$ by rational arithmetic. This interpolation identity follows from the forward difference of $\binom Xi$ being $\binom X{i-1}$ and agreement at the consecutive integers. Hence $G>0$. Evaluating at the interior maximizer proves $`I<L`$.

## 6. Sharp maximum 〔hand proof〕

The function $h$ increases to $H$ at $c$ and decreases thereafter, so $K\le4$. For $`0<q\le2/3`$, in fact $K\le3$. To prove it, suppose both sets have two elements and let $r,s$ be their smaller elements for masses $a,m$ respectively. Then
```math
r\le\sqrt{10/9}\,a<1.055a,\qquad
s<0.43,\qquad s<0.852m.
```
The first bound uses $1-r^3\ge3/5$. The second uses $h(0.43)>1/6\ge qm^2$. The third follows from $(0.852)^2(1-0.43^3)>2/3$. If $r+s\ge1$ then $s\ge1-c>0.26$, hence $m>0.30$. But then $`1.055a+0.852m<1`$ by substitution at $m=0.30$. This contradiction excludes the smaller pair. All finite decimals in the inequalities are exact rationals.

Now $C\le7$, and whenever $q>2/3$ we have $`I<L<q`$, so even $C\le3$. Thus $N\le7+6=13$ for $`0<q\le2/3`$ and $N\le3+8=11$ above that. The Newtonian case was handled in §3.

For any one level of $h$ with two positive radii $`r_-<c<r_+`$ their sum exceeds 1. If $r_-\ge1/2$ this is immediate. Otherwise use
```math
h(1-r)-h(r)=r(1-r)(1-2r)(3-r+r^2)>0\quad (0<r<1/2)
```
at $r=r_-$, which puts $1-r_-$ strictly between the two radii. Thus at $m=1/2,q=1/4$ (that is, $\epsilon=1/6$) we have $K=3$ and $C=7$, attaining 13. At $m=1/2,q=3/2$, $q/4>H$ and $C=1$, attaining 1.

## 7. Which even totals occur 〔hand proof〕

On $I,L$ we have $`0<q\le L<H/a^2`$, so each mass has two radii. Denote them by $r_-,r_+$ for $a$ and $s_-,s_+$ for $m$. Since $r_-\ge s_-$, the preceding single-level inequality $s_-+s_+>1$ gives $r_-+s_+>1$. Also $r_++s_+>1$. Section 6 excludes the smaller pair. Thus $K=2+\mathbf1_{r_++s_->1}$.

Both possibilities occur on each branch. At $m=1/100$, $I>1/10$ by testing $t=1/2$ in $J$. Thus $qa^2>0.098>h(0.98)$ on both branches, so $`r_+<0.98`$, and $`s_-<0.852m`$. Near $m=1/2$ both mixed sums exceed 1 by continuity. In detail, $J(1/3)$ at equal masses is positive and stays bounded below by some $\delta>0$ nearby. Any sequence tending to equal masses on either branch has a subsequence with $q$ converging in $[\delta,2/3]$. Both radii at that limiting common level are distinct and positive and their sum exceeds 1. Continuity of the two inverse branches rules out a sequence of failures. This proves the first two rows of the table.

On $R$ write $Q=H/a^2$. If $R>Q$ then $K=0$. Otherwise we show that both $m$-radii exceed $1-c$. For the estimates use
```math
R\ge E_m(m)=\frac{1-m+m(1-m)/(1+m)^2}{1+m(1-m)^3/(1+m)^4}.
```
The numerator decreases since the derivative of $m(1-m)/(1+m)^2$ is $(1-3m)/(1+m)^3\le1$. The denominator is at most $`1+27/512<1.053`$ by maximizing its added term at $m=1/7$. For $m\le1/3$, $R\ge(19/24)/1.053>0.326\cdot9/4>Q$, using $`H<0.326`$. Thus $m>1/3$ when $R\le Q$. For $`1/3<m\le2/5`$ the same bound at $2/5$ gives $R>0.68$, and for $`2/5\le m<1/2`$ the bound at $1/2$ gives $R>0.57$. In either case $s_->m\sqrt R>0.27>1-c$. There are two such radii since $`Rm^2<Ra^2\le H`$.

Consequently $K=2$ at $R=Q$, where the sole $a$-radius is $c$. For $`R<Q`$ the larger $a$-radius pairs with both $m$-radii, and $r_-+s_+>1$ as before. Hence $K=3+\mathbf1_{r_-+s_->1}$. The case $K=0$ occurs in §2. To see all remaining cases, vary $m$ from $1/3$ to $1/2$. The continuous function $R-Q$ starts positive and ends negative. At its last zero $`R=Q\le4H<3/2`$, so this point is in range. Immediately to its right $K=4$ by continuity of the radii up to $c$ and the strict sum inequalities at equality. Near $1/2$ we have $`R<2/3`$ and $`R<Q`$, giving $K=3$. This proves the last row.

For clarity, at equal masses the central triple collision has $C=5,K=3$ and the simultaneous exterior collisions have $C=3,K=3$. These give 11 and 9 positions respectively. For unequal masses $`I<L<R`$ strictly, so two axial mergers never happen at the same parameter. Zotos (2017) described both equal-mass events numerically, together with the thirteen points. If instead one weights **axial** roots by their orders in the scalar horizontal equation and retains reflected pairs off the axis, parity is always odd. This is a different counting convention. We make no claim about complex intersection multiplicities of the two-dimensional equations or about stability.

## 8. Five equilibria at positive epsilon 〔hand proof〕

The paper says (p. 11) that there are five points in total only when $\epsilon=0$. That holds inside its regions. There is one more curve where it does not hold, the one on which the two radii about the heavier mass merge:
```math
q=Q=\frac H{a^2},\qquad\text{that is}\qquad \epsilon=\frac{2H}{3(1-\mu)^2},\qquad H=\tfrac35\left(\tfrac25\right)^{2/3}.
```
Here $`S_a=\{c\}`$, and for $`m<1/2`$ the lighter mass has two radii $`s_-<c<s_+`$, with $h(s_\pm)=H(m/a)^2$. Always $c+s_+>1$. Since $h$ increases up to $c$, $c+s_->1$ holds exactly when $H(m/a)^2>h(1-c)$, that is when
```math
m>m_0,\qquad \frac{m_0}{1-m_0}=\sqrt{\frac{h(1-c)}H},\qquad m_0=0.313625\ldots
```
Also $`I<L<Q`$ by §5, so $C=1+T(R-Q)$. By §7, $R>Q$ for $m\le1/3$, and $c+s_->1$ whenever $R\le Q$. Therefore the total on this curve is as follows.

| Masses | $C$ | $K$ | Total |
|---|---:|---:|---:|
| $`0<m\le m_0`$ | 3 | 1 | **5** |
| $m>m_0$ and $R>Q$, in particular $`m_0<m\le1/3`$ | 3 | 2 | 7 |
| $R=Q$ | 2 | 2 | 6 |
| $`R<Q`$, in particular $m$ close to $1/2$ | 1 | 2 | **5** |
| $m=1/2$, where also $`S_m=\{c\}`$ | 1 | 1 | 3 |

At $m=m_0$ the second pair is exactly on the axis and adds nothing. Numerically $R-Q$ changes sign only once, at $m=0.3682211$, but this is not proved.

**Example.** At $\mu=1/4$ the exact value $\epsilon=32H/27=0.386050505471\ldots$ gives five equilibria. The rounded value $0.38605$ lies below it and gives seven, and $0.38606$ lies above it and gives three. [five.py](five.py) checks these counts in exact arithmetic.

**Nowhere else.** For $\epsilon>0$ a total of 5 occurs only on this curve. If the heavier mass has no radius, then $K=0$ and $q>Q>L$, so the total is at most 3. If both masses have two radii, then $K\ge2$ as in §7, so a total of 5 would need $C=1$ and $K=2$. But $C=1$ means $`R<q`$. As $`q<Q`$, this gives $`R<Q`$, so by §7 $s_->m\sqrt q>m\sqrt R>1-c$. Then $r_++s_->1$ as well, and $K\ge3$. At equal masses the two sets of radii agree and all sums except possibly $2r_-$ exceed 1, so $K\ge3$ directly. The Newtonian case $\epsilon=0$ is in §3.

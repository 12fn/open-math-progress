# Monotonicity and sharp errors for the filled beam

## 1. Statement and normalization

[Adachi and Kasai, §2 beside Fig. 1](https://arxiv.org/pdf/1111.6396#page=3) say “the error in our method decreases monotonically with increasing redshift z (or increasing Ωm)”. Use Eq. (2.12) with the true integral in place of its numerical evaluation. Throughout, error means **absolute relative error in percent**. Signed percentages will be explicitly identified. All decimal coefficients denote exact rationals.

Write $`m=\Omega_m`$, $`0<m\le 1`$, $`0\le l<z<\infty`$. The luminosity distance has $`l=0`$. For angular diameter distance $`l`$ is the lens redshift and $`z`$ the source redshift. Define $`k=(1-m)/m`$, $`x_j=k/(1+j)^3`$. Use the rational function

```math
 \Phi (x)=P(x)/Q(x),\qquad
 P(x)=1+\sum_{i=1}^3 p_i x^i,\qquad Q(x)=1+\sum_{i=1}^3 q_i x^i.
```

The formulas can be used directly in redshift coordinates. Write $`c_{\rm light}`$ for the speed of light and $`H_0`$ for the Hubble constant. In units of $`c_{\rm light}/H_0`$ the integral and its approximation are

```math
I(l,z)=\int_l^z\frac{du}{\sqrt{m(1+u)^3+1-m}},\qquad
\widehat I(l,z)=\frac{2}{\sqrt m}\left(
\frac{\Phi(x_l)}{\sqrt{1+l}}-\frac{\Phi(x_z)}{\sqrt{1+z}}
\right).
```

Luminosity distance in these units is $`(1+z)I(0,z)`$. Angular diameter distance is $`I(l,z)/(1+z)`$. Replacing $`I`$ by $`\widehat I`$ gives the shortcuts. Substitution of $`a=1/(1+u)`$ recovers the scale-factor integral in §2.

We use these labels for coefficient sets.

* **E** is Eq. (2.5) with the exact fractions (2.6)–(2.11), so $`p_i=b_i/2`$, $`q_i=c_i`$. In order, the two triples before halving the numerator are

```math
 b=\left(\frac{4222975319}{1599088274},\frac{1138125153117}{1288865148844},\frac{7433983569773}{139933930445920}\right),
```

```math
 c=\left(\frac{635916643}{456882364},\frac{14505955555}{28326706568},\frac{44686179629}{1133068262720}\right).
```

* **P** (printed), **M** (mixed precision) and **D** (round the doubled numerator first) have the following normalized coefficients. The label P denotes a coefficient set, whereas $`P(x)`$ always denotes the numerator in use.

| Law | $`p_1`$ | $`p_2`$ | $`p_3`$ | $`q_1`$ | $`q_2`$ | $`q_3`$ |
|---|---:|---:|---:|---:|---:|---:|
| P, Eq. (1.2) |1.320|0.4415|0.02656|1.392|0.5121|0.03944|
| M |1.3204|0.4415|0.02656|1.3919|0.5121|0.03944|
| D |1.3205|0.4415|0.02656|1.392|0.5121|0.03944|

**Theorem.** E strictly overestimates every such distance for $`m<1`$. Its error strictly decreases on increasing any one of $`l,z,m`$ with the others fixed, up to and including $`m=1`$ for the density comparison. At $`m=1`$ every listed law is exact. P violates both quoted monotonicities. Neither E nor P satisfies either of the two [§4 filled-beam tolerances](https://arxiv.org/pdf/1111.6396#page=5). M and D satisfy both at the specified $`m=0.3`$. Sections 3–5 give sharp bounds, rounding conventions and independent certificates. Section 6 generalizes the exact sign theorem.

## 2. One weighted mean for both distances

Suppose $`k>0`$. Put $`t=k^{1/6}\sqrt a`$, $`A=x_z^{1/6}`$ and $`B=x_l^{1/6}`$. The integral in Eqs. (2.1) and (4.1) is

```math
 \frac{2}{\sqrt m\,k^{1/6}}\int_A^B w(t)\,dt,\qquad
 w(t)=(1+t^6)^{-1/2}.
```

Indeed the original integrand is $`da/(\sqrt{ma}\sqrt{1+ka^3})`$. The same prefactor multiplies $`f(B)-f(A)`$ in the approximation, with $`f(t)=t\Phi (t^6)`$. Remaining distance factors cancel. Thus the distance ratio $`U`$ (approximation divided by truth) and local ratio $`R`$ satisfy

```math
 U(A,B)=\frac{\int_A^B R(t^6)w(t)\,dt}{W},\quad W=\int_A^B w(t)\,dt>0,
 \qquad R(x)=\sqrt{1+x}\,(\Phi +6x\Phi ').
```

In particular, $`100(U-1)`$ is the signed percentage and $`100|U-1|`$ the absolute percentage error. For $`m=1`$ the original integrand is $`a^{-1/2}`$ and $`\Phi (0)=1`$, so the separate exactness claim follows. At equal redshifts we only discuss limits.

For $`r(t)=R(t^6)`$, direct differentiation gives

```math
 U_A=\frac{w(A)}W(U-r(A)),\qquad U_B=\frac{w(B)}W(r(B)-U).
```

If $`r`$ is strictly increasing over the interval, its positive weighted mean lies strictly between its endpoint values. Both partial derivatives are then positive. On increasing the source redshift $`A`$ falls, and on increasing the lens redshift $`B`$ falls. Increasing $`m`$ strictly lowers **both** endpoints, since $`dk/dm=-1/m^2`$. The weights in this coordinate are independent of $`m`$. Equivalently, lower $`A`$ first and then lower $`B`$ to compare even disjoint intervals.

## 3. The sign calculation, local envelope and reversals

Set

```math
 N=PQ+6x(P'Q-PQ'),\qquad H=(N+2(1+x)N')Q-4(1+x)NQ'.
```

Then $`R=\sqrt{1+x}N/Q^2`$ and $`R'=H/(2\sqrt{1+x}Q^3)`$. All denominators are positive for $`x\ge 0`$. In ascending order the coefficient signs of $`H`$ are

| E | P | M | D |
|---|---|---|---|
| 000000++++ | --++++++++ | ------++++ | ------++++ |

Here is one way to reproduce the calculation by hand. Take $`p_0=q_0=1`$, with missing coefficients zero. Then $`N_s=\sum_{i+j=s}(1+6(i-j))p_i q_j`$, and

```math
 H_s=\sum_{i+j=s}(1+2i-4j)N_i q_j + \sum_{i+j=s+1}(2i-4j)N_i q_j.
```

For E, with $`d=1959075026242880`$, the coefficients of $`d^3H/x^6`$ are
```
87401760200190575178577934069271342321536960
85032688830858341502549475244674290772523120
17750122351090091866903446281894702151145000
310639070034267941688745723887640710875891
```
Since $`R(0)=1`$, E has $`R(x)>1`$ strictly increasing on $`x>0`$. Section 2 gives the asserted overestimate and all three strict comparisons. Its sharp envelope is

```math
 100(R(x_z)-1) < 100|U-1| < 100(R(x_l)-1).
```

For a fixed lens, the upper bound is approached as the source descends to the lens. The lower bound is approached at fixed source as the lens ascends to it. In particular the supremum over all lenses and sources at fixed $`m<1`$ is $`100(R(k)-1)`$, approached at $`l=0`$, $`z\downarrow0`$. For a fixed source the maximum is attained at $`l=0`$.

In general $`R'(0)=1/2+7(p_1-q_1)`$. The exact linear terms cancel in this expression. For P the constant term of $`H`$ is $`-1/125`$. For P, M and D, dividing $`H`$ by $`x^j`$ with $`j`$ the first positive coefficient index gives a strictly increasing function on $`x>0`$ ranging from negative to positive. Thus $`R`$ strictly decreases to a unique minimum at $`x=h`$ then strictly increases to infinity (use the positive leading terms of $`P,Q`$). For P, let $`c`$ be the unique positive solution of $`R(c)=1`$. Then

```math
 0.536250079157<h<0.536250079158,\qquad
 1.4089339472<c<1.4089339473.
```

In any allowed window $`L\le x\le T`$ of positive width within $`[0,k]`$, let $`h_* = \min(T,\max(L,h))`$. The sharp signed local bounds on $`U`$ are

```math
 R(h_*)< U < \max(R(L),R(T)).
```

The supremum of the absolute percentage over all nondegenerate subintervals is therefore

```math
 100\max\{|R(h_*)-1|, |R(L)-1|, |R(T)-1|\}.
```

Strictness follows from continuity, nonconstancy on every subinterval and positive weights. Sharpness follows by shrinking intervals to any maximizing point, including by one-sided limits at the edges. For P at $`m=0.3`$ the signed local minimum lies in $`(-0.0770700,-0.0770699)`$ percent. The absolute supremum lies in $`(0.3260614,0.3260615)`$ percent, compared with $`(0.3149188,0.3149189)`$ for E.

There is also a short analytic counterexample for P. Throughout $`1\le x\le 11/10`$, $`R`$ increases but stays below 1. The mean then falls on raising either redshift or density, so the absolute error **rises**. At $`l=0`$, all the following choices keep the full $`x`$ interval inside this window by direct substitution. From $`(m,z)=(10/21,3/100)`$, increase just $`z`$ to $`31/1000`$, or just $`m`$ to $`477/1000`$. Both comparisons are strict. This proof requires no numerical integration.

For the examples nearer Fig. 1 the following signed results also show a change of sign. In all numerical tables below an entry $`v`$ means the open interval $`(v,v+10^{-7})`$ in percentage points, including when $`v<0`$.

| P, lens 0 | $`z=9/16`$ | $`z=3`$ |
|---|---:|---:|
| $`m=0.3`$ | 0.0078900 | −0.0292536 |
| $`m=0.4`$ | | −0.0447254 |

Thus at fixed density and at fixed source the absolute percentage can increase. The lower-right entry compares to the entry above it.

## 4. Fixed-source extrema and required digits

Fix $`m=0.3`$. The paper requires absolute errors below 0.02% for $`z=1`$ and 0.01% for $`z=3`$, in each case for every $`0\le l<z`$. For comparison include **B**, the coefficients as given in [Baes et al., Eq. (16)](https://arxiv.org/pdf/1702.08860#page=3), i.e. nine significant digits on $`b_i,c_i`$ before halving the numerator coefficients.

| Signed percentage at $`l=0`$ | $`z=1`$ | $`z=3`$ |
|---|---:|---:|
| E | 0.0333406 | 0.0173314 |
| P | −0.0221269 | −0.0292536 |
| M | 0.0162275 | 0.0059785 |
| D | 0.0174912 | 0.0066999 |
| B | 0.0333402 | 0.0173311 |

The first two rows already refute both bounds for both originals. For E these are sharp maxima. For P, M and D we also need interior extrema. For fixed $`A`$, let $`J(B)=W(r(B)-U)`$. This extends to 0 at $`B=A`$ and $`J'(B)=W r'(B)`$. In each case $`A^6<h`$. Hence $`J`$ falls strictly until $`B^6=h`$ and rises strictly thereafter. Any zero on this rising branch gives the unique minimum of $`U`$, by the formula for $`U_B`$. The next table certifies such a zero in each case. The lens location is in $`(u,u+10^{-10})`$ and the signed percentage uses the same $`10^{-7}`$ convention as above.

| Law | Source | $`u`$ | Minimum signed percentage |
|---|---:|---:|---:|
| P | 1 | 0.4988975648 | −0.0739915 |
| P | 3 | 0.3112187750 | −0.0507700 |
| M | 1 | 0.3593389981 | −0.0133452 |
| M | 3 | 0.2884376259 | −0.0084169 |
| D | 1 | 0.3755267585 | −0.0123912 |
| D | 3 | 0.2999393421 | −0.0079121 |

The two candidates for the signed supremum are the $`l=0`$ value and the limit $`R(x_z)`$ in ratio units. The latter is below 1 since $`0<x_z<h`$. Thus the largest absolute errors for P occur at the displayed minima, and for M and D they occur at zero lens for source 1 and the interior minimum for source 3. Both modified formulas pass both tests. These are statements about exact arithmetic on coefficients. Cancellation in very short floating-point differences is a separate issue.

**The withdrawn version.** For the [2010 coefficients](https://arxiv.org/pdf/1012.2670v1#page=1) take D and replace $`p_3`$ by 0.026565. The signs of $`H`$ are `--++++++++`, just as for P. The [historical check](checks/history.py) uses the same argument, with $`0.625616575265<h<0.625616575266`$. The columns below use the same intervals as the tables above.

| Source | Signed percentage at $`l=0`$ | $`u`$ | Minimum signed percentage |
|---|---:|---:|---:|
| 1 | 0.0214516 | 0.4305848804 | −0.0115517 |
| 3 | 0.0087735 | 0.3357224613 | −0.0074380 |

The limiting signed error as lens approaches source is negative in both cases because $`x_z<h`$. Hence both absolute maxima are at zero lens. The first exceeds 0.02% and the second is below 0.01%.

**Precision classification.** Round each nonconstant coefficient independently to nearest in base ten. A uniform precision means the same positive digit count on all six. Consider either significant digits or places after the decimal point and either $`p_i,q_i`$ or $`b_i,c_i`$ before normalization.

* On $`p_i,q_i`$ **no uniform precision** of either type works. Four significant digits give P. Among upgrades from these four digits to more significant digits, **two extra digits in total are necessary and sufficient**. M keeps five on both linear terms and four elsewhere. Here an upgrade must round the exact normalized value to nearest at the higher precision. Even upgrading one coefficient alone to arbitrary higher precision cannot suffice. D is a one-coefficient edit outside this class.
* On $`b_i,c_i`$ the only successful uniform significant-digit count is **four**, giving D. No uniform positive decimal-place count works. No prescription of the form “at least this many digits” works in any of the four conventions.

For verification the next table gives signs of violations at $`l=0`$ for **both** sources. A plus denotes an excess above the positive tolerance and a minus a value below its negative. The star is the D case proved above.

| Coefficients and convention | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| normalized, significant | − | − | + | − | + | + |
| normalized, places | − | + | + | + | + | + |
| doubled, significant | + | − | + | * | + | + |
| doubled, places | + | − | + | + | + | + |

For counts at least seven, every normalized coefficient differs from E by at most $`5\cdot10^{-7}`$ since before division all magnitudes are below ten. Independent intervals with this radius around E still violate both bounds on the positive side at zero lens. For a single upgrade of coefficient $`i`$ of either normalized triple ($`i=1,2,3`$), take the hull of its five-significant-digit rounding and its exact value plus or minus $`1/(2\cdot10^{4+i})`$. This covers all counts at least five since the exponent of its first digit is $`1-i`$. Keep the other five coefficients printed. In each of these six boxes the signed error at $`l=0.3,z=3`$ is below $`-0.01`$ percent. The next section specifies the interval checks.

## 5. How to verify the finite statements

The [checker](checks/verify.py) uses integer and rational arithmetic. It reads [cert.json](checks/cert.json), recomputes the polynomial identities by convolution and formal differentiation, and checks all inequalities. No root finder or floating-point quadrature is trusted. For a nonnegative rational $`v`$, put $`d=10^{32}`$ and $`a=\lfloor\sqrt{\lfloor d^2 v\rfloor}\rfloor`$ by integer square root. Check $`a^2\le d^2v<(a+1)^2`$ and use $`[a/d,(a+1)/d]`$. All other interval operations use endpoint sums, negation, extrema of the four products, and reciprocals with strictly positive lower endpoint.

Here is the only integration estimate required. Return temporarily to the coordinate $`s=\sqrt a`$ without the density scaling. At an endpoint $`j`$, put $`s_j=1/\sqrt{1+j}`$, $`x=x_j`$, $`y=x/(1+x)`$. The true primitive there is

```math
 T_j=\int_0^{s_j}\frac{ds}{\sqrt{1+ks^6}}
 =\frac{1}{\sqrt{(1+j)(1+x)}}\sum_{i=0}^\infty a_i,
 \qquad a_0=1,\quad a_i=a_{i-1}y\frac{6i-3}{6i+1}.
```

To see this, substitute $`s=s_j u`$ and expand $`(1-y(1-u^6))^{-1/2}`$. The binomial series converges uniformly on $`[0,1]`$ by comparison with $`\sum y^i`$. Its coefficient ratio before integration is $`(2i-1)/(2i)`$. For $`I_i=\int_0^1(1-u^6)^i du`$, integrating the derivative of $`u(1-u^6)^i`$ gives $`I_i=6i(I_{i-1}-I_i)`$ for $`i\ge 1`$. Multiplication gives the stated recurrence. This is also the transformed hypergeometric series in [Baes et al., Eq. (14), first branch](https://arxiv.org/pdf/1702.08860#page=2), here used for all finite $`x\ge 0`$ with a tail bound. Add $`[0,a_{160}y/(1-y)]`$ to the partial sum through 160. With $`V_j=s_j \Phi (x_j)`$ the checked signed percentage is

```math
 100\left(\frac{V_l-V_z}{T_l-T_z}-1\right).
```

All endpoints $`j`$ in the computations are rational. The checker demands strict containment in the specified open bins.

In the JSON, `turn` gives a lower endpoint for $`h`$ with width $`10^{-12}`$ and a signed local percentage bin. Opposite signs of $`H`$ bracket the root. Since $`N,Q`$ have positive coefficients in each tested case, evaluating numerator and denominator separately at the endpoints bounds $`R`$ throughout. The second root test `unitCrossingP` uses opposite signs of $`R-1`$ with width $`10^{-10}`$. For `min`, set $`v=u+10^{-10}`$ and check

```math
 x_z<h<x_v<x_u,\quad R(x_u)>U(A,x_u^{1/6}),\quad
 R(x_v)<U(A,x_v^{1/6}).
```

This brackets the zero of $`J`$. There $`U=r(B)`$, so $`R(x_v)`$ and $`R(x_u)`$ bound the minimum. The remaining entries are point evaluations, coefficient signs or the precision signs of §4. [mutate.py](checks/mutate.py) first verifies the unmodified certificate and then requires rejection after each of nine independent changes.

## 6. Why the positive sign persists at every diagonal order

Here is a more general result, independent of the cubic computation. Consider any $`p>0`$, $`0<\beta \le 1`$, and

```math
 G(x)=\int_0^1 (1+x u^p)^{-\beta}\,du,\qquad x\ge 0.
```

For its Maclaurin diagonal Padé approximant $`S_n=P_n/Q_n`$ of any order $`n\ge 0`$, normalized at zero, the function

```math
 R_n(x)=(1+x)^\beta (S_n+p x S_n')
```

is strictly increasing on $`[0,\infty)`$ from 1. More precisely the derivative after removing its positive analytic factors has a zero of order $`2n`$ at zero and all its remaining $`n`$ roots are simple and strictly below $`-1`$. The latter assertion concerns a polynomial, without any choice of branch for fractional powers. Consequently replacing the primitive $`tG(t^p)`$ of $`(1+t^p)^{-\beta}`$ by $`tS_n(t^p)`$ gives the same strict overestimate and moving-endpoint properties as in §2 for nonnegative $`t`$. For $`n=0`$ the polynomial is constant and the statement follows from $`S_0=1`$.

**Construction of the approximant.** We give the classical Stieltjes and Gauss–Radau argument to specify exactly what is needed. Write $`G(x)=\int (1+sx)^{-1}\,d\mu (s)`$ for a probability measure on $`[0,1]`$ positive on every open subinterval. For $`\beta =1`$ take $`s=u^p`$ with $`u`$ uniform. For $`0<\beta <1`$, take $`s=u^p v`$ with $`v`$ independent of density proportional to $`v^{\beta -1}(1-v)^{-\beta}`$ on $`(0,1)`$. Indeed the integral of this density kernel divided by $`1+av`$ becomes

```math
 \int_0^\infty  \frac{y^{\beta -1}}{1+(1+a)y}\,dy
```

on setting $`y=v/(1-v)`$. Scaling the last variable gives $`(1+a)^{-\beta}`$ times its value at $`a=0`$. Both ends are integrable. The distributions described give positive mass on every open subinterval.

For $`n\ge 1`$ choose the monic polynomial $`D_n`$ of degree $`n`$ orthogonal to degrees below $`n`$ under $`s\,d\mu (s)`$. Its linear system is invertible by positivity of the integral of the square of any nonzero polynomial for this measure. It has $`n`$ simple roots $`s_i`$ in $`(0,1)`$, since otherwise multiplying by the product of the linear factors at all interior sign changes would give an integrand of constant sign with nonzero integral, contrary to orthogonality.

Use these nodes and $`s_0=0`$, with weights $`w_i`$ equal to the integrals against $`\mu`$ of the degree-$`n`$ Lagrange cardinal polynomials. The resulting rule is exact through degree $`2n`$. Divide any such polynomial by $`sD_n`$ and integrate the remainder of degree at most $`n`$, since the quotient has degree at most $`n-1`$ and the multiple of $`sD_n`$ vanishes at every node and integrates to zero. Applying exactness to the square of each cardinal polynomial gives $`w_i>0`$.

Thus

```math
 S_n(x)=w_0+\sum_{i=1}^n \frac{w_i}{1+s_i x},\qquad
 Q_n(x)=\prod_{i=1}^n (1+s_i x)
```

matches $`G`$ through degree $`2n`$ by the geometric series for $`|x|<1`$. This is the diagonal approximant, unique as a rational function since a cross-product difference of degree at most $`2n`$ vanishing to order $`2n+1`$ is zero. Both numerator and denominator have degree $`n`$ and positive leading coefficient because $`w_0>0`$. Every pole is genuine and has positive residue.

**Sign of the derivative.** Suppress subscripts and define

```math
 N=PQ+p x(P'Q-PQ'),\qquad
 K=\beta  NQ+(1+x)(N'Q-2NQ').
```

Then $`R_n'=(1+x)^{\beta -1}K/Q^3`$. Differentiating $`tG(t^p)=\int_0^t(1+v^p)^{-\beta}dv`$ at $`t>0`$ yields $`G+p xG'=(1+x)^{-\beta}`$. Analyticity near zero and Padé matching now give $`R_n=1+O(x^{2n+1})`$, so $`x^{2n}`$ divides $`K`$. The top degree of $`N`$ is $`2n`$, from $`PQ`$ alone, and the top terms in $`N'Q-2NQ'`$ cancel. Hence $`C=K/x^{2n}`$ has degree exactly $`n`$ with positive leading coefficient.

Order the poles as $`q_1<\cdots<q_n<-1`$. At each pole,

```math
 K(q_i)=2p q_i(1+q_i)P(q_i)Q'(q_i)^2.
```

Since $`P(q_i)/Q'(q_i)`$ is a positive residue, $`C(q_i)`$ has sign $`(-1)^{n-i}`$. At negative infinity the sign is $`(-1)^n`$. There must be a root to the left of the first pole and one between each successive pair. This accounts for the entire degree. All these roots are negative and simple, so $`C`$ has strictly positive coefficients. This proves the claim.

For the problem take $`p=6`$, $`\beta =1/2`$. The Taylor coefficients of $`G`$ are $`(-1)^j\binom{2j}{j}/(4^j(6j+1))`$ by binomial expansion and integration. Multiplying by the denominator of E through degree six gives its numerator exactly (checked in `supplemental`). Thus E is the $`n=3`$ specialization and $`H=2K`$. Rounding can destroy the divisibility at zero that made the root count decisive.

## 7. Shape of the rounded curves

For each of P, M and D one can locate the source of the reversals more generally. Throughout this section the **signed** error has the same monotonicity as $`U`$.

**Varying density.** For every fixed pair $`l<z`$, as $`m`$ runs from zero (excluded) to one, the signed error strictly decreases to a unique negative minimum and then strictly increases to zero. In particular it has one zero in the open density interval. The absolute error decreases to that zero, increases to the positive magnitude of the signed minimum and decreases again to zero.

To prove this, let $`v(x)=(1+x)^{-1/2}`$ and

```math
 \delta (x)=\frac{(vR)'(x)}{v'(x)}=R(x)-2(1+x)R'(x).
```

Then

```math
 \delta '(x)=-\sqrt{1+x}\,G_1(x)/Q(x)^4,\qquad G_1=QH'-3Q'H.
```

The leading degree eleven cancels. In all three cases the coefficients of $`(1+y)^{10}G_1(y/(1+y))`$ are all positive and those of $`G_1(1+y)`$ are positive in degrees zero through nine and negative in degree ten. These are the `density` entries, checked by expanding the powers with the binomial theorem. Thus $`G_1>0`$ through $`x=1`$ and has exactly one sign change thereafter (divide the shifted polynomial by $`y^{10}`$). Also $`\delta \to0`$ at infinity, since $`vR=N/Q^2`$ is rational with finite limit and derivative $`O(x^{-2})`$. Since $`h<1`$ and $`R(h)>0`$, it follows that $`\delta (x)\le \delta (h)=R(h)`$ for all $`x\ge h`$. For $`x<h`$ we have $`\delta (x)>R(x)`$.

Now $`A=\rho B`$ with $`\rho =\sqrt{(1+l)/(1+z)}`$ fixed in $`(0,1)`$. Use a dot for differentiation in $`\log B`$. Then

```math
 W\dot U=Bv(B^6)(R(B^6)-U)-Av(A^6)(R(A^6)-U).
```

The result is strictly negative if $`B^6\le h`$ and strictly positive if $`A^6\ge h`$, by strict monotonicity of $`R`$ on those windows. At any stationary point $`A^6<h<B^6`$, the two endpoint differences must have the same sign. They are both strictly positive, because at least one endpoint exceeds the weighted mean (the maximum is at an endpoint). At such a point differentiating the last display cancels the terms from differentiating the bare factors $`B,A`$ and gives

```math
 W\ddot U=6 B^7 v'(B^6)(\delta (B^6)-U)
           -6 A^7 v'(A^6)(\delta (A^6)-U)>0.
```

Indeed $`\delta (B^6)\le R(h)<U`$ and $`\delta (A^6)>R(A^6)>U`$. Every zero of $`\dot U`$ is therefore a strict crossing from negative to positive. There is exactly one by continuity and the end signs (between two such crossings a first return to zero from positive values would be impossible). As $`B\downarrow0`$, $`U`$ tends to 1 from below. As $`B\to\infty`$, $`U`$ tends to infinity by its lower endpoint bound on the increasing branch. Reversing the parameter to increasing density gives the description claimed.

**Varying source.** Fix $`m<1`$ and $`l`$, hence $`B`$. If $`B^6\le h`$, the signed error strictly increases with $`z`$ and stays negative. If $`B^6>h`$, it strictly decreases with $`z`$ until a possible single minimum, after which it strictly increases. Indeed $`L(A)=W(U-r(A))`$ has derivative $`-Wr'(A)`$ and vanishes at $`A=B`$. For $`B^6>h`$ it is positive on $`[h^{1/6},B)`$ and strictly increasing on $`(0,h^{1/6})`$. There is an interior minimum exactly when $`U(0,B)<1`$, because $`L(0)=W(0,B)(U(0,B)-1)`$ with $`W(0,B)=\int_0^B w`$. The direction in $`z`$ follows since $`A`$ decreases with $`z`$. In the case $`B^6\le h`$ the same conclusion about strict increase follows directly from the decreasing local ratio. Taking the absolute value requires folding at any zeros of the signed error.

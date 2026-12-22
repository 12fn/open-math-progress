# Proof

This is the full argument behind the [README](README.md). It was read by one AI referee and then checked again, line by line and with separate programs, by the AI session that built this page. No human has reviewed it.

## 1. Claim and conventions

Jäschke and Skogestad, [Computers & Chemical Engineering 70 (2014), 35–49, p. 39](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=5), write after each of Theorems 2 and 3 (line break removed)

> For $`M_j \ge 4`$ we conjecture that the Theorem is true.

[Appendix A.4](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=13) gives the same rule in (A.14)–(A.16). Suppress the branch index. Use the cold feed as temperature origin, so $`T_0=0`$, $`T_i=\theta_{i,j}`$ is the shifted cold outlet and $`H_i=\theta_{hi,j}`$ the shifted hot inlet. Write

```math
d_i=T_i-T_{i-1},\qquad g_i=H_i-T_{i-1}.
```

The proposed formula in (16)–(20) is

```math
a_0=0,\qquad a_i=\frac{d_i}{g_i}(T_i+T_{i-1}-a_{i-1}),\qquad
 \partial_w J=\sum_i p_i a_i .
```

Theorem 2 takes all $`p_i=1`$. Here $`w`$ is the cold capacity rate of one branch and $`\partial_w`$ varies that branch independently before imposing the total. We show that even the weaker claim fails, that equality of the displayed sums implies stationarity at an interior split. A common normalization of marginal values would preserve that equality.

We use single-phase streams, constant specific heats, fixed hot supply temperatures and capacity rates $`b_i>0`$, fixed conductances $`K_i=UA_i>0`$, and the **arithmetic mean** of the countercurrent terminal temperature differences. Only the split varies. Positive branch rates sum to a constant, equivalently fixed total mass flow for common cold specific heat. All prices are fixed. Branches do not affect each other's inlets. Cost (14) is the sum of branch costs $`J_b=-\sum_i p_i Q_i`$. Positive unit prices thus maximize heat when cost is minimized.

For clarity about [the model on p. 38](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=4), the same cold rate passes through every stage on one line. We use the hot **outlet** of that exchanger in the hot balance, following (A.1)–(A.3) and the notation for (12). This resolves the index inconsistencies in (9)–(10). No result depends on the pre-solved formula (A.5).

## 2. Exact marginal for any number of stages

Let $`Y_i`$ be the shifted hot outlet. The two balances and the transfer law are

```math
Q_i=w d_i,\qquad Y_i=H_i-Q_i/b_i,\qquad
 2Q_i=K_i[(H_i-T_i)+(Y_i-T_{i-1})].
```

Substitution gives

```math
D_i=1+w(2/K_i+1/b_i),\qquad D_i d_i=2g_i,\qquad
 r_i=2/D_i,\quad T_i=T_{i-1}+r_i g_i.
```

This is unique and smooth for $`w>0`$. The idealization of a fixed hot temperature throughout a stage sets $`1/b_i=0`$ and $`Y_i=H_i`$ in these equations. All formulas below with $`1/b_i`$ allow this idealization.

**Corrected rule.** Start at $`S_0=0`$. In cold flow order compute

```math
\boxed{A_i=r_i(T_i+T_{i-1}-S_{i-1}),\qquad S_i=S_{i-1}+A_i.}
```

Then

```math
A_i=2Q_i',\qquad S_i=2(wT_i)',\qquad
 \boxed{J_b'=-\tfrac12\sum_i p_i A_i.}
```

The sum inside the recurrence is unweighted, including for unequal or signed prices. For $`g_i\ne0`$, $`r_i=d_i/g_i`$ uses exactly the temperatures appearing in (18). If $`g_i=0`$, the formula with $`2/D_i`$ remains valid while the measurement quotient is undefined.

**Proof.** Put $`P_i=\sum_{k\le i}Q_k=wT_i`$ by telescoping. The base $`P_0=0`$ is constant. Differentiate

```math
D_i Q_i=2(wH_i-P_{i-1})
```

and use $`D_i' Q_i=(D_i-1)d_i=2g_i-d_i`$. This gives

```math
D_i Q_i'=2H_i-2P_{i-1}'-2g_i+d_i
           = T_i+T_{i-1}-2P_{i-1}' .
```

Induction now gives the first two identities, and (14) gives the last. In particular the one-stage duty derivative is $`T_1^2/(2H_1)`$ for $`H_1\ne0`$. The balances give a plus sign in $`D_1`$ and numerator $`2H_1`$. The printed (A.5) has a minus sign and numerator $`H_1`$. The cost sign comes from (14).

A feasible exchange increasing branch $`j`$ and decreasing branch $`k`$ at unit speed differentiates cost to $`J_j'-J_k'`$. Such exchanges span the subspace of variations of zero sum, since one can use branch $`N`$ as the compensating branch for each of the others. Thus, in the absence of other active constraints, equality of the **corrected** weighted sums is necessary and sufficient for first-order stationarity. Multiplication by the common cold specific heat converts rates to mass-flow derivatives without changing this criterion.

## 3. A rational counterexample

Take two branches, $`w_A=1+u,\ w_B=1-u`$, and $`p_i=b_i=K_i=1`$ everywhere. At $`u=0`$, $`r_i=1/2`$ and $`d_i=g_i/2`$. Both terminal differences equal $`d_i`$. The rows below follow by successive substitution.

| Branch, stage | $`H_i`$ | $`T_i`$ | $`Y_i`$ | $`d_i=Q_i`$ at the split | $`a_i`$ | $`A_i`$ | $`S_i`$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| A, 1 | 16 | 8 | 8 | 8 | 4 | 4 | 4 |
| A, 2 | 16 | 12 | 12 | 4 | 8 | 8 | 12 |
| A, 3 | 16 | 14 | 14 | 2 | 9 | 7 | 19 |
| A, 4 | 16 | 15 | 15 | 1 | 10 | 5 | 24 |
| B, 1 | 124 | 62 | 62 | 62 | 31 | 31 | 31 |

For $`-2/3<u<2/3`$, each rate $`w>1/3`$ gives $`0<r=2/(1+3w)<1`$ and $`wr<1`$. Each branch starts below its constant hot inlet and remains below it by the update for $`T`$. The two terminal differences are $`(1-r)g`$ and $`(1-wr)g`$, both positive. Thus the split is interior.

Both printed sums are 31, but $`P_A'=12,\ P_B'=31/2`$. Along the specified exchange,

```math
\left.\frac{d}{du}\big[J_A(1+u)+J_B(1-u)\big]\right\vert_{u=0}
 =-12+31/2=7/2.
```

By the definition of positive derivative every sufficiently small negative $`u`$ strictly lowers cost. So the conjecture does not hold for Theorem 2, nor for Theorem 3, which includes unit prices.

## 4. Where the printed formula first differs, and in which direction

Assume each terminal difference is strictly positive. Then the transfer law gives $`d_i>0`$ and $`H_i>T_i`$ gives $`g_i>d_i`$, so $`0<r_i<1`$. The following argument needs only these strict rise and fraction bounds.

Inductively $`0\le S_i\le 2T_i`$, and $`S_i>0`$ for every $`i\ge1`$. Indeed $`2T_{i-1}-S_{i-1}\ge0`$ implies $`A_i=r_i(d_i+2T_{i-1}-S_{i-1})>0`$, while

```math
2T_i-S_i=(1-r_i)(2T_{i-1}-S_{i-1})+(2-r_i)d_i>0.
```

Now

```math
a_i-A_i=r_i(S_{i-1}-a_{i-1}),\qquad
 S_i-a_i=(1-r_i)S_{i-1}+r_i a_{i-1}.
```

Starting with $`S_0=a_0=0`$, the first identity gives $`a_i\ge A_i>0`$ whenever $`S_{i-1}\ge a_{i-1}`$. The second propagates this ordering and makes it strict for $`i\ge2`$. Hence

```math
a_1=A_1,\qquad a_2=A_2,\qquad a_i>A_i\quad(i\ge3).
```

In particular $`a_3-A_3=r_3 a_1`$. With positive prices the whole printed sum exceeds the correct doubled marginal heat value at every length at least three. For signed prices use the exact derivative formula directly.

### Where Appendix A.3 changes the coefficient

On [p. 47, (A.12)](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=13), the paper prints the following. We only broke the first numerator over two lines.

```math
\begin{aligned}
a_{3,1}&=\frac{\begin{array}{l}-\theta_{1,1}^2\theta_{2,1}\theta_{h1,1}+\theta_{1,1}^2\theta_{2,1}\theta_{h2,1}+\theta_{1,1}^2\theta_{3,1}\theta_{h1,1}-\theta_{1,1}^2\theta_{3,1}\theta_{h2,1}-\theta_{1,1}^2\theta_{2,1}^2+\theta_{3,1}^2\theta_{h1,1}\theta_{h2,1}\\+\theta_{1,1}\theta_{2,1}^2\theta_{h1,1}-\theta_{2,1}^2\theta_{h1,1}\theta_{h2,1}-\theta_{1,1}\theta_{3,1}^2\theta_{h1,1}+\theta_{1,1}^2\theta_{2,1}\theta_{3,1}-\theta_{2,1}^2\theta_{3,1}\theta_{h1,1}+\theta_{2,1}^3\theta_{h1,1}\end{array}}{\theta_{h1,1}(-\theta_{2,1}\theta_{h2,1}+\theta_{h2,1}\theta_{h3,1}+\theta_{1,1}\theta_{2,1}-\theta_{1,1}\theta_{h3,1})}\\
&=\frac{(\theta_{3,1}-\theta_{2,1})(\theta_{3,1}+\theta_{2,1}-[(\theta_{2,1}-\theta_{1,1})(\theta_{2,1}+\theta_{1,1}-\frac{\theta_{1,1}^2}{\theta_{h1,1}})/(\theta_{h2,1}-\theta_{1,1})])}{[\theta_{h3,1}-\theta_{2,1}]}\\
&=\frac{(\theta_{3,1}-\theta_{2,1})(\theta_{3,1}+\theta_{2,1}-a_{2,1})}{\theta_{h3,1}-\theta_{2,1}}.
\end{aligned}
```

Now write $`x,y,z=T_1,T_2,T_3`$ respectively and $`h,k,l=H_1,H_2,H_3`$. The **first expanded fraction already gives $`A_3`$**. Its denominator is $`h(k-x)(l-y)`$, and its numerator factors as

```math
(z-y)\big[(z+y)h(k-x)-(y-x)((y+x)h-x^2)-x^2(k-x)\big].
```

To check, multiplying out gives

```math
-x^2yh+x^2yk+x^2zh-x^2zk-x^2y^2+z^2hk
 +xy^2h-y^2hk-xz^2h+x^2yz-y^2zh+y^3h.
```

The next line of (A.12) omits the last term **inside the square brackets** of our factorization. Division shows that this increases the result by $`(z-y)x^2/((l-y)h)=r_3a_1`$. The shortened expression carries into (A.13) and the general conjecture. So the elimination behind (A.12) was right, and one term was lost in shortening its result.

**The patent application.** Page 15 of [WO 2013/164472 A1](https://patents.google.com/patent/WO2013164472A1/en), by the same authors, prints for three exchangers and unit prices

```math
\frac{x^2(yl-zy+hl-kl+zk-hz)+y^2h(z-x-l+k)+z^2h(x-k)}{h(xl+ky-kl-xy)} .
```

The denominator is $`-h(k-x)(l-y)`$, and the whole expression **equals $`A_1+A_2+A_3`$ identically**. Both identities, this one and the one for (A.12), are proved in [Lean](lean/faithfulness.md) and checked again in `checks/independent.py`. The general recursion lower on the same page subtracts only the previous term, so at three exchangers it exceeds the closed formula by $`(z-y)x^2/((l-y)h)`$.

For an explicit check of the fixed-hot case of A.3, set $`1/b_i=0,\ K_i=2/3`$. Then $`D_i=1+3w`$ as before. Keep the first three stages of A, use one stage with $`H=84`$ on B, and keep unit prices. The first three cold rows are unchanged. The hot outlets equal their inlets and both gaps are positive. At unit rates the printed sums are $`21,21`$, the doubled derivatives $`19,21`$, and the cost slope is $`1`$. Strict feasibility persists by continuity. This is the case $`M_j=3`$ with constant hot temperatures that the paper states as proved, so Theorems 2 and 3 need the correction there too. Large hot capacity rates do not remove the difference.

### Both branches can have the same arbitrary length

Fix any $`m\ge3`$ and use unit parameters and prices at $`w=1`$ on both branches. Every list of positive rises $`d_i`$ can be realized by fixing $`H_i=\sum_{k<i}d_k+2d_i`$. Both gaps equal $`d_i`$ at that point. Denote the printed and corrected sums by $`L(d)`$ and $`C(d)`$. They are linear in the list since all $`r_i=1/2`$ at this point. Both have last coefficient $`1/2`$, and $`L-C>0`$ on positive lists.

Take any such $`d`$, and form a second list by halving every rise and then adding $`L(d)`$ to the last rise. Its printed sum is $`L(d)`$ and its corrected sum is $`(C(d)+L(d))/2>C(d)`$. So the printed rule can fail even with equal branch lengths, for every length at least three. Adding $`C(d)`$ in place of $`L(d)`$ instead equalizes the true marginals while leaving the printed sums unequal. These constructions set the inlets once, before varying rates.

## 5. Sufficiency for heat maximization

Here all branches are nonempty and we require both terminal differences strictly positive. First, each branch's feasible rates form an interval, possibly empty. For stage $`i`$ the two differences are $`(1-r_i)g_i`$ and $`(1-wr_i/b_i)g_i`$. Strict feasibility is equivalent to $`g_i>0,\ r_i<1,\ wr_i/b_i<1`$ by the positivity argument in §4. Write $`c_i=2/K_i+1/b_i`$. The last two inequalities are $`wc_i>1`$ and $`w(2/b_i-c_i)<1`$, each an interval restriction. On the interval feasible through the preceding stages, $`T_{i-1}`$ is nonincreasing. This holds initially for $`T_0=0`$, so imposing $`H_i>T_{i-1}`$ also preserves an interval. On the resulting interval

```math
T_i'=(1-r_i)T_{i-1}'+r_i'g_i<0
```

because $`r_i'<0`$. This proves the interval assertion by induction.

Set $`f_i=wr_i`$, so $`f_i'=r_i^2/2,\ f_i''=-c_i r_i^3/2<0`$. Differentiating $`P_i=P_{i-1}+f_i(H_i-T_{i-1})`$ twice and using $`wT_{i-1}''=P_{i-1}''-2T_{i-1}'`$ yields

```math
P_i''=(1-r_i)P_{i-1}''+f_i''g_i+(2r_i-r_i^2)T_{i-1}'.
```

The middle term is strictly negative and both others are nonpositive by induction from $`P_0''=0`$. Thus each nonempty branch's total heat is strictly concave. The product of feasible intervals intersected with the fixed-sum hyperplane is convex. On a segment from a stationary split to any other feasible split, total heat has zero initial slope and strictly negative second derivative, hence decreases strictly. Therefore a stationary split, if attained, is the unique global heat maximizer on this domain. In particular the second construction at the end of §4 gives actual optima missed by the printed rule. We assert no existence: the supremum can lie at an open endpoint, where neither rule applies. For unequal prices the condition is not sufficient in general, see [open question 2](CONJECTURES.md).

## 6. The published validation data

[Tables B.6 and B.7, p. 48](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=14) report a small numerical discrepancy, which the authors point out themselves. Here is a separate exact test of (18),(20) on B.6. Use $`u=w_A/100,\ w_B=100(1-u)`$, feed 130, and the following **unshifted** inputs in the order (hot inlet, hot capacity rate, conductance, net price).

```math
\begin{aligned}
A:\ &(190,50,5,1),\ (203,30,7,6/5),\ (220,15,10,13/10),\ (235,25,12,3/2),\\
B:\ &(225,70,11,3/2).
\end{aligned}
```

The strictly feasible split fractions lie in $`(1/25,1)`$, since the fourth stage of A requires $`100u(2/12+1/25)>1`$, implying $`u>3/62>1/25`$. All of $`[0.70,0.73]`$ is feasible. Indeed both rates are at least 27, $`2/K_i\ge 1/6`$, and $`2/K_i>1/b_i`$ throughout this table, so both fraction bounds of §5 hold. The hot inlets increase along A and each first hot inlet exceeds the feed, ensuring positive inlet gaps successively.

**Root certificate.** Each of the following functions has exactly one zero in the strictly feasible domain, inside the stated open interval. The signs are negative at the left and positive at the right.

| Function of $`u`$ | Left | Right |
|---|---:|---:|
| Derivative of total cost | 0.71411946 | 0.71411947 |
| Printed weighted sum on B minus that on A | 0.71670621 | 0.71670622 |

Here is the complete polynomial construction for auditing the exact computation. For each line keep polynomials $`N,D,C,a,P`$, initially $`0,1,0,0,0`$. They represent respectively $`N/D`$ for shifted outlet, $`C/D`$ for cumulative cost, and $`a/D^2,P/D^2`$ for last printed contribution and cumulative printed weighted sum. With $`H`$ shifted by subtracting 130, put

```math
L=1+w(2/K+1/b),\quad R=2(HD-N),\quad M=NL+R.
```

The rise is $`R/(DL)`$. Since its ratio to the inlet gap is $`2/L`$, substitution in (18) gives

```math
a_{\rm new}=2[D(M+NL)-aL],\quad P_{\rm new}=PL^2+p a_{\rm new},
 \quad C_{\rm new}=CL-pwR,\quad N_{\rm new}=M,\quad D_{\rm new}=DL.
```

The polynomial form continues the expression through any zero inlet gap, which cannot occur on the feasible domain. Denominators are positive on $`(0,1)`$. Write $`(D,C,P)`$ for A and $`(E,G,R_B)`$ for B. Use the numerators

```math
F_1=(CE+GD)'DE-(CE+GD)(DE)',\qquad F_2=R_BD^2-PE^2
```

with common denominator $`D^2E^2`$. Primes here mean differentiation of polynomials in $`u`$. This avoids using the proposed correction to certify the stationary point.

For each $`F`$ let $`q(x)=F((1+24x)/25)=\sum q_i x^i`$ and $`n=\deg F`$. The coefficients in ascending order of $`(1+v)^n q(v/(1+v))`$ are

```math
c_j=\sum_{i=0}^j q_i {n-i\choose j-i}.
```

The exact checker evaluates these signs as $`(-,-,-,-,-,-,-,+,+)`$ for each polynomial, and checks both pairs of rational endpoint signs above. For $`v>0`$, division by $`v^7`$ gives a strictly increasing function, since the positive powers then have positive coefficients and the negative powers have negative coefficients. The substitution covers $`1/25<u<1`$ bijectively. Continuity and the endpoint signs therefore prove the certificate. The sign of the cost derivative also shows that the stationary split is the strict minimum on the feasible domain.

The stationary root rounds to B.7's 0.7141. The equality root rounds to 0.7167, different from B.7's 0.7152. We evaluate the recursive definition directly. In the separate display (B.1), the first numerator uses the hot inlet whereas (18) uses the cold outlet. We make no inference about what code was run or why the tabulated equality value differs. The two intervals are disjoint, so the two splits differ whatever the table's computed outputs are. The difference in cost is tiny, see the [README](README.md#practical-size).

## 7. Why the driving force matters

This section separately delineates the measurement assumption. Replace the arithmetic mean by a positive, continuously differentiable, degree-one homogeneous function $`F(X,Y)`$ of the two positive terminal differences with both partial derivatives positive. Take $`X=g-Q/w,\ Y=g-Q/b`$ and $`Q=K F(X,Y)`$. Here $`Y`$ denotes a difference, unlike the indexed hot outlet $`Y_i`$ in §2. At a strictly feasible solution define

```math
\lambda=\frac{F_X}{F_X+F_Y}.
```

Implicit differentiation is valid because $`1+K(F_X/w+F_Y/b)>0`$. Differentiating homogeneity along a ray gives $`F=XF_X+YF_Y`$, hence this same positive denominator is $`Kg(F_X+F_Y)/Q`$. With $`g'= -T_{\rm prev}'`$ we obtain

```math
Q'=\frac{K[(F_X+F_Y)g'+F_X Q/w^2]}{1+K(F_X/w+F_Y/b)}
 =\frac d g\left(T_{\rm prev}-P_{\rm prev}'+\lambda d\right).
```

Thus measuring the hot outlet too gives an exact recursion for known $`F`$. The arithmetic case has $`\lambda=1/2`$.

In fact among symmetric such means normalized by $`F(t,t)=t`$, the arithmetic mean is the only one for which **all single-stage marginals** can be recovered universally from the cold inlet, cold outlet and hot inlet when $`K,b`$ are unknown. For necessity, fix any $`X>0`$ and any two positive choices of $`Y`$. Choose the same $`g`$ larger than all three numbers, fix $`w>0`$, and set $`d=g-X,\ Q=wd,\ b=Q/(g-Y),\ K=Q/F(X,Y)`$ for each choice. These two systems have identical measured temperatures and satisfy all balances. With no upstream heat the marginal is $`\lambda d^2/g`$. Recoverability therefore forces $`\lambda`$ independent of $`Y`$ at fixed $`X`$, and at $`Y=X`$ symmetry gives $`1/2`$. Hence $`F_X=F_Y`$ everywhere, making $`F`$ constant on each positive line segment $`X+Y=\mathrm{const}`$. Normalization now gives $`F=(X+Y)/2`$. Sufficiency was proved in §2.

For example, the logarithmic mean has integral representation $`\int_0^1 X^t Y^{1-t}\,dt`$ by direct integration, including its continuous value at equality. This representation shows symmetry, homogeneity, normalization and positive partials (the integrand and derivatives are continuous on compact positive rectangles times $`[0,1]`$). For unequal inputs the strict weighted arithmetic–geometric mean inequality on $`0<t<1`$ gives a value below the arithmetic mean. Thus the same three readings do not determine its exact marginal in this unknown-parameter setting. This addresses identifiability only. It gives no estimate of practical losses for a controller.


# Both sign-separated redundancies can exceed a source

## 1. Statement and conventions

Robin A. A. Ince writes “We conjecture that both of these lattices would be monotonic” in the discussion of separate decompositions for rows 1 and 3 of Table 3 in [Entropy 19 (2017), 318](https://www.mdpi.com/1099-4300/19/7/318), also [arXiv v3, p. 41](https://arxiv.org/pdf/1602.05063v3#page=41). We test the proposed separation of the original contributions. The discussion gives no separate formal definition of the two lattices. Here and in the [separate proof for (32)](alternative-fit.md), numbering of definitions follows the preprint. The [prior-work page](PRIOR_WORK.md) describes the scope of the literature search.

Let $`P`$ be the observed law of a target $`S`$ and two sources $`A,B`$ on finite alphabets. Let $`q`$ maximize Shannon entropy with the same three pair marginals as $`P`$, as in (31). At a positive cell put

```math
  X=\frac{q(s\mid a)}{q(s)},\qquad
  Y=\frac{q(s\mid b)}{q(s)},\qquad
  J=\frac{q(s\mid a,b)}{q(s)},\qquad
  C=\frac{XY}{J}.
```

Write $`x,y,j,c`$ for their base-two logarithms. Expanding the alternating surprisal sum (29) gives $`c=x+y-j`$. For $`d\in\{+1,-1\}`$ set

```math
 R_d=\sum_{dx,dy,dj,dc>0} q(s,a,b)\,dc,\qquad
 B_d=\sum_{dy>0}q(s,b)\,dy .
```

The first sum ranges over triples and the second over pairs. Each condition in the first sum is required separately. Define $`A_d`$ in the same way as $`B_d`$, using $`x`$ and the $`SA`$ marginal. At the top node the only source is the pair. The joint observation therefore uses the original law,

```math
 (AB)_d=\sum_{s,a,b}P(s,a,b)\max\left(0,d\log_2\frac{P(s\mid a,b)}{P(s)}\right).
```

For each sign the four edges require $`R_d\le A_d,B_d`$ and $`A_d,B_d\le(AB)_d`$. Zero-mass events are omitted.

Here $`R_-`$ and $`B_-`$ are **magnitudes**. This is the split into nonnegative expectations with $`I_{\rm ccs}=R_+-R_-`$ and $`I(S;B)=B_+-B_-`$. There is no conditioning on acceptance. In particular $`B_d`$ can equally be summed over triples of the fit because the $`SB`$ marginal is fixed. Equation (30) leaves the averaging over $`s`$ implicit in its displayed sum. We use the full expectation indicated by self-redundancy, the author's [two-source implementation](https://github.com/robince/partial-info-decomp/blob/master/Iccs.m) and [Liardi et al., (87)–(90)](https://arxiv.org/pdf/2603.06678v3). The same interpretation applies throughout.

**Theorem 1.** For a relatively open nonempty set of full-support binary laws, both

```math
                       R_+>B_+,\qquad R_->B_-
```

hold. Thus even the edge from the antichain $`\{\{A\},\{B\}\}`$ to $`\{\{B\}\}`$ fails in both lattices. The two corresponding differences $`B_d-R_d`$ are strictly negative before subtraction. With the fit (31), the positive inequality alone refutes the quoted conjunction independently of any convention for the other lattice. We make no claim here for the alternative fit (32).

## 2. The fitting step

Here and below we use natural logarithms when maximizing entropy. For a positive table $`r`$ suppose

```math
 \log r(s,a,b)=u(s,a)+v(s,b)+w(a,b).
```

For any feasible $`t`$ sharing its pair marginals, summation gives $`E_t\log r=E_r\log r`$. Thus $`H(r)-H(t)=D(t\Vert r)\ge0`$, with strict inequality for $`t\ne r`$. Indeed on $`t_i>0`$ apply $`\log z\le z-1`$ to $`r_i/t_i`$, strictly unless the entries coincide. The resulting lower bound for the divergence is $`\sum_{t_i=0}r_i`$. This handles boundary competitors too.

For a binary table any real cell function is a linear combination of
$`1,s,a,b,sa,sb,ab,sab`$. Evaluation in increasing order of the number of ones solves for the coefficients successively with diagonal one. For $`\log r`$ the last coefficient, by successive first differences, is

```math
 \log \frac{r_{001}r_{010}r_{100}r_{111}}
                 {r_{000}r_{011}r_{101}r_{110}}.
```

Consequently equal parity products suffice for a positive table to be its own unique fit.

We record two facts for the neighborhood and general results. For any strictly positive observed law on finite alphabets the feasible set is nonempty and compact. Entropy is continuous with $`0\log 0=0`$, and strictly concave, so there is a unique maximum. Strict concavity follows from the negative second derivative of $`-x\log x`$ on the positive axis and the strict chord inequality from zero. A maximizer with zeros could be mixed with a fraction $`t>0`$ of the observed law. Each formerly zero coordinate contributes $`-tP_i\log t+O(t)`$ and the sum of all changes on positive coordinates is $`O(t)`$, contradicting maximality for small $`t`$. At the interior optimum the entropy gradient is perpendicular to every vector with zero pair marginals, since small displacements of either sign are feasible. The orthogonal complement of the kernel of the linear marginal map is the image of its transpose. Thus $`-1-\log q`$, and hence $`\log q`$, is a sum of pair functions as above.

The fitting map is continuous at every positive $`P`$. For $`P_n\to P`$, let $`q_n,q`$ be their fits. For large $`n`$, $`q+P_n-P`$ is positive and feasible for $`P_n`$. Hence $`H(q_n)\ge H(q+P_n-P)`$. Every cluster point of $`q_n`$ is feasible for $`P`$ and has entropy at least $`H(q)`$. Uniqueness and compactness imply $`q_n\to q`$.

## 3. Exact counterexample

Use lexicographic $`S,A,B`$ order and

```math
                 20P=(1,2,4,2,3,4,3,1).
```

Both parity products of counts are 24. Normalization cancels, so Section 2 gives $`q=P`$. The following ratios can be read directly from the counts. For example $`C=N n_{sa}n_{sb}n_{ab}/(n_s n_a n_b n_{sab})`$ for total $`N`$ and marginal counts $`n`$.

| SAB | count | X | Y | J | C | retained sign |
|---|---:|---:|---:|---:|---:|:---:|
| 000 | 1 | 2/3 | 100/99 | 5/9 | 40/33 | |
| 001 | 2 | 2/3 | 80/81 | 20/27 | 8/9 | − |
| 010 | 4 | 4/3 | 100/99 | 80/63 | 35/33 | + |
| 011 | 2 | 4/3 | 80/81 | 40/27 | 8/9 | |
| 100 | 3 | 14/11 | 120/121 | 15/11 | 112/121 | |
| 101 | 4 | 14/11 | 100/99 | 40/33 | 35/33 | + |
| 110 | 3 | 8/11 | 120/121 | 60/77 | 112/121 | − |
| 111 | 1 | 8/11 | 100/99 | 20/33 | 40/33 | |

Every ratio differs from one. In particular at 010 and 101 we have $`1<Y<C<X`$, contradicting even a weak positive upper bound by the smaller local information in Ince's (42). The reason is visible in $`c=y+(x-j)`$. Adding $`b`$ after $`a`$ *reduces* the positive change, so the overlap exceeds $`y`$. At 001 and 110 it makes the negative change less negative, so $`c<y<0`$.

The $`SB`$ counts in order are $`5,4,6,5`$. Summing with the indicated weights gives

```math
\begin{aligned}
 2^{20R_+}&=(35/33)^8, &2^{20B_+}&=(100/99)^{10},\\
 2^{20R_-}&=(9/8)^2(121/112)^3, &2^{20B_-}&=(81/80)^4(121/120)^6 .
\end{aligned}
```

Therefore

```math
 E_+=2^{20(R_+-B_+)}=\frac{370701844597161}{256000000000000}>1,
 \qquad
 E_-=2^{20(R_--B_-)}=\frac{640000000000}{442973513367}>1.
```

Even $`E_+/E_->1`$, so the ordinary signed inequality also fails here. All comparisons use integer arithmetic. To certify displayed bit values, for $`1<u\le2`$ put $`z=(u-1)/(u+1)`$. Integrating the geometric series for $`2/(1-z^2)`$ gives $`\ln u=2\sum_{k\ge1,\ k\text{ odd}}z^k/k`$. After degree 23 the error is at most $`2z^{25}/(25(1-z^2))`$. The checker divides bounds for each log by bounds for $`20\ln2`$ and tests inclusion inside one rounding interval.

Because the fit is continuous and all tests are strict, a neighborhood of the observed table has exactly the same accepted cells after refitting. Both excesses there are continuous and strictly positive after shrinking the neighborhood. This proves Theorem 1 in the entire seven-dimensional probability simplex, with the relative topology. No parity constraint is imposed on the nearby observations.

### An earlier example and a different edge

[Ince, Table 7](https://arxiv.org/pdf/1602.05063v3#page=24) has masses $`4,1,5`$ out of ten on $`000,001,111`$ in our order. Here $`A=S`$, so the $`SA`$ and $`SB`$ marginals already force the full table. Then $`x=j=1`$ bit and $`c=y`$ on support. The positive overlap equals $`B_+`$, precisely the positive terms Ince identifies. However, the $`001`$ event gives $`Y=1/3`$ and $`B_-=(\log_2 3)/10>0=(AB)_-`$. Since $`x=j>0`$ everywhere on support, $`R_-=0`$ too. The sequence $`0,(\log_2 3)/10,0`$ along this chain fails monotonicity in both directions. Ince prints the negative term as unique misinformation. Theorem 1 concerns the two lower comparisons with $`B`$.

## 4. What forces a binary failure?

**Proposition 2.** For full-support binary laws, write $`\rho_{UV}`$ for the Pearson correlation of the two bits. If $`R_d>B_d`$ for either sign, then

```math
 \rho_{SB}(\rho_{SB}-\rho_{SA}\rho_{AB})<0 .
```

In particular, only the more weakly correlated source in absolute value can suffer a violation of this kind. This is a necessary condition.

**Proof.** In the fit, the conditional odds ratio of $`S,B`$ given $`A=a`$ is constant in $`a`$. Indeed the $`SA`$ and $`AB`$ terms cancel in the four-cell log contrast in Section 2. In a positive two-by-two probability table the covariance equals its determinant, so its sign is the sign of the log odds ratio. The conditional covariances thus have one common sign, equal to that of their average. By total covariance this average is

```math
 \operatorname{Cov}(S,B)-
 \frac{\operatorname{Cov}(S,A)\operatorname{Cov}(A,B)}
      {\operatorname{Var}(A)} .
```

Here the two conditional means are affine in the binary variable $`A`$, with slopes given by covariance divided by its variance. Dividing by the standard deviations of $`S`$ and $`B`$ gives the second factor of the stated product. The pair moments agree with those of the observations.

For a cell $`s,b`$, the sign of $`y`$ is that of $`\operatorname{Cov}(S,B)`$ for $`s=b`$ and its opposite for $`s\ne b`$. This follows by subtracting the product law, whose residual table has zero row and column sums. The same rule applied conditionally gives the sign of $`j-x`$ from the conditional covariance. If the product in the proposition is nonnegative, either $`y`$ vanishes throughout, or on each selected cell $`d(j-x)\ge0`$. Hence $`dc=dy-d(j-x)\le dy`$. Summation over the subset of cells with $`dy>0`$ proves $`R_d\le B_d`$. Finally the strict reversal implies $`0<|\rho_{SB}|<|\rho_{SA}\rho_{AB}|\le|\rho_{SA}|`$. Interchanging sources proves the last assertion. $`\square`$

## 5. Where can the split jump?

The next statements concern finite alphabets of size at least two and positive observed laws. Continuity is relative to the probability simplex. Theorem 3 treats each sign separately. Theorem 4 gives a common path for both signs. Discontinuity of the signed quantity was already reported by [Rauh et al., p. 6](https://arxiv.org/pdf/2204.10982v2#page=6).

See also the [earlier report of a fixed-support jump](PRIOR_WORK.md#continuity). Here we identify exactly which positive laws have a jump for a given sign.

**Theorem 3.** For either fixed sign $`d`$, $`R_d`$ is lower semicontinuous. It is discontinuous at $`P`$ if and only if some fitted cell satisfies

```math
 dc>0,\qquad dx,dy,dj\ge0,\qquad \min(dx,dy,dj)=0.
```

**Proof.** Each summand is continuous where all four tests pass, and nonnegative everywhere with value zero where a test fails. This proves lower semicontinuity. A strict wrong sign persists in a neighborhood, and at $`c=0`$ the absolute value of the summand is bounded by $`q(s,a,b)|c|`$, which tends to zero. In the absence of any listed cell this proves continuity of the finite sum.

Conversely, fix a listed cell $`(s,a,b)`$. At least one of $`dx,dy`$ is positive since $`dc=dx+dy-dj>0`$. Choose a source $`U`$ whose individual test is tied if there is one, and otherwise choose either source. Let $`u`$ be its value at the cell. Multiply the fitted law by $`\exp(dt)`$ on the event $`(S,U)=(s,u)`$ and renormalize, for $`t>0`$, obtaining $`q_t`$. This adds only a pair term and a constant to the log law. Thus $`q_t`$ is its own fit. To realize it near the original observations, use $`P_t=P+q_t-q`$. This is a positive law for small $`t`$, tends to $`P`$, and has the same pair marginals as $`q_t`$, so its fit is exactly $`q_t`$.

The odds for the event $`S=s`$ conditional on $`u`$, and conditional on $`(a,b)`$, both acquire the factor $`\exp(dt)`$. The unconditional odds acquire the factor

```math
 1+(\exp(dt)-1)q(u\mid s),
```

strictly between $`1`$ and $`\exp(dt)`$. Thus each of the chosen individual and joint tests that was tied becomes strict in direction $`d`$. All other tests were strict and persist. This formerly zero summand tends to $`q(s,a,b)dc>0`$. No other summand can have a compensating downward jump by lower semicontinuity. $`\square`$

In particular, at $`S\perp B`$ the criterion for the positive sign is the existence of a cell with

```math
 q(s)\le q(s\mid a,b)<q(s\mid a).
```

For the negative sign both comparisons reverse. Indeed $`y=0`$ and $`c=x-j`$. At such a point $`B_+=B_-=R_+=R_-=0`$. Along the tilt proving a jump the relevant $`B_d`$ is positive and tends to zero. The individual ratio $`R_d/B_d`$ is therefore unbounded. Along this path a one-sided limit exists for each overlap. Indeed every fitted ratio is a rational function of $`\exp(dt)`$ with positive denominator near $`t=0`$. The sign of its difference from one is constant for all sufficiently small $`t>0`$, including the case of an identically vanishing difference.

## 6. Both ratios can diverge together

**Theorem 4.** Suppose $`S\perp B`$ at a positive law $`P`$. Define the table

```math
 M(s,b)=\sum_a P(a,b)P(s\mid a).
```

If $`M=P_{SB}`$, both split overlaps are continuous and zero there. If $`M\ne P_{SB}`$ and either $`S`$ or $`B`$ is binary, there is a path of positive laws tending to $`P`$ along which both $`R_+`$ and $`R_-`$ stay bounded away from zero, while both $`B_+`$ and $`B_-`$ are positive and tend to zero. In particular, for every $`K>0`$ both $`R_d>K B_d>0`$ hold together on nonempty relatively open sets arbitrarily close to $`P`$ in this second case.

**Proof.** When $`M=P_{SB}`$ the positive table $`P(a,b)P(s\mid a)`$ is feasible and has a pairwise log expansion. Thus it is $`q`$, so $`j=x`$ and $`c=0`$ everywhere. Theorem 3 applies. Conversely if $`M\ne P_{SB}`$ the fit cannot have $`S\perp B\mid A`$, since that would force this same table.

First let $`S`$ be binary. Write $`m=q(S=1)`$. From the log expansion,

```math
 \log \frac{q(1\mid a,b)}{q(0\mid a,b)}=\alpha_a+\beta_b
```

with nonconstant $`\beta`$. At a minimum $`b_*`$ of $`\beta`$ one has $`q(1\mid a,b_*)<q(1\mid a)`$ for every $`a`$, by strict increase of the logistic function and positive mixing weights over $`b`$. The average over $`a`$ conditional on $`b_*`$ of the left side equals $`m`$. It cannot equal $`m`$ for every $`a`$, since then every $`q(1\mid a)>m`$. Thus for some $`a_*`$

```math
 m<q(1\mid a_*,b_*)<q(1\mid a_*).
```

This gives the positive cell and its $`S=0`$ complement gives the strict reversed inequalities. Tilt on $`(S,B)=(1,b_*)`$ by $`\exp(t)`$ as in Theorem 3. The $`B`$ test becomes positive for the first cell and negative for the second, by complementation. The other three tests on each cell are strict already.

Next let $`B`$ be binary with arbitrary $`S`$. The ratio $`q(s\mid a,1)/q(s\mid a,0)`$ has the form $`k_a v_s`$ with $`k_a>0`$ by the pairwise log expansion. The positive $`v_s`$ are nonconstant by conditional dependence. Choose $`s_*`$ minimizing $`v_s`$. Since the ratios average to one under $`q(s\mid a,0)`$ for every $`a`$, the minimum is strictly less than one. Hence for every $`a`$

```math
 q(s_*\mid a,1)<q(s_*\mid a)<q(s_*\mid a,0).
```

The outer expressions each average to $`m=q(s_*)`$ using their own $`q(a\mid b)`$. Neither can be constant in $`a`$, since then all middle terms would be on one strict side of their mean $`m`$. Choose an $`a`$ with left expression above $`m`$ and possibly another $`a`$ with right expression below $`m`$. The first gives the positive cell at $`b=1`$, the second the negative cell at $`b=0`$. Tilt on $`(s_*,1)`$ by $`\exp(t)`$. The conditional probability at $`b=1`$ of $`s_*`$ increases past the new marginal, while at $`b=0`$ it remains at $`m`$ below the new marginal. Again the remaining tests are strict.

In both cases, take the observed path $`P_t`$ of Theorem 3. Each selected cell contributes a strictly positive limiting magnitude. Each single-source magnitude is positive for $`t>0`$ sufficiently small and tends to zero by continuity of the positive and negative parts. The strict comparisons persist on open neighborhoods by lower semicontinuity of $`R_d`$ and continuity of $`B_d`$. $`\square`$

**Existence even for three bits.** For bits, $`M(1,1)-P(S=1)P(B=1)`$ equals $`\operatorname{Cov}(S,A)\operatorname{Cov}(A,B)/\operatorname{Var}(A)`$ by the same affine regression as in Proposition 2. Take independent fair $`S,B`$ and let

```math
 P(A=1\mid s,b)=\tfrac12+\epsilon(s+b-1),\qquad 0<\epsilon<\tfrac12 .
```

This has full support and each covariance with $`A`$ equals $`\epsilon/4`$ by independence. Thus no finite multiplicative bound on either split overlap by the corresponding single-source term is possible, even simultaneously for binary variables.

For a concrete path take $`\epsilon=3/10`$. Complementing all three bits preserves the probabilities and interchanges the two parities. Thus $`q=P`$. At $`(s,a,b)=(1,1,1)`$ the probabilities in the positive criterion are $`1/2<8/13<13/20`$. Complementing just $`s`$ gives the negative criterion at $`(0,1,1)`$. Multiply the cells with $`(S,B)=(1,1)`$ by $`1+1/n`$ and normalize. This is the tilt in the proof, so the fit still equals the observation. [The numerical illustration](checks/jump.py) uses three values of $`n`$ and exact signs.

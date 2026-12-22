# Best choice with the total removed

## 1. The Dirichlet theorem

Write $p(n,a)$ for the optimal probability of choosing the largest component of a symmetric Dirichlet vector of length $n$, with shape $a>0$ per coordinate, observed sequentially without recall. Ties have probability zero. Let $T=na$, $R=\min(n,T)$. Let $v_n$ be the independent continuous full-information value. We use the independent-problem proof and the certified constant in [the earlier page on uniform spacings, §§4 and 6](../largest-spacing-best-choice/proof.md),
\[
  0\le v_n-v\le 1/n,\quad 0.5801642<v<0.5801643,\qquad
  v=e^{-c}+(e^c-1-c)\int_c^\infty e^{-x}\,dx/x,
  \quad \int_0^c(e^x-1)\,dx/x=1.
\]

**Theorem A.** As $n\to\infty$ the following hold.

1. For $T\to\infty$, $p(n,a)\to v$. Uniformly for $R\ge2$,
\[
  0\le p(n,a)-v_n=O(\log R/\sqrt R).
\]
In particular the error from $v$ is $O_a(\log n/\sqrt n)$ for every fixed shape.
2. For $T\to\theta\in(0,\infty)$, $p(n,a)\to W(\theta)$, where $W$ is the optimal probability for the largest jump of a gamma process of duration $\theta$ observed in time order with jumps divided by the final total. Equivalently give the $\mathrm{PD}(0,\theta)$ masses independent uniform times in $[0,1]$. This time labelling specifies the order even though there is no first jump. Section 4 gives an integral equation and an optimal rule.
3. $W$ is continuous and strictly decreasing, with $W(0+)=1$ and $W(\infty)=v$. The same estimate $O(\log\theta/\sqrt\theta)$ holds at infinity. For $T\to0$, $p(n,a)\to1$. Consequently $p(n,a)-W(T)\to0$ along **every** sequence, and $p(n,a)\to v$ iff $T\to\infty$.

## 2. A comparison uniform in shape

All gammas have rate one. By the change of variables to sum and fractions (Jacobian sum to power $n-1$), independent $\Gamma(a)$ draws give a Dirichlet vector independent of the $\Gamma(T)$ sum. Thus the player can generate a private sum and simulate any independent rule, so $p(n,a)\ge v_n$. Private randomization cannot improve a supremum, by conditioning on the seed. In fact for $n\ge2$ the inequality is strict. Override the simulated optimal policy on a first fraction above $1/2$. This wins surely there, and on a positive-probability subset the private sum is so small that the independent rule would reject (its first cutoff is positive).

For the converse let $m=n-i+1$ at draw $i$, $b_i=ma$, and let
\[
 B_i\sim{\rm Beta}(a,(m-1)a),\quad Q_i\sim\Gamma(b_i),\quad G\sim\Gamma(T)
\]
be mutually independent, with $B_n=1$. Put
\[
 R_i=G\prod_{j<i}(1-B_j),\quad X_i=R_iB_i,\quad E_i=Q_iB_i,\quad Y_i=Q_i(1-B_i).
\]
By the same two-gamma change of variables and induction, $X$ is an independent gamma sample and $X/G$ is Dirichlet. The $E$ coordinates are another independent gamma sample, independent of all the $Y_i$, which are mutually independent with $Y_i\sim\Gamma((m-1)a)$ for $i<n$ and $Y_n=0$. Given $E_i$ the independent player can simulate $B_i=E_i/(E_i+Y_i)$ online and hence all fractions. With $I,K$ the respective winning indices of $X,E$,
\[
 p(n,a)-v_n\le\Pr(I\ne K).
\]
The auxiliary $G$ need never be observed.

Here are explicit estimates. Suppose $R\ge2$, let $L=2\log R$ and take
\[
 d=\begin{cases}2\log(1+R^2)&a<1,\\
 2\sqrt{aL}+2L&a\ge1,\end{cases}
 \quad b=a+d,\qquad H=e^2(1+d+\sqrt b).
\]
Discard either maximum above $b$ at total cost at most $2/R$. For $a<1$ use $\mathbb E(e^{X_i/2}-1)=2^a-1\le a$ and Markov. For $a\ge1$, $\log\mathbb E e^{t(X_i-a)}\le at^2/(2(1-t))$ for $0<t<1$. At $t=d/(a+d)$ the exponent after the tail bound is $-d^2/(2(a+d))\le-L$.

Let $Z$ be one independent gamma sample. Conditional on all other entries and on $i$ winning, the gap in **logarithms** above the runner-up has probability at most $Hh$ of being $\le h$ with $Z_i\le b$, $h\ge0$. Indeed the density of $\log Z_i$ is proportional to $\exp(au-e^u)$. At any $u\le\log b$ its ratio to its upper tail is at most $H$. On the next interval of length $\ell=1/(1+d+\sqrt b)$ the log density changes from its starting value by at least $-d\ell-b\ell^2\ge-2$, using $e^w-1-w\le w^2$ for $0\le w\le1$. Integrate the density bound over the clipped gap interval, using the tail at the runner-up as denominator. The estimate holds with independent auxiliary variables fixed. Also, conditional on $i$ winning, the other entries are jointly stochastically bounded above by fresh independent gammas. Given the winning value they have independent upper truncations, so this follows by quantile coupling and mixing.

If $I\ne K$, the two log gaps sum to at most
$\log(R_I/Q_I)+\log(Q_K/R_K)$ by comparing each winner to the other. Hence at least one gap is bounded by its corresponding term. For $I=i$ we have $R_i=X_i+\sum_{j>i}X_j$. Discard $Q_i<b_i/2$ at conditional cost at most $4/b_i$ by Chebyshev. On the cap event the positive part of the first term is at most
\[
 \frac{2}{b_i}\left[d+\left(\sum_{j>i}X_j-(m-1)a\right)_++(b_i-Q_i)_+\right].
\]
This bound uses only the other $X$'s and independent $Q_i$. Its conditional expectation given $I=i$ is at most $2(d+2\sqrt{b_i})/b_i$ by stochastic domination and the gamma variances.

For $K=i$, $R_i=G\prod_{j<i}Y_j/(E_j+Y_j)$ is stochastically **larger** than its unconditional $\Gamma(b_i)$ law given $K=i$, by the same truncation comparison. Discard $R_i<b_i/2$ at conditional cost at most $4/b_i$. The analogous bound is
\[
 \frac{2}{b_i}\left[d+(Y_i-(m-1)a)_++(b_i-R_i)_+\right],
\]
again independent of the winning coordinate before conditioning, with the same conditional expectation bound. Applying the gap estimate before averaging, we obtain
\[
 \Pr(I\ne K)\le \frac2R+
 \frac2n\sum_{m=1}^n \min\left(1,\frac{4+2Hd}{ma}+\frac{4H}{\sqrt{ma}}\right).
 \tag{1}
\]
For $m\le n/R$ use 1. For the remainder the reciprocal sum is at most $1+\log R$ and the inverse square root sum at most $2\sqrt n$. Since $H,d=O(\sqrt{\max(1,a)}\log R)$ and $T=R\max(1,a)$, the bound is $O(1/R+\log^3 R/R+\log R/\sqrt R)$, as claimed.

Finally for $T\to0$, the expected sum of squares of the fractions is $(1+a)/(1+T)$ by beta moments. The largest fraction dominates that sum. Stopping above $1/2$ proves the assertion.

## 3. The gamma experiment

Use a Poisson process of pairs $(t,x)$ on $(0,1)\times(0,\infty)$ with intensity
\[
 \theta\,dt\,\nu(dx),\qquad \nu(dx)=e^{-x}dx/x,\qquad E_1(x)=\nu((x,\infty)).
\]
Write $S$ for the sum of sizes. The sum over any time interval of length $l>0$ is $\Gamma(\theta l)$ by the Poisson Laplace functional and $\int(1-e^{-\lambda x})\nu(dx)=\log(1+\lambda)$ (differentiate in $\lambda$). Sums on disjoint intervals are independent. The total is positive and finite, all sizes are distinct and the two largest exist almost surely. This follows from the infinite intensity at zero, finite intensity above any positive cutoff and diffuse size measure. Times are likewise distinct, and are independent uniforms given the ordered sizes. Dividing sizes by $S$ gives a random atomic probability measure independent of $S$, by the gamma change of variables on every rational partition. These partitions determine the measure, hence also its atoms. We use this gamma construction as the definition of $\mathrm{PD}(0,\theta)$ for the ranked weights. The argument applies on every subinterval with time rescaled to unit length.

A play can use the entire history of the normalized measure through the present time. A win requires stopping at an atom. We allow never stopping (a loss), and can ignore nonrecords. One can equivalently work with measurable decisions on the time, the observed prefix including the atom, and an optional independent seed. For a positive outside level $r$ imposed on normalized size, there are at most $\lfloor 1/r\rfloor$ atoms above it, which can be inspected successively at stopping times. A stopping time for the natural observation filtration can only win at such an atom, with its decision there measurable from the stopped prefix (or a version thereof). To see the prefix assertion directly, one may use raw canonical histories. The indicator of having stopped by time $t$ is constant on paths with equal histories through $t$, and whether one stopped strictly before $t$ is tested at rational times. A measurable consistent extension of a prefix puts all remaining mass at a single later time. Equivalently one may draw a fresh normalized gamma process on the remaining interval and scale it to that mass. For a completed or right-continuous filtration the upper bound also follows by giving the raw total and raw jumps. At each successive raw jump above $1/j$, $j$ a positive integer, the rounded-time argument of §10 applies verbatim with the positive gamma densities for remaining increments. It gives a decision measurable from the raw stopped prefix and total up to a null set. These countably many lists cover all jumps. The conditional calculation below allows this extra information. In particular all upper bounds below also allow guesses at other times, which simply cannot win against $r$. At outside level zero, discarding wins of size $\le r$ costs at most the probability that the largest mass is $\le r$, tending to zero. This also permits taking the supremum using only positive cutoffs.

We will use Poisson insertion (the Mecke formula). An expectation summed over atoms can be computed by integrating the contribution of a distinguished atom against the intensity, leaving an independent copy of the process for all other atoms. On a finite-intensity region this is the Poisson count formula $k\Pr(N=k)=\mathbb EN\,\Pr(N=k-1)$ and independent sampling of positions, conditioning also on the exterior. Exhaustion gives the formula for nonnegative or absolutely integrable sums.

At an inserted atom $(t,x)$, let $P$ denote the point configuration strictly before it and $Y$ the sum strictly after it. Conditional on $P,x,Y$, the future fractions within $Y$ are independent of these data and have the normalized law with parameter $s=\theta(1-t)$. This conditioning supplies all observations through the atom. It applies under insertion also when we restrict to being at a record or impose any earlier decisions based on observed prefixes, since these tests use only $P,x,Y$. This is the conditional argument used below at random candidate times. In particular the normalized player's value is the same if raw jumps and the exact total are given, by independence of the total.

For parameter $s>0$ write $M_s$ for the largest normalized size, and set
\[
 A_s(r)=\Pr(M_s\le r),\quad U_s(r)=\sup\Pr(\text{select }M_s>r),\qquad W(s)=U_s(0).
\]
The expected number of masses in $dz$ is
\[
 s(1-z)^{s-1}\,dz/z,\qquad 0<z<1.                 \tag{2}
\]
Indeed insert a jump $x$, take the rest total $Y\sim\Gamma(s)$, and change variables to $z=x/(x+Y)$ and $x+Y$. Conditional in this intensity formula on $z$, the other masses are an independent normalized gamma process multiplied by $1-z$, with the inserted time uniform. This proves atomlessness of $M_s$. Its law charges every open subinterval of $(0,1)$. Prescribe one positive mass in the interval and split the rest into finitely many smaller positive masses. Insist on the indicated counts in small neighborhoods of those raw sizes, no other jumps above a sufficiently small cutoff, and a sufficiently small sum below it. This has positive probability by independence, finite intensities and the vanishing expectation of the small sum. In particular $A_s$ is strictly increasing there.

## 4. Bellman equation and the limit at finite concentration

Here is an explicit integral equation. Set $A_\theta(r)=1$, $U_\theta(r)=0$ for $r\ge1$. For $0<r<1$ take $P$ as above, let $L$ and $B$ be its total and largest size, and independently $Y\sim\Gamma(s)$, with $s=\theta(1-t)$. Define
\[
 {\cal K}_{\theta,r}(f)=\theta\int_0^1dt\int\nu(dx)\,
 \mathbb E\left[{\bf1}_{B\le r(L+x+Y)<x}\, f_s(x/Y)\right].
\]
Then
\[
  A_\theta(r)=1-{\cal K}_{\theta,r}(1),\qquad
  U_\theta(r)={\cal K}_{\theta,r}(\max(A,U)).              \tag{3}
\]
The joint law needed for $P$ is fully specified by the Poisson intensity. For instance $\mathbb E[e^{-\lambda L}{\bf1}_{B\le b}]=\exp[-\theta t(E_1(b)+\int_0^b(1-e^{-\lambda x})\nu(dx))]$ for $b>0$. The indicator singles out the first atom above the outside level. Stopping wins with conditional probability $A_s(x/Y)$, passing gives $U_s(x/Y)$ by the conditional argument in §3. The player can compute $x/Y$ from the current fraction and the residual mass after it. Since $x/Y>r/(1-r)$, reciprocal levels drop by more than one. Thus (3) is a finite-depth recursion at every $r>0$, proving measurability, optimality and uniqueness there by induction. Also $0\le W(\theta)-U_\theta(r)\le A_\theta(r)$ by comparing any fixed rule in the two games.

For continuity it is convenient to couple all intensities on points $(t,y)$ of intensity $dt\,dy$, using raw sizes
\[
 x_\theta(y)=E_1^{-1}(y/\theta).
\]
These are strictly increasing in $\theta$ and preserve size order. On a compact parameter interval the sizes are dominated by the summable sizes at the upper end, so the raw and normalized lists vary continuously in $\ell^1$ almost surely. It follows that $A$ is jointly continuous for $s,r>0$. So is $U$. Indeed in (3) use the coupled first atom over the level, or zero contribution if there is none. Its identity is locally unchanged almost surely at the limiting parameters, by absence of ties with the level and summability. Induct on $r\ge1/k$, using bounded convergence and continuity at the next larger argument in (3). At $r=1$ use $U\le1-A$. Continuity of $W$ follows by the outside-level bound locally uniformly, since $A_s(r)\le\Pr(\text{size-biased mass}\le r)=1-(1-r)^s$ by (2).

For each $s>0$ there is a unique
\[
 q(s)\in(0,1),\qquad A_s(q(s))=U_s(q(s)).
\]
Indeed $U_s$ is nonincreasing by using fixed policies, positive below one by taking the first jump over $\max(r,1/2)$, and approaches $W(s)>0$ at zero. Moreover for $r\ge1/2$ it equals $1-A_s(r)$ because at most one jump can exceed $r$. Joint continuity and strict crossing give continuity of $q$. We have $q(s)\to1$ as $s\downarrow0$ by the size-biased bound and the formula above $1/2$. Set $q(0)=1$. Thus $q$ is bounded away from zero on every bounded time range.

An optimal rule takes the first record satisfying
\[
                    x\ \ge\ q(\theta(1-t))\,Y.            \tag{4}
\]
For a positive outside record also require it be beaten. This follows from (3). For zero, eligible atoms are almost surely finite. In the first half the remaining sum is bounded below by the second-half sum, and in the second half records must beat the first-half maximum. There is no equality in (4) by insertion. Hence as the imposed record decreases to zero, the first qualifying record (or absence of one) eventually agrees with the zero-level rule. Bounded convergence proves optimality.

**Convergence of the discrete games.** Couple $T_n=na_n\to\theta>0$ as above. The normalized masses of the $n$ equal time blocks have the desired Dirichlet law. The largest block contains the largest jump with probability tending to one. Indeed isolate a finite list including the two largest limiting jumps, leaving an arbitrarily small total remainder. Their times eventually lie in distinct blocks, and $\ell^1$ continuity plus the strict top gap proves the claim. Given the block masses we can simulate each internal path on arrival by independent rescaled normalized gamma processes by §3. Thus the block player can choose the block of a continuous rule's stop. This proves $p(n,a_n)\ge W(T_n)-o(1)$.

For both directions at once use the **optimal** discrete recursion. Write $A_{n,a},U_{n,a}$ for the corresponding outside-level functions. We claim
\[
 (A_{n,a_n}(r_n),U_{n,a_n}(r_n))\longrightarrow(A_\theta(r),U_\theta(r))
 \quad\text{if }r_n\to r>0.
\]
The first assertion follows from convergence of the block maximum. For the second, the discrete analogue of (3) takes the expectation at the first block of mass $z>r_n$, say number $i$, of
$\max(A_{n-i,a_n}(z/y),U_{n-i,a_n}(z/y))$, with $y$ the later mass, using payoff one for $i=n$ and zero for no crossing. This is exact by the independent Dirichlet proportions of the remaining vector. Induct first for levels $r_n\ge1/k$, starting at $k=1$. With probability one there is no limiting atom exactly at $r$. The first crossing eventually corresponds to the first limiting atom over $r$, or there is eventually no crossing, by isolating a finite list as before. In the former case $i/n\to t\in(0,1)$, $n-i\to\infty$, $(n-i)a_n\to\theta(1-t)$, and $z/y$ converges to the ratio in (3). To see convergence of the later mass, isolate any larger finite list and then let its omitted mass tend to zero. The new ratio is above $1/(k-1)$ for $k>1$. Apply the sequential induction hypothesis path by path to these numerical arguments and then bounded convergence. This proves the claim since any fixed positive limiting level eventually permits some $k$. Now sandwich $p(n,a_n)$ between $U_{n,a_n}(r)$ and $U_{n,a_n}(r)+A_{n,a_n}(r)$ and let $r\downarrow0$.

The endpoint at infinity and its rate follow by taking $a=\theta/n$, $n\to\infty$ in (1), with $R=\theta\ge2$. The endpoint at zero follows by stopping above $1/2$ and (2).

## 5. Why increasing concentration strictly hurts

We prove the sign by varying the raw jump sizes while keeping their order fixed. The policy is held fixed during this variation, so no derivative of the optimal boundary is required.

Fix $\theta>0$, write $u=\log\theta$, and freeze the deterministic cut $b(t)=q(\theta(1-t))$ for all experiments. Let $F(w)$ be the success probability of the first record with raw size at least $b(t)$ times the later total at intensity $e^w$. Then $W(e^w)\ge F(w)$, with equality at $u$. We prove $F'(u)<0$.

Use the coupling of §4, writing $x_w=E_1^{-1}(y/e^w)$ in this section only. Set
\[
 l(x)=e^x E_1(x)=\int_0^\infty\frac{e^{-z}}{x+z}\,dz .
\]
Then $\partial_w x_w=x_w l(x_w)$, $l$ is strictly decreasing and $|x l'(x)|=1-xl(x)\le1$. Also $xl(x)$ is increasing by the integral representation. For a fixed time $t<1$ write $Y_w$ for the sum of later sizes, $p_j=x_{w,j}/Y_w$ for the corresponding proportions. We may differentiate $Y_w$ termwise locally almost surely. The derivatives are bounded by the derivatives at the upper end of the compact interval, whose sum has finite expectation by integrating $xl(x)$ against the size intensity ($\int_0^\infty E_1(x)\,dx=1$).

For an inserted point at $t$, the test in the common $y$ coordinate is $y\le C_w$ where
\[
 C_w=e^w E_1(b(t)Y_w),\qquad
 C'_w=e^w e^{-b(t)Y_w}\Big[l(b(t)Y_w)-\sum_j p_j l(Y_w p_j)\Big].      \tag{5}
\]
On a compact $w$ interval the absolute derivative is bounded by a constant times $1+\sum p_j|\log p_j|$ since $b$ stays bounded away from zero. This bound has uniformly bounded second moment over $w$ and $t<1$. Indeed Jensen and (2) bound the squared entropy in expectation by
$\int_0^1 \log^2 z\,s(1-z)^{s-1}\,dz$, $s=e^w(1-t)$. Split at $1/2$, bounding the density on the left by $2s$ and the logarithm on the right by $\log 2$. Thus $(C_{u+h}-C_u)/h$ has uniformly bounded $L^2$ norm on the product of time and probability, by averaging the derivative.

Here is the differentiation of the payoff. At the insertion time consider the following factors.

* $D_h(t,y)$ indicates that the atom is a record and no earlier record has passed the test at parameter $u+h$.
* $Z(t,y)$ is the indicator that the atom beats all later ones, minus the indicator of winning with the later policy at parameter $u$, with this atom as outside record. Size comparisons are parameter independent. On the event of interest the earlier sizes are below the inserted size.

One has the signed-integral identity
\[
 F(u+h)-F(u)=\int_0^1\mathbb E\int_{C_u}^{C_{u+h}}D_h(t,y)Z(t,y)\,dy\,dt.       \tag{6}
\]
Indeed on each path replace the old tests by the new ones from earliest to latest. Only records qualifying in at least one policy need be considered, a finite set by the two-half argument. Each change contributes the difference of the two acceptance indicators times the factors above, since earlier tests are new and later tests old. Apply insertion to the sum. Absolute integrability follows from (5) since the expected count of changed tests even without the record condition is at most $\int_0^1\mathbb E|C_{u+h}-C_u|\,dt$.

At $y=C_u$, the inserted size is $b(t)Y_u$. For almost every configuration and time, the two factors converge to $D_0(t,C_u)$ and $Z(t,C_u)$ as $(h,y)\to(0,C_u)$. To verify this, the past has no size equal to the inserted size and no exact test tie after inserting that point. For the latter use insertion again for an earlier atom, whose size has a density and whose later sum including the distinguished point is fixed independently of that earlier size. Only finitely many earlier atoms could qualify locally, since the inserted size bounds their later totals below and the sizes are summably dominated. For the future, no proportion equals $b(t)$ by (2), and changes of the outside record nearby affect only comparisons with finitely many positive sizes. Subsequent tests use no earlier sizes. These arguments also cover the possibility of no acceptance. Divide (6) by $h$, parametrizing the inner segment linearly. Almost sure convergence and the $L^2$ bound give
\[
 F'(u)=\int_0^1\mathbb E[D_0(t,C_u)\, Z(t,C_u)\, C'_u]\,dt.             \tag{7}
\]

**The conditional sign.** Fix $t\in(0,1)$ and condition on the past and $Y=Y_u$. Now $D_0$ is fixed and the future proportions have the normalized law of parameter $s=\theta(1-t)$. Put $r=b(t)=q(s)$. The future policy in $Z=Z(t,C_u)$ is optimal with outside level $r$, since the cut uses the remaining duration. Thus
\[
 \mathbb E[Z\mid P,Y]=A_s(r)-U_s(r)=0.
\]
The key strict inequality under this same conditioning is
\[
 \mathbb E\left[ Z\sum_j p_j l(Yp_j)\mid P,Y\right]>0.             \tag{8}
\]
Subtract $l(Yr)$ inside the weighted average, which does not change the expectation. Use (2), distinguishing a mass $z$ at a uniform time with all other masses distributed as $(1-z)$ times a fresh normalized process of the same parameter $s$.

* For $0<z<r$ the distinguished mass cannot win against $r$. The mean stop indicator is $A_s(r/(1-z))$. The mean future win indicator is at most $U_s(r/(1-z))$. Indeed a player on the fresh process can insert this known mass at its known time, multiplying each actual observation by $1-z$, and reproduce the original continuation decisions online. Choosing the inserted mass yields no win. The time is independent and can be simulated. Hence the conditional mean difference is strictly positive by strict crossing. Also $l(Yz)-l(Yr)>0$.
* For $z>r$ the stop indicator vanishes, the difference is nonpositive and the multiplier $l(Yz)-l(Yr)$ is negative.

The intensity weighted by $z$ gives positive measure to the first interval, proving (8). Integrability after subtraction follows from the same log bound as in (5). The computation uses the intensity disintegration of the **normalized future**, so revealing the distinguished mass leaves the same concentration on the remaining time domain.

Equations (5), (7) and (8) give $F'(u)<0$ provided there is positive probability of reaching the test as a record. For fixed $t,Y>0$ require the whole past total to be below $Y\inf b$. This has positive probability by the gamma density, prevents any previous acceptance and makes the inserted atom a record. Thus the inequality is strict.

At every $u$, $W(e^{u-h})\ge F(u-h)>F(u)=W(e^u)$ for all sufficiently small $h>0$. A continuous function with this property is strictly decreasing. On any closed interval a maximum cannot occur anywhere except its left endpoint, by the strict left improvement. This finishes the monotonicity proof. The last assertions in Theorem A now follow by subsequences in the compactified range $[0,\infty]$ and the strict endpoint separation.

## 6. Certified values of the gamma curve

The default run of [check.sh](check.sh) gives [these outward bounds](checked.txt).

| $\theta$ | strict lower | strict upper |
|---:|---:|---:|
| $1/4$ | 0.987011 | 0.987482 |
| $1/2$ | 0.964136 | 0.964971 |
| $1$ | 0.923564 | 0.924940 |
| $3/2$ | 0.892899 | 0.894691 |

### Reduction of the integrals

Write $s=\theta(1-t)$, $k=\theta-s$, $r=Y/x$ (the **reciprocal** of the argument in (3)). Let $G_s(r)=(A_s(1/r)-U_s(1/r))_+$. Unroll the maximum in (3) as continuation plus the positive gain. For a positive outside level this gives the expected sum of gains at all records above that level on the **unstopped** path. Indeed the remaining continuation applies exactly the same recursion to the next record with the new outside constraint, terminating in finitely many steps. Let the outside level decrease to zero and apply monotone convergence. Under insertion a jump $x$ is a record with probability $\exp(-k E_1(x))$ independently of its future, giving
\[
 W(\theta)=\int_0^\theta ds\int_0^\infty \frac{e^{-x-k E_1(x)}}{x}\,
 \mathbb E_{Y\sim\Gamma(s)}G_s(Y/x)\,dx.                       \tag{9}
\]

For $0<s\le 3/2$ the gain equals 1 on $[0,1]$, vanishes on $[2,\infty)$, and on $1<r\le2$ is
\[
 G_s(r)=(1-2h_s(1-1/r))_+,\qquad
 h_s(z)=s\int_0^z\frac{w^{s-1}}{1-w}\,dw
       =z^s\left(1+\sum_{j\ge1}\frac{s}{s+j}z^j\right).
\]
Indeed $h_s$ is the probability of a jump above $1/r$ by (2) in the at-most-one range. At fixed $0<z\le1/2$ its log derivative in $s$ is at most $\log z+\sum_{j\ge1}z^j/j=\log(z/(1-z))\le0$, by termwise differentiation. At $s=3/2,z=1/2$ even the first five terms (including 1) give $h_s>1/2$ by squaring. Hence $q(s)\ge1/2$ by strict crossing. This proves the description and shows that $G$ increases weakly in $s$ and decreases weakly in $r$. At $s=0$ use the right limit, 1 up to and including $r=1$ and 0 beyond.

Set $D(x)=\int_0^x(1-e^{-u})\,du/u$. Use $E_1(x)=D(x)-\gamma-\log x$, where $\gamma$ is Euler's constant. For example integration by parts gives $\Gamma'(1)=\lim_{x\downarrow0}(\log x+E_1(x))=-\gamma$ by the Euler gamma product, and differentiation gives the identity. Set $J_\theta(s)=e^{\gamma(\theta-s)}/\Gamma(1+s)$. Substituting $Y=xr$ in (9) gives for these parameters
\[
 \int_0^\theta J_\theta(s)\,ds\int_0^\infty x^{\theta-1}dx
 \int_0^2 e^{-(1+r)x-kD(x)}G_s(r)\,d(r^s).                    \tag{10}
\]
Here $d(r^s)=s r^{s-1}dr$ for $s>0$. The product
\[
 \log(e^{\gamma s}\Gamma(1+s))=\sum_{j=1}^\infty (s/j-\log(1+s/j))
\]
is nonnegative and increasing, so $J_\theta$ decreases and is below 5. For $x>(5/2)^4>39$ the contribution is below $10^{-10}$ by bounding it by $(3/2)\cdot5\cdot 3\int_{39}^\infty x e^{-x}\,dx$ (use $e>5/2$).

### Enclosure algorithm

Run from this directory with

~~~sh
systemd-run --user --scope -q -p MemoryMax=8G bash check.sh
~~~

The default meshes in [tables.py](tables.py) and [bounds.cpp](bounds.cpp) are $N=4096,M=1024,L=128$.

* On $x$ intervals with endpoints $(j/L)^4$, $0\le j\le5L/2$, integrate against $x^{\theta-1}dx$. For fixed $r,s$ the exponential in (10) is convex in $x$ since $D'(x)=\int_0^1 e^{-ux}du$ is decreasing. For the lower sum put interval mass at its weighted mean. For the upper sum split the same mass between the endpoints preserving that mean. These are Jensen and the secant bound. The factors $e^{-x}$ are absorbed into the node weights. The lower bound is strict by strict convexity.
* On $s$ cells of width $1/N$ multiply the lower sum by $J_\theta$ at the right endpoint and $e^{-kD(x)}$ at the left endpoint. Reverse these for the upper sum. On $r$ cells of width $1/M$, $e^{-rx}$ uses the right endpoint below and left above.
* On $0\le r\le1$, $G=1$ and the probability measure $d(r^s)$ shifts stochastically upward with $s$. For decreasing integrands take the right $s$ endpoint below, the left above, then use differences of the endpoint CDFs on each $r$ cell. At $s=0$ put all mass in the first cell. On $1\le r\le2$, the density $s r^{s-1}$ increases in $s$. Use the left $s$ endpoint below and right above for both these increments and $G_s$, evaluating $G_s$ at right $r$ endpoints below and left above. In the series for $h_s$ the omitted tail in parentheses past term 24 is between 0 and $z^{24}$ since $z\le1/2$.
* All table entries are sent as integer endpoints in units $1/Q$, $Q=2^{48}$. The C++ sums use unsigned integers with floor or ceiling after products or dot products. Increments are enclosed by subtraction clipped below at zero. Grid powers and exponentials are generated by multiplying enclosed step factors. For example the $s$ update multiplies $e^{-kD}$ by $e^{D/N}$, and the old gain at the right $r$ endpoint and updated gain at the left implement the indicated bounds. The final division includes $1/N$. One extra millionth above covers the tail. For overflow checks, factors read are below $10Q$, power endpoints for $r^s$ below $4Q$, and the $e^{-rx}$ table entries at most $2Q$ (step at most $Q+2$, at most 8192 steps with rounding). All bounds on increments are below $4Q$. Thus even 8192 products in the inner sum total below $2^{113}$. Scalar products of two 64-bit integers fit in 128 bits, with room for rounding here since the factors are bounded as above or by the checked addition limits. The unscaled node sums are checked below $100Q$, accumulated $s$ sums below $12300\cdot1000Q$, so final scaling fits. Assertions are enabled.

### Accuracy of the starting table

The following details account for the nonexact operations in the generator.

1. Put $K=32768$. Approximate $\gamma$ by $H_K-\log K-1/(2K)$ with error $\le1/(2K^2)$. Indeed $\log(j/(j-1))-1/j$ lies between $1/(2j^2)$ and $1/(2j(j-1))$ by expansion, then sum for $j>K$. In the log product keep $j=1,2$ separately. For $3\le j\le K$ expand through degree 40, with total error at most $2^{-41}(1+3/40)/41$ by alternating terms and an integral bound. For $j>K$ use just $s^2/(2K)$, with error $\le s^2/(2K^2)+s^3/(6K^2)$ by integral comparison for the quadratic sum and the first omitted cubic term. Thus the log error in $J_\theta$ is below $4\cdot10^{-9}$. Exponentiation costs a factor at most 5, covered by the table allowance $4\cdot10^{-8}$.
2. Use $\sum_{j=1}^{240}(-1)^{j+1}x^j/(j\,j!)$ for $D$, with error below $40^{241}/(241\cdot241!)<10^{-80}$ by alternating tails. The integrals of the $x$ weights and first moments use powers $(j/L)^{4\theta}$ and $(j/L)^{4\theta+4}$.
3. Python Decimal uses precision 90 with nearest rounding, including correctly rounded log and exp. Here are deliberately loose error bounds for the default mesh. Each elementary arithmetic rounding costs at most $10^{-88}$ relative to a nonzero exact result, with no underflow or overflow in these ranges. In the sums of powers for log gamma and the harmonic sum there are fewer than $5\cdot10^6$ operations, each summand arises by at most 41 factors or divisions, and sums of absolute values are below $10^6$. Even allowing $10^9$ amplification for the degree-40 Horner evaluation ($1.5^{41}<10^8$), absolute errors are below $10^{-60}$. The grid endpoints and powers for $x$ are exact terminating decimals on this dyadic mesh. Distinct endpoints are separated by more than $10^{-9}$, mass on each cell exceeds $10^{-14}$ (use the first cell for $4\theta=6$, and $L=128$), and numerators of the mean formula are below $10^5$. Thus the errors in means and weights, even with the mass and length divisions, are below $10^{-50}$. The $D$ series has absolute sum at most $e^{40}<10^{18}$ and fewer than 2000 arithmetic operations, giving rounding error below $10^{-60}$ at the given argument. Argument error costs at most its absolute size for $D$ itself by $|D'|\le1$, plus the stated tail. All other positive arguments of log in the step factors are at least $1/2048$, final exponential outputs below 10. These bounds give errors far below one unit $2^{-48}$ including scaling. The generator widens by an extra grid unit on each side after the analytic allowances.

## 7. Regular variation alone does not even give convergence

**Theorem B.** For **each** $\beta>0$ there is a positive atomless law with
$\Pr(X>x)\sim x^{-\beta}$ for which $\limsup p_n=1$ and $\liminf p_n<1$. Another such law has $p_n=1$ for every $n$. In particular there can be no function $V(\beta)$ with the universal property in question 1. For every $\beta>1$ the counterexamples have finite mean and $\max X_i/\sum X_i\to0$ in probability (the union bound at $\epsilon n$ and the law of large numbers suffice). There are no tied observations.

### How to encode the values

Such sets exist by a theorem of J. Mycielski (Independent sets in topological algebras, Fund. Math. 55 (1964), 139–147). Take a compact perfect set in $(0,1/4)$ algebraically independent over the rationals, meaning that no nonzero rational polynomial vanishes at any tuple of distinct elements. For completeness, enumerate all such nonzero polynomials in finite arities. In a binary nested-interval construction take two disjoint closed children inside each parent, diameters at most $2^{-k}$ at stage $k$, so that the first $k$ polynomials are nonzero throughout products of distinct children of matching arity across the entire stage. First choose all centers at once, avoiding coincidences and finitely many proper polynomial zero sets in the open product (a nonzero polynomial cannot vanish on an open box by univariate induction). Then shrink by continuity. Every finite tuple of distinct limit points eventually has distinct cells. The binary paths give the claimed set and countably many disjoint compact perfect subsets, for instance by prefixes $1^j0$. Label them $C_*,C_1,C_2,\ldots$ and give each an atomless probability by independent fair bits after the prefix.

Take an integer $J$ with $\Pr(J\ge j)=j^{-\beta}$, $j=1,2,\dots$. Fix a set of integers called marked. Given $J=j$, draw $U$ from $C_j$ if marked and $C_*$ otherwise. Set $X=J+U$. This is atomless with the stated tail by the bounded perturbation. Draws use independent randomness.

For $n\ge2$, with probability one all the $U_i$ are distinct. From $D_1$ alone one recovers $J_1,U_1$, the integer sum and the unordered collection of the $U_i$. Indeed, if two representations give the same fraction, cross-multiplication gives a polynomial identity in the union of the distinct tags by algebraic independence. In the polynomial ring the numerator $J_1+U_1$ is a monic linear prime which cannot divide the denominator $\sum J_i+\sum U_i$ because of the other variables. Thus it divides the second numerator, forcing identical numerators. Hence the denominators agree termwise as well. The recovery is Borel. Sort the tags other than the first, enumerate choices of the first integer, integer sum and the finitely many subset labels for a given sum, and restrict tag separations to at least $1/k$. Each such domain is compact with continuous injective encoding, so use its continuous inverse on its compact image and take the first applicable domain in a countable enumeration.

This recovers the total and every marked value. The player can wait for the largest marked value, matching it by scaling the shares, winning whenever the maximum is marked. Marking everything gives the second assertion. With raw observations alone each such law has the ordinary value $v_n$ by the continuous probability integral transform. Thus even for atomless regularly varying laws knowing the total can make a strict asymptotic difference.

### Oscillation

Partition the integers into consecutive bands $[b_k,b_{k+1})$ with $b_1=2$, $b_{k+1}=b_k^3$, treating 1 separately. Mark precisely the even bands. Along $m=b_k^2$, $n=\lfloor m^\beta\rfloor$, the maximum integer lies in the current band with probability tending to one since $n b_k^{-\beta}\to\infty$ and $n b_{k+1}^{-\beta}\to0$. The even subsequence thus has limit one.

In an odd band consider the event $E$ of exactly three integers at least $m$, in chronological order in
\[
 [4m,4.1m],\qquad [3m,3.1m],\qquad [3m,3.1m].
\]
Its probability is bounded below by a positive constant for all large $k$. It equals $\binom n3$ times the three interval probabilities times $(1-m^{-\beta})^{n-3}$, and each interval probability times $n$ has a positive limit. Make an injective change on $E$ by adding $2m$ to the second large integer and subtracting $2m$ from the third, keeping **all** tags. Both new integers still lie in the same unmarked band for large $k$. The image is disjoint from $E$. The image law under the original sampling measure dominates a fixed positive multiple of the transported restriction to $E$. Indeed the two changed probabilities $j^{-\beta}-(j+1)^{-\beta}$ have ratios bounded above and below uniformly on $[m,6m]$ by the mean value theorem, and all tag laws are unchanged. The transformation inverts by the ordered positions of the three large integers.

On $E$ the first large observation is the unique winner. On the image the second wins. The total and the entire prefix through the first large observation coincide in each pair. A rule with the same seed must lose on at least one of the pair, even if given the raw total. Integrating gives a loss bounded below independently of $k$. This proves the oscillation. The construction avoids any convention for discrete ties.

## 8. A sharp criterion when the sum smooths and scale can be estimated

Let $X>0$ have continuous distribution function $F$, write $\bar F=1-F$ and $H(x)=\mathbb E[X^2{\bf1}_{X\le x}]$. We use two explicit regularity hypotheses.

* **Smoothing.** Some finite convolution power of the law has a nonzero absolutely continuous component. Having any density component in the original law suffices.
* **Scale regularity.** For all finite $B,C>0$,
\[
 \sup_{x>0,\ |h|\le B/\sqrt n}
 |(n\bar F((1+h)x)\wedge C)-(n\bar F(x)\wedge C)|\to0.             \tag{11}
\]
Here $\wedge$ means minimum. This asks for stability only in the extreme tail. Regular variation with any strictly negative index implies (11). Indeed for large $x$ squeeze the tail ratios by fixed multipliers $1\pm\delta$, then send $\delta$ to zero. Bounded $x$ play no role in that case.

**Theorem C.** Under these two hypotheses,
\[
       p_n\to v\quad\Longleftrightarrow\quad
       x^2\bar F(x)/H(x)\longrightarrow0.                       \tag{12}
\]
The upper bound in the sufficient direction needs only smoothing and continuity, and holds even with raw observations and the total announced at the start. The converse needs only (11) and continuity. In particular among absolutely continuous regularly varying laws of tail exponent $\beta>0$, the exact range for the classical limit is $\beta\ge2$, including the possibly infinite-variance boundary. Sections 10–12 identify the other limits under smoothing.

The tail condition is the usual normal-attraction criterion in this setting. We give the arguments needed here. Finite second moment implies it by bounding the numerator by the omitted second moment. For $\beta>2$ the second moment is finite by geometric tail comparison. At $\beta=2$, each fixed band $(2^{-j-1}x,2^{-j}x]$ contributes at least $(3/4+o(1))x^2\bar F(x)$ to $H(x)$ as $x\to\infty$. Use arbitrarily many fixed bands. For $0<\beta<2$, choose $\beta<\rho<2$. For large $x$ one has $\bar F(x/2)\le 2^\rho\bar F(x)$. Summing the resulting geometric bound on the same bands gives $H(x)=O(x^2\bar F(x))$, since $x^2\bar F(x)\to\infty$ by the reverse iteration up to a fixed starting interval. More generally, iterating fixed factor-two bounds and interpolating by monotonicity gives, for every small $\eta>0$ and $x\ge y$ sufficiently large,
\[
 C_\eta^{-1}(x/y)^{\beta-\eta}\le\bar F(y)/\bar F(x)
            \le C_\eta(x/y)^{\beta+\eta}.                      \tag{13}
\]

### Recovering sufficient accuracy from shares

The idea of estimating the scale from an initial stretch and then applying the full-information cutoffs is due to Petruccelli (1978 dissertation, Theorem 2.2, printed pp. 26–31), under a fourth-moment hypothesis and a summability condition on the cutoffs. The estimator below needs no moments, and the condition (11) replaces that summability condition.

Write $S_n=\sum X_i$. After a fixed fraction $\delta>0$ of the observations, estimate $S_n$ by the unique positive $b$ solving
\[
 \frac1{\lfloor\delta n\rfloor}\sum_{i\le\lfloor\delta n\rfloor} f(bD_i)
     =\mathbb E f(X),\qquad f(x)=x/(1+x).
\]
In the variable $\lambda=b/S_n$ the empirical equation uses $f(\lambda X_i)$. The left side is continuous strictly increasing from zero to one. At 1 its error is $O_P(n^{-1/2})$ by bounded variance. On $[1/2,2]$ its derivative is at least the sample mean of $X_i/(1+2X_i)^2$ which converges to a strictly positive expectation. Thus $\lambda=1+O_P(n^{-1/2})$. Throughout, $O_P$ means bounded in probability after division by the indicated scale. This uses no moments of $X$.

On an interior time interval $[\delta n,(1-\delta)n]$ one may therefore implement the independent optimal policy, using all true record comparisons but estimating $X_i$ by $bD_i$. With $m=n-i$ left, its cutoff $d_m$ in $F$ coordinates satisfies $m(1-d_m)\to c$. This follows from the root sum in [the base proof, §4](../largest-spacing-best-choice/proof.md) by setting $d=\exp(-u/m)$, taking Riemann sums and bracketing $c$. By (11) the estimated and true scores $n\bar F$ clipped at a large enough constant differ uniformly by $o_P(1)$. An $o_P(1)$ perturbation causes no test discrepancy with probability tending to one. For a fixed error tolerance $\epsilon$, the probability of any true score within $\epsilon$ of its deterministic cutoff is at most $2\epsilon$ by the union bound and uniformity on $(0,n)$, and then let $\epsilon\downarrow0$. The same argument applies to any fixed finite number of extra deterministic tests per index on these scales. Skipping early stops and discarding late wins costs at most $2\delta+O(1/n)$ in win probability, since any lost winning index must then be in those positions. This proves $\liminf p_n\ge v$.

### Why failure of the tail condition gives a strict gain

Suppose along $a\to\infty$ that $H(a)\le C_0 a^2\bar F(a)$. Necessarily $\mathbb EX^2=\infty$. Choose $\lambda_0=c/8$ and $n=\lfloor\lambda_0/\bar F(a)\rfloor$ along this sequence. Then
\[
 n\bar F(a)\to\lambda_0,\quad n H(a)=O(a^2),\qquad
 \sqrt n\,\mu_a=o(a),\quad \mu_a=\mathbb E[X{\bf1}_{X\le a}].
 \tag{14}
\]
For the last relation $\mu_a/\sqrt{H(a)}\to0$ by splitting at a large fixed $K$ and applying Cauchy–Schwarz above $K$, then letting $K$ tend to infinity.

First allow the raw observations and announced total. Run the independent rule until it first stops. Consider a stop at a record $x$ with $n/4\le i\le n/2$ and
\[
               c-\epsilon\ \le m\bar F(x)\le c-\epsilon/2,      \tag{15}
\]
where $0<\epsilon<c/4$ will be fixed small. For large $n$ these scores are strictly in the stopping region and $x\le a$. With $Y$ the later sum, change the decision to passing with probability
\[
          g((Y-m\mu_a)/a),\qquad
          g(w)=\min(1,\max(0,(w+B)/(2B))),
\]
using a fixed large $B$. After passing take the first later exceedance of $x$, if any.

Here is a uniform gain estimate conditional on a qualifying prefix (before consulting the total). Let $K$ count later exceedances, with binomial probabilities $P_k$ for parameters $m,\bar F(x)$, and let $G_k$ denote the conditional expectation of this passing probability given $K=k$. By exchangeability given $K$ and the sum, the conditional chance that the first exceedance is best is $1/k$ for $k>0$. The change in success probability is
\[
 \sum_{k\ge1}P_k G_k/k-P_0G_0
 =G_0\left(\sum_{k\ge1}P_k/k-P_0\right)
   +\sum_{k\ge1}P_k(G_k-G_0)/k.                               \tag{16}
\]
The $G_k$ are nondecreasing. Couple by replacing $k$ of $m$ independent draws conditioned to be $\le x$ by independent draws conditioned to be $>x$.

In fact $G_1-G_0$ is bounded below uniformly by a positive constant. Under $K=0$, the variance of $Y$ is at most $mH(a)/F(x)=O(a^2)$ and $|\mathbb E Y-m\mu_a|=O(a)$, since $m\bar F(x)$ is bounded, $F(x)\to1$ and omitted values through $a$ are bounded by $a$. Thus choose $B\ge4$ so $|(Y-m\mu_a)/a|\le B/2$ has probability at least $3/4$ uniformly. The first of these truncated draws is $\le a/2$ with probability tending uniformly to one. Independently its replacement exceeds $a$ with probability $\bar F(a)/\bar F(x)$ bounded away from zero. On the intersection the clipped linear function increases by at least $1/(4B)$. The constants hold throughout $3c/4\le m\bar F(x)\le c$.

Now $P_1$ stays bounded below there. The parenthesis in (16) tends uniformly to $e^{-u}(\sum_{k\ge1}u^k/(k\,k!)-1)$ at $u=m\bar F(x)$ by termwise binomial convergence and a uniform tail bound by the mean. This continuous function vanishes at $c$. Fixing $\epsilon$ small gives a strictly positive uniform gain. The qualifying stops have probability bounded below independently of $n$. For each indicated $i$, require (15) and all earlier scores $n\bar F(X_j)>4c$. The latter prevents earlier stops and ensures a record by the cutoff asymptotics. These disjoint events have probabilities $(1-4c/n)^{i-1}\epsilon/(2m)$, with sum bounded below. Thus the modified rule gains a fixed $\eta>0$ over $v_n$.

To transfer this gain, take $\delta<1/4$ and skip ordinary first stops outside the interior time interval as in the preceding calibration argument, still allowing the first later exceedance through the end after a modified pass. Every full-policy win with first decision inside is preserved in the exact-score version. In the estimated version the cutoff tests, including (15), agree with probability tending to one. Estimate $Y$ by $b$ times the remaining fraction. The error in the passing probability is $o_P(1)$ uniformly in $Y\ge0$. Indeed when $|b/S_n-1|\le1/2$, either both probabilities saturate at one or $Y\le2(m\mu_a+Ba)$. In the latter case use the Lipschitz bound, (14), and $b/S_n-1=O_P(n^{-1/2})$. Use the same private uniform randomizer and exact relative comparisons for the rest. The limiting loss is at most $2\delta$. Taking $2\delta<\eta$ gives $\limsup p_n>v$. For regularly varying tails of exponent below two one can take $a$ at tail probability $\lambda_0/n$ for **every** $n$, by continuity, obtaining $\liminf p_n>v$. This proves necessity and the strict gap, including at tail exponent one.

## 9. An upper comparison by blocks and a local limit lemma

Give the player the raw total and raw observations. Divide the indices into $d$ successive blocks with endpoints $\lfloor jn/d\rfloor$. Give the player each whole block at its end and ask only for the block containing the maximum. This bounds the original value from above. Write
\[
  u_i=n\bar F(X_i)
\]
so that smaller is better and the $u_i$ are independent uniforms on $(0,n)$. Fix $K>0$ and a finite partition of $(0,K]$ into intervals of maximum length $\Delta$. Label a block by the interval containing its smallest $u_i$, with a worse null label if no such $u_i$ lies in $(0,K]$. Use as objective picking the earliest block of best nonnull label, losing if all are null. This changes any win probability by at most
\[
                 e^{-K}+K\Delta/2                              \tag{17}
\]
for $n>K$. Indeed the chances of no points and of a pair in the same interval are bounded by $(1-K/n)^n$ and $\binom n2\sum |I|^2/n^2$. For this objective the **block sum and label** are sufficient observations. Conditional on the list of such pairs the interiors are independently simulable using the corresponding conditional laws, even given the total since it is a function of the list. This uses just regular conditional probabilities on standard Borel spaces. The player can simulate on arrival. Any deterministic common rescaling and deterministic block centering of sums are reversible with the same adjustment to the announced total.

We establish joint convergence in total variation for those pairs. Total variation here is the supremum of absolute event differences, so it controls a supremum over policies on the same observation space. Use the following two cases for the block of length $m=m_n$ with $m/n\to t>0$.

* **Normal case.** Suppose $x^2\bar F(x)=o(H(x))$. Choose $a_n\to\infty$ with $a_n^2=n H(a_n)$, possible for large $n$ by continuity and $H(x)/x^2\to0$ by dominated convergence. Put $\mu=\mathbb EX$. Center the sum by $m\mu$, divide by $a_n$. The limit is a centered normal of variance $t\sigma^2$, independent of the limiting label. Here $\sigma^2=1-\mu^2/\mathbb EX^2$ with the quotient taken as zero for infinite second moment.
* **Stable case.** Suppose $\bar F$ varies regularly with exponent $-\beta$, $0<\beta<2$. Take $\bar F(a_n)=1/n$, and center by $m\mu_n$ with $\mu_n=\mathbb E[X{\bf1}_{X\le a_n}]$, dividing by $a_n$. Use a Poisson process of intensity $dt\,du$ on time and positive marks $u$, with sizes $x=u^{-1/\beta}$, or equivalently intensity $dt\,\nu_\beta(dx)$ with $\nu_\beta(dx)=\beta x^{-1-\beta}dx$. The limiting sum over an interval of length $t$ is
\[
 L_t=\sum_{x>1}x+\lim_{\epsilon\downarrow0}
       \left(\sum_{\epsilon<x\le1}x-t\int_\epsilon^1 x\,\nu_\beta(dx)\right).     \tag{18}
\]
The small-jump compensated term converges in $L^2$ since $\int_0^1 x^2\nu_\beta(dx)<\infty$, and can be taken almost surely along dyadic cutoffs by summable variances of independent bands. The compensated sums may also be taken simultaneously at all times, since the expected sup norm of a centered dyadic band process is at most twice its terminal standard deviation by the martingale maximal inequality, and those deviations are geometrically summable. The label comes from the smallest $u$ of this **same** process on the interval.

All the label partitions are fixed while taking this limit. In either case the limiting label uses the indicated Poisson marks of intensity one per unit time and unit mark. We prove first weak convergence with labels, then the total variation assertion under smoothing.

**Normal case.** For fixed $b>1$, $0\le H(bx)-H(x)\le b^2x^2\bar F(x)=o(H(x))$. Thus $H$ is slowly varying. By iteration as in (13), $H(x)/H(y)\le C_\eta(x/y)^\eta$ for $x\ge y$ large, any $\eta>0$. This gives finite mean and $\mathbb E[X{\bf1}_{X>x}]=o(H(x)/x)$ by integration of the tail bound using $\eta<1$. In particular $n\bar F(\epsilon a_n)\to0$ for fixed $\epsilon>0$. For $\phi(w)=\mathbb E e^{iwX}$,
\[
 n(\phi(z/a_n)-1-iz\mu/a_n)\longrightarrow -z^2/2
\]
for each real $z$. Above $\epsilon a_n$ the contribution tends to zero by the preceding bounds. Below it the second order term follows from slow variation and the Taylor remainder after multiplying by $n$ is $O_z(\epsilon)$. Taking the logarithm near 1 adds the correction $z^2\mu^2/(2\mathbb EX^2)$ on this scale, with higher powers negligible since $a_n$ is bounded below by a positive multiple of $\sqrt n$. This proves the claimed Gaussian characteristic function after centering and exponentiation for $m$ terms. Restricting to no $u_i\le b$ in the block for fixed $b\ge0$ replaces $\phi(z/a_n)$ by $\phi(z/a_n)-b/n+o(1/n)$, because on all but $o(1/n)$ probability $X\le\epsilon a_n$ and then the exponential differs from 1 by at most $|z|\epsilon$. Thus the subprobability characteristic function acquires the factor $e^{-tb}$, giving independence.

**Stable case.** On compact mark intervals bounded away from zero the inverse-tail size at $u/n$ divided by $a_n$ tends uniformly to $u^{-1/\beta}$. This follows by fixed multiplicative bracketing from regular variation, then monotonicity and a finite grid. Use the generalized inverse, valid almost surely even for a continuous law with gaps. Counts of marks up to any fixed bound converge from binomial to Poisson, and given the count the marks are independent uniforms there, with locations sampled uniformly without replacement from the block positions. The latter converge for fixed count to independent uniform times on the interval, by comparison to sampling with replacement. Marks near zero can be excluded at arbitrarily small probability. This proves joint convergence for all jumps above fixed size cutoffs and their locations, including the labels. The deterministic centering on $\epsilon<X/a_n\le1$ converges to its integral in (18) after multiplication by $m/a_n$ for the unscaled truncated mean, by the same inverse-tail argument. Omitted centered terms have variance at most
\[
   \frac{m H(\epsilon a_n)}{a_n^2}\le C\epsilon^{2-\beta-\eta}
\]
for $n$ large at fixed $\epsilon$ by (13) and §8, choosing $\eta<2-\beta$. Thus (18) and joint weak convergence follow. This proof also gives joint convergence of the full marked configuration restricted to any finite mark window, finitely many deterministic partial sums in the stated units, and the total. Apply it to each interval in a common finite partition.

**Upgrade under smoothing.** We give details because weak convergence of the announced sum would alone give no upper comparison. It suffices by differences to treat the sublaw with no $u_i\le b$ in one block, including $b=0$. Let $\phi_{n,b}$ be the one-draw characteristic function with that restriction, without renormalizing. It differs from $\phi$ by at most $b/n$. At small nonzero $w$,
\[
       1-|\phi(w)|\ \ge\ c_1 w^2 H(1/|w|)                     \tag{19}
\]
for some $c_1>0$. Use $1-|\phi(w)|^2=\mathbb E[1-\cos(w(X-X'))]$ for an independent copy, restricting both inputs to $\le1/|w|$. There $1-\cos z\ge z^2/4$. The truncated squared difference has expectation $2(F(x)H(x)-(\mathbb E[X{\bf1}_{X\le x}])^2)$ at truncation $x$, bounded below by a positive multiple of $H(x)$ for large $x$ by positive variance or the Cauchy–Schwarz split in (14).

For $1\le|z|\le w_0 a_n$, $w_0$ sufficiently small, (19) implies
\[
       |\phi_{n,b}(z/a_n)|^m\le C\exp(-c_2|z|^\kappa)
\]
with $\kappa>0$. In the normal case use the slow variation bound with $\eta=1$, giving $\kappa=1$. In the stable case $H(x)\ge c x^2\bar F(x)$ from the band $(x/2,x]$ and (13) gives $\kappa=\beta/2$. The $b/n$ perturbation costs at most a constant factor by $1+y\le e^y$. Both $a_n$ are at most polynomial in $n$ by the same bounds.

For high frequencies group draws in sets of a fixed size $h$ given by the smoothing hypothesis. For all sufficiently large $n$ the restricted $h$-fold sum law dominates a fixed measure $p f(x)dx$ with $0<p<1$ and $f$ a bounded compactly supported probability density. Indeed first restrict **each** of the $h$ draws to $X\le B$ with $\bar F(B)>0$ and arbitrarily small discarded probability, less than half the mass of the density component divided by $h$. The resulting convolution still has a nonzero density component by domination and total mass loss, which can be truncated as stated. It survives the restriction for sufficiently large $n$ since $b/n<\bar F(B)$.

Expand the convolution of the $l=\lfloor m/h\rfloor$ groups into these good parts and remainders of mass at most $1-p$, retaining any leftover draws. Delete terms with fewer than two good parts at exponentially small cost. The retained measure has a density. Its Fourier transform in unscaled units for $|w|\ge w_0$ is bounded by
\[
 \binom l2 p^2|\widehat f(w)|^2(1-p+p\rho)^{l-2},
 \qquad \rho=\sup_{|w|\ge w_0}|\widehat f(w)|<1.
\]
Choose two distinguished good parts and sum the rest by the binomial formula. Strictness follows by absolute continuity, continuity of the transform and the Riemann–Lebesgue lemma. Plancherel gives integrability of $|\widehat f|^2$. Under $z=a_n w$ the factor $a_n$ is only polynomial. Hence the high frequency integral vanishes. At lower frequencies the deleted terms change the integral by at most an exponentially small quantity times $2w_0 a_n$. The earlier domination and pointwise convergence therefore give $L^1$ convergence of the retained centered transforms to the limiting transform. Fourier inversion yields uniform convergence of densities, and then $L^1$ convergence by convergence of the masses and nonnegativity (integrate the pointwise minimum against the limiting density). Restoring the discarded sublaw costs $o(1)$ in total variation. This proves the lemma. In particular the stable sums have densities, also directly from (19)'s limiting Fourier bound.

**Completion of Theorem C.** In the normal case the finite list of block sums and labels converges in total variation by independence of blocks and the lemma. In the limiting game the sums and total are independent of all the labels. The best probability of picking the earliest block of best nonnull label is at most $v_d+e^{-K}+K\Delta/2$. Indeed, use the actual independent Poisson minimum marks in the blocks (each exponential of rate $1/d$), privately simulate the irrelevant sums and apply (17) for Poisson marks by their expected pair count. The unlabelled best-choice game for those minima has value $v_d$ by a monotone transformation to continuous uniform scores, reversing order for minima. The original $\limsup$ is therefore at most $v_d+2(e^{-K}+K\Delta/2)$. Send $\Delta\downarrow0$, $K\to\infty$, then $d\to\infty$. Together with §8 this proves (12).

## 10. The stable limit under smoothing

**Theorem D.** Under continuity, smoothing as in §8, and regular variation of exponent $-\beta$, $0<\beta<2$, we have
\[
                 p_n\ \longrightarrow\ V_*(\beta)\in(v,1).
\]
The same limit holds with raw observations and announced total. It is the best probability of selecting the largest jump in (18) over unit time, observing the raw jumps as they arrive and knowing $L_1$ at time zero. This is a stable Lévy process up to a deterministic drift, as is also seen by scaling the intensity in (18). For $\beta<1$ it is equivalent to observing the jumps of the stable subordinator normalized by their total. The curve is continuous on $(0,2)$, with
\[
 V_*(0+)=1,\qquad V_*(1-)=V_*(1)>v,\qquad V_*(2-)=v.
\]
The subscript distinguishes this curve from the nonexistent universal answer under regular variation alone.

Use the Poisson points $(t,u)$ of §9, aiming for the smallest mark. For $\beta<1$ the raw sum $S$ is finite almost surely, since $\int_0^1 x\,\nu_\beta(dx)<\infty$, and $L_1=S-\beta/(1-\beta)$. In the normalized game, for every positive rational $t$ the number of normalized jumps before $t$ bigger than $z$ is asymptotic to $t(zS)^{-\beta}$ almost surely as $z\downarrow0$. This is the strong law for a rate-$t$ Poisson counting process in mark length, valid simultaneously for all sufficiently large arguments in the limiting sense, hence also at the random arguments $(zS)^{-\beta}$. Thus $S$ can be recovered from the observed past at every candidate time $>0$, using a rational time strictly before it. The raw and normalized games can reproduce one another's decisions. Without a total the raw Poisson full-information value is $v$. For the upper bound use equal time blocks with independent exponential minimum marks as in §9. For the lower bound one can implement a block rule online on the first mark $\le K$ in each block, simulating a null block's minimum conditional on exceeding $K$ at block end. In detail, for a nonempty block use the first such mark as the block minimum. If a simulated rule selects a null block, forfeit. A coupled exact block rule uses the same simulated null minima and the true minima on nonempty blocks. Wins transfer unless all are null or some block has two such marks, of probability at most $e^{-K}+K^2/(2d)$. First let $d\to\infty$, then $K\to\infty$. Hence the strict gain in Theorem D measures information about the future.

### A grid approximation from above

Consider the limiting game, and the relaxed game choosing the winning time block after seeing each whole block, including all its jumps. Both use the announced $L_1$. Let $B_d$ be the latter value for $d$ equal intervals. The block containing any actual stop can be selected, so $B_d\ge V_*(\beta)$. We show
\[
                         B_{2^j}\downarrow V_*(\beta).          \tag{20}
\]
Coarsening can only help by simulation. Restrict attention to marks $\le K$ and at most the first $N$ of these in time order. The probability that the winner is omitted is at most $e^{-K}+\Pr({\rm Pois}(K)>N)$. Write $\tau_i$ for these $N$ arrival times, setting absent times to 1 with an absence flag. At each index $i$ let $H_i$ be the indicator this candidate exists and is the global winner. Consider a delayed decision game where the decision at $\tau_i$ may use all points through its rounded-up grid time $T_i^j=2^{-j}\lceil 2^j\tau_i\rceil$, as well as the total. The fields $\mathcal G_i^j$ of these data increase with $i$ and decrease with $j$. A block rule can be simulated for these rewards, taking the minimum mark of its chosen block if represented among the retained candidates, and forfeiting otherwise. At a candidate one can tell from the stopped data whether its block was selected and it was the minimum there. Thus the delayed value bounds $B_{2^j}$ above up to the omission probability.

We justify that $\bigcap_j\mathcal G_i^j$ equals the field $\mathcal G_i$ of the total and history through $\tau_i$, modulo null sets. On absence this is immediate. At an actual candidate the future given the history alone is a fresh Poisson process over the remaining duration $h=1-\tau_i$. This follows by separating marks $\le K$ (finite rate, independent exponential gaps) from their independent complement. The announced total fixes the future compensated sum $y$ by subtracting the past, which is measurable by the dyadic-cutoff construction. Conditional on this extra variable the law on the first $h/2$ of the future is absolutely continuous relative to the fresh process. With $f_l$ the density of $L_l$, the likelihood is
\[
              f_{h/2}(y-L_{h/2})/f_h(y)
\]
for almost every $y$ under its law, by independence of the two halves. For fixed prefix and total, sections of an event belonging to all the delayed fields depend, up to conditional null sets, on arbitrarily short initial segments of that future. More explicitly take versions for each $j$ measurable on the rounded histories and use their limsup. For almost every conditioning pair they agree almost surely, and the limsup belongs to every positive initial segment field since $T_i^j-\tau_i\to0$. The fresh Poisson germ is trivial by the independent tail zero-one law on shrinking geometric time bands. Absolute continuity on the half interval transfers triviality. Thus the conditional probability given $\mathcal G_i$ is zero or one, proving the assertion. All histories and configurations here can be represented by counts on a countable family of bounded rectangles, so ordinary measurable sections and regular conditional probabilities suffice.

Finite backward induction with $Z_{N+1}^j=0$ gives
\[
 Z_i^j=\max\{\mathbb E[H_i\mid\mathcal G_i^j],
                  \mathbb E[Z_{i+1}^j\mid\mathcal G_i^j]\}.
\]
By reverse martingale convergence and $L^1$ contraction, inductively these converge in $L^1$ to the recursion with $\mathcal G_i$. Its expected initial value is attainable by deciding at the actual arrivals, hence bounded by $V_*$. Conversely any stopping rule can be compared with this candidate formulation up to the omission probability, by asking at each candidate whether the rule stops there. Even if right-continuous completed histories are used, the same field argument applies by rounding up to strictly later grid times. Sending $N$ and then $K$ to infinity proves (20).

For fixed $d$ apply §9 with stable sums. After quantizing the block minima the upper value converges to the analogous value with the Poisson block labels and increments (18), with their total known. These data are available to the relaxed player. By (17) in both models,
\[
 \limsup p_n\le B_d+2(e^{-K}+K\Delta/2),
\]
also for raw inputs with total. Refinement, removing the cutoff and (20) give the upper bound.

### Attainment from the discrete shares

For clarity, the transfer from below needs only joint **weak** convergence and a scale estimate. Fix $K,N$. It suffices to implement rules at the first $N$ candidates of marks $\le K$, losing at most the same omission probability. Borel decisions at each actual arrival can be approximated in probability by tests involving only the total, arrival time and mark, and the finite configuration of previous points in a bounded mark window $(0,R]$ with $R\ge K$. Indeed these increasing windows, including their point times and marks, generate the stopped history. The union of the corresponding event algebras is dense in probability by the monotone class theorem. In each finite representation (lists ordered by time in a countable disjoint union of Euclidean spaces), one may further approximate by continuity sets under the joint sublaw on existence of the candidate. For instance use the generating algebra of boxes with endpoints avoiding the countably many marginal atoms. A union bound over $N$ controls all decision errors, with actions specified even on prefixes the policy normally would not reach.

Implement after observing a fraction $\delta$ of the sample for scale estimation, forfeiting if any candidate occurred sooner. This costs at most $\delta K$ in the limit. Use the estimated marks $n\bar F(bD_i)$ and the estimated total $(b-n\mu_n)/a_n$ from §§8–9. The latter differs from $(S_n-n\mu_n)/a_n$ by $o_P(1)$, since the true centered total is tight and $\sqrt n\,\mu_n/a_n\to0$ by (14) with $n\bar F(a_n)=1$ and the same proof. By (11) the clipped marks agree to $o_P(1)$ uniformly, with clipping above $R+1$. The finite lists therefore converge jointly with the estimated total as in §9. Window and time boundaries are almost surely empty in the limit, and candidate identities and the winning index among retained points are stable under these perturbations by distinctness. Winning at a retained candidate can be tested from the marks $\le K$ alone. Thus the finite continuity-set rules transfer with converging win probabilities. Observations before calibration can be processed from storage at calibration time without selecting an earlier observation. Sending the approximation error and $\delta$ to zero and removing the truncations proves the lower bound. The strict lower inequality in Theorem D follows by applying §8 to a continuous Pareto input at the given $\beta$.

### Integral recursion

Here is also a computable-in-principle specification by ordinary scalar integrations. Fix mark cutoff $K$, put $a=K^{-1/\beta}$, and retain only jumps $x\ge a$. For duration $t$ let $g_t$ be the density of the increment (18) **conditional on no retained jumps**. Its characteristic function is
\[
 \exp\left\{t\int_0^a(e^{izx}-1-izx{\bf1}_{x\le1})\,\nu_\beta(dx)
       -izt\int_{[a,1]}x\,\nu_\beta(dx)\right\}.
\]
Use the empty integral for $a>1$. The Fourier integral is absolutely convergent for $t>0$ by integrating $1-\cos(zx)$ over $1/(2|z|)<x<1/|z|$ for large $|z|$, giving decay $\exp(-c_t|z|^\beta)$. Write $A_t(y,r)$ for the density in $y$ of the sum and no jump above size $r\ge a$. It is $e^{-tr^{-\beta}}$ times the corresponding no-jump conditional density with cutoff $r$. Let $U_t^{(j)}(y,r)$ be the optimal win probability times the sum density at $y$ with outside size $r$, using at most the first $j$ retained arrivals as opportunities. Start at zero for $j=0$. Then
\[
 U_t^{(j+1)}(y,r)=\int_0^t e^{-Kh}dh\int_a^\infty\nu_\beta(dx)
      \int_{\mathbb R} g_h(w)\,D_{t-h}^{(j)}(y-w-x,r,x)\,dw,
\]
where $D_l^{(j)}(z,r,x)=U_l^{(j)}(z,r)$ for $x\le r$, and otherwise
\[
 D_l^{(j)}(z,r,x)=\max\{A_l(z,x),U_l^{(j)}(z,x)\}.
\]
Indeed split at the first retained jump, with pre-jump increment $w$. The remaining total is known by subtraction and the remaining process conditioned on it is independent of other history by independent increments and disintegration. Multiplying by the sum density removes the posterior denominators. The integrals ignore duration-zero endpoints. Thus
\[
 0\le V_*(\beta)-\int U_1^{(N)}(y,a)\,dy
     \le e^{-K}+\Pr({\rm Pois}(K)>N).
\]
This argument treats the full compensated increments, including the drift up to the first retained arrival.

## 11. Strictness and endpoints of the stable curve

**Strict upper bound.** Require exactly three jumps above 1, in time order in $[4,4.1],[3,3.1],[3,3.1]$. This has positive probability. Add 2 to the second size and subtract 2 from the third, leaving everything else fixed. As in §7 the image is disjoint, its probability density dominates a fixed positive multiple of the original under this translation by the Poisson product densities, the announced total is unchanged, and the player cannot win on both paths with the same seed. Hence $V_*<1$.

**Continuity at interior parameters.** Keep the same Poisson times and $u$'s. If $\beta_j\to\beta\in(0,2)$ the finite large jumps and the compensation on every bounded mark window away from zero converge, and the compensated terms on $u>R>1$ have variance at most
$\int_R^\infty u^{-2/b}du\to0$ for a common upper bound $b<2$. Thus all fixed interval sums converge in probability. The finite-window continuity-set rules of §10, now without any scale estimation, prove lower semicontinuity.

For the reverse inequality use fixed block labels with announced total as in §9. The limiting Poisson block increments with their labels vary continuously in total variation. Indeed the subprobability characteristic functions imposing no mark up to a fixed bound converge pointwise by the preceding coupling. For absolute Fourier argument $|z|$ sufficiently large, the band $1/(2|z|)<x<1/|z|$ is unaffected by each exclusion and gives a modulus bound $\exp(-c|z|^{b_0})$, with $c>0$ uniform for exponents in a compact interval with lower endpoint $b_0>0$. This follows from the real part of the Poisson exponent and $1-\cos(zx)$ bounded below there. Fourier inversion and convergence of masses give the assertion as in §9. Conditional on the block increments and labels, the interiors can again be independently simulated. Apply (17) to the Poisson marks, then (20), giving upper semicontinuity.

**At zero.** In the same coupling let $u_1<u_2<\cdots$ be the marks in order of size priority. Almost surely $u_i/i\to1$, so $\sum_{i\ge2}(u_1/u_i)^{1/\beta}\to0$ as $\beta\downarrow0$ by domination by the series of squared ratios for $\beta\le1/2$. Taking a normalized jump larger than $1/2$ proves the limit.

**At two.** Put $b_\beta=\sqrt{(2-\beta)/\beta}$ and multiply every increment (18), including the announced total, by this known factor. For a time interval of length $t>0$ the part with $x\le1$ has variance $t$ after multiplication and tends to the centered normal with this variance. Indeed the characteristic exponent has quadratic term $-tz^2/2$ and Taylor error bounded by $t|z|^3 b_\beta^3\beta/(6(3-\beta))$. The finitely many jumps above one vanish in probability after rescaling. The same Gaussian limit is independent of the minimum mark label. For a fixed excluded mark range $u\le K$ the removed Poisson points have bounded expected count, their scaled sum vanishes in probability by coupling, and any compensation removed is $o(1)$ since the affected sizes below one stay bounded away from zero. The remaining process is independent of the exclusion event. This proves pointwise convergence of the sublaw transforms as in §9.

These transforms have an integrable uniform majorant for $\beta$ near two. Some fixed $a>0$ with $a<1$ is below all excluded size regions. On $x\le m=\min(a,1/(b_\beta|z|))$ use $1-\cos(b_\beta zx)\ge (b_\beta zx)^2/4$. The negative real part contributed in magnitude is at least $t z^2 m^{2-\beta}/4$, bounded below by $c|z|^{3/2}$ for $|z|\ge1$ and $3/2\le\beta<2$ with constant depending on $t,a$. Thus the same total variation argument and the independent-block upper bound of §9 give $\limsup_{\beta\uparrow2}V_*(\beta)\le v$. Ignoring the announcement supplies the reverse bound. This completes Theorem D, including the endpoint at one by interior continuity and strict gain.

## 12. A certified stable example

For $\beta=1/2$ we obtain
\[
               0.9164585357<V_*(1/2)<0.9719485974.             \tag{21}
\]
These bounds allow for suboptimality and unavoidable losses, in addition to quadrature errors. See [half.py](half.py) and [output](half.txt). Reproduce with

~~~sh
systemd-run --user --scope -q -p MemoryMax=8G python3 -B half.py
~~~

Use the uncompensated total. Call a record of size $x$ safe if the later sum $Y<x$, and consider separately the region $x<Y<2x$. Boundary ties have probability zero by insertion. There is at most one record in the latter region. Any later record $x'>x$ there would require $Y\ge2x'>2x$. Nor can a safe record precede another record.

For a record in this region let $q$ denote the conditional probability that some later jump exceeds $x$. If it does, only one can do so, and it will be safe. Thus the policy of taking safe records has success probability $B$ equal to the expected count of safe records. Also taking the record in the indicated region if $q<1/2$ adds the expected sum there of $(1-2q)_+$. Conversely, even with the whole earlier history, any rule must lose with probability at least $\min(q,1-q)$ at such a record, since stopping and passing each require a particular outcome and having already stopped loses surely. Disjointness allows summing these lower bounds on loss. The conditioning at an inserted point uses only past, current size and future total, by independence of the future and disintegration, just as in the integral recursion.

Put
\[
 P(z)=e^{-\pi z^2/4},\quad T(z)=\int_z^\infty P(v)\,dv,\quad
 l(z)=e^z E_1(z).
\]
For an inserted point at time $t$ of mark $u=x^{-1/2}$, put $w=(1-t)u$. The ratio $r=Y/x$ has density
\[
 f_w(r)=\frac{w}{2r^{3/2}}P(w/\sqrt r),\qquad r>0.
\]
Indeed its Laplace transform from the Poisson intensity is $\exp(-w\sqrt{\pi\lambda})$ by integration by parts. Substituting $v=w/\sqrt r$ in the proposed density gives the same transform from $\int_0^\infty e^{-A v^2-B/v^2}dv=\sqrt{\pi/A}\,e^{-2\sqrt{AB}}/2$ for $A>0,B\ge0$. This identity follows by differentiating in $B>0$, substituting $v\mapsto\sqrt{B/A}/v$ in the derivative, and using the Gaussian integral at zero.

The past-record probability is $e^{-tu}$. Changing $(t,u)$ to $(b,w)=(tu,(1-t)u)$ gives intensity $db\,dw/(b+w)$. Integrating $b$ with the record factor gives $l(w)dw$. Therefore
\[
 B=\int_0^\infty l(w)T(w)\,dw
  =\int_0^\infty P(z)\,[l(z)+\log z+\gamma]\,dz,
\]
since the bracket is $\int_0^z l(w)\,dw$ by the identity for $E_1$ in §6.

In the region $1<r<2$ put $a=\sqrt{r-1}$ and $z=w/\sqrt r$. Conditional on $r$ the probability of an exceedance equals the expected count by uniqueness. Inserting the exceeding jump of relative size $v$ gives
\[
\begin{aligned}
 q(a,z)&=\frac{\int_1^r (w/2)v^{-3/2} f_w(r-v)\,dv}{f_w(r)}\\
       &=z\int_{1/a}^\infty(1+h^{-2})P(zh)\,dh\\
       &=zaP(z/a)+(1-\pi z^2/2)T(z/a).
\end{aligned}
\]
The substitution is $h=\sqrt{v/(r-v)}$ followed by integration by parts. The integral shows increase in $a$, and differentiation in $z$ gives $(a-1/a)P(z/a)-\pi zT(z/a)\le0$. The measure for summing over these records is
\[
 l(w)dw\, f_w(r)dr=
 \frac{a}{\sqrt{1+a^2}}\,zP(z)l(z\sqrt{1+a^2})\,da\,dz.
\]
Integrate the lower correction and the forced loss against this measure.

**Certificate details.** All three integrals require only lower bounds. Discard $z>5$. On the mesh $1/512$ in $a,z$ use monotonicity for $q$ (use $[0,1]$ at the origin), $P$ and $l$ decreasing, $a/\sqrt{1+a^2}$ and the bracket in $B$ increasing. Bound each nonnegative factor separately below. For $l$ round its argument up to the next mesh point using integer square root. For $q$ enclose $P,T$ at $z/a$ between adjacent table values, using signed interval multiplication for the last term. For arguments beyond 6 both functions are below $10^{-10}$ by $P(6)$ and the exponential tangent bound $T(6)\le P(6)/(3\pi)$. With $[q_l,q_h]$ so obtained, use $(1-2q_h)_+$ and $\min(q_l,1-q_h)$ below. The sums use integer arithmetic with downward rounding in the bounds on integrals. In particular the factor $z$ and $a/\sqrt{1+a^2}$ at left endpoints give the multiplier $(i-1)j/(N\sqrt{N^2+(i-1)^2})$ for grid indices in the script, with the square root rounded up. The omitted tail makes the lower bound for $B$ and the loss bound strict (both integrands are positive there on open sets).

The starting tables use 90 decimal digits. Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ follows by tangent addition and the quadrant, and the 80-term alternating series has total error below $10^{-100}$. Use §6's bound for $\gamma$ at $K=131072$. Compute $P$ by exp, $T$ by subtracting the integrated series for $P$ through degree 398 from 1. The latter error through argument 6 is at most $6\cdot29^{200}/200!<10^{-70}$. The series for $D$ through term 119 has error $\le8^{120}/(120\cdot120!)<10^{-80}$ on $[0,8]$. Thus the gamma approximation costs at most $(e^8+1)/(2K^2)<10^{-7}$ in $l$ and the bracket for $B$. The tables widen these by $2\cdot10^{-7}$ and $P,T$ by $4\cdot10^{-10}$ in units $10^{-10}$ including conversion to integers. Rounding errors are negligible within these allowances. Explicitly the harmonic sum uses at most $3\cdot10^5$ operations with absolute partial sums below 20, power series have absolute sums below $10^{15}$ and fewer than 2000 elementary operations with argument magnitudes at most 29, and log inputs are at least $1/512$. The same relative rounding bound as §6, even allowing $10^6$ subsequent amplification of these errors by exp factors or arithmetic, gives absolute errors below $10^{-50}$. This verifies (21).

## 13. A sharp lattice version and the effect of ties

**Theorem E.** Suppose the positive input law is supported on a translate of a one-dimensional lattice, and **any** occurrence of the largest value counts. If the support is bounded, $p_n\to1$. For unbounded support,
\[
 p_n\to v\quad\Longleftrightarrow\quad
 \frac{x^2\bar F(x)}{H(x)}\to0
 \quad\text{and}\quad
 \frac{\Pr(X=x)}{\Pr(X\ge x)}\to0\quad (x\to\infty).               \tag{22}
\]
For regularly varying lattice tails of exponent $-\beta$, the limits are $V_*(\beta)$ for $0<\beta<2$ and $v$ for $\beta\ge2$. In these regularly varying cases, and generally under the second condition of (22) for unbounded support, the limits or subsequential limits are unchanged if only the first maximizer counts.

**Calibration and ties.** The support has a minimum $a>0$ of mass $p>0$. By the first $\lfloor\sqrt n\rfloor$ observations the total is recovered as $a/\min D_i$ over this prefix except on probability $(1-p)^{\lfloor\sqrt n\rfloor}$. In particular the value with the total known and raw observations can be reproduced to $o(1)$ for the any-maximum convention. Replay the stored observations after calibration. If the simulated policy had already stopped, wait for the same value again. A simulated win is lost on correct calibration only if all maximizers were in the prefix, of probability at most $\lfloor\sqrt n\rfloor/n$ by choosing a uniformly random maximizer and using exchangeability.

For bounded support wait after calibration for the known top atom. For unbounded support introduce independent private uniform marks to distribute each atom's upper-tail rank uniformly over $(\bar F(x),\Pr(X\ge x))$. These randomized ranks are uniform on $(0,1)$ because the disjoint intervals have total length one. The smallest rank wins in the refined problem, so a refined win gives an any-maximum win. Ignoring successes of refined policies in the initial prefix costs at most $\lfloor\sqrt n\rfloor/n$ by symmetry. After calibration a skipped decision can be detected by replaying the stored observations.

If relative atom sizes in (22) do not tend to zero, choose $x\to\infty$ with $\Pr(X=x)\ge\eta\Pr(X\ge x)$ and $n=\lfloor c/(4\Pr(X\ge x))\rfloor$. Run the optimal independent continuous rule on the randomized ranks (smallest best). Besides the $v_n$ refined wins there is a uniformly positive extra probability of winning. Require exactly two entries equal to $x$, both in the middle third of the index list, the later having smaller randomized rank. Require all other randomized ranks to exceed $4c/n$. This event has probability
\[
 \binom{\#\{\text{middle positions}\}}2\Pr(X=x)^2(1-4c/n)^{n-2}/2
\]
for large $n$, bounded away from zero. All other values are smaller. No earlier entry can trigger the rule, and the first $x$ triggers it by the uniform cutoff asymptotics in §8. This wins a tie while losing the refined game. The extra events use no initial stop. Calibration thus gives $\limsup p_n>v$.

Under the relative atom condition, the probability of a top tie tends to zero. Indeed for fixed $K$ the scaled rank intervals (multiply by $n$) meeting $(0,K]$ have maximum length $o(1)$ since their unscaled upper endpoints are at most $(K/n)/(1-o(1))$, uniformly, and all the corresponding atoms tend to infinity. Their total scaled length is at most $K+o(1)$. Apply the pair bound of (17) to their full lengths and bound the probability of no rank through $K/n$ by $e^{-K}$. Then increase $K$. Henceforth the refined and original games differ by $o(1)$ even with a first-maximum convention, and exact calibration after the initial prefix suffices also for the upper-information game's policies. Regular variation implies the relative atom condition by bounding $\Pr(X=x)$ by $\bar F((1-\epsilon)x)-\bar F(x)$ and letting $\epsilon\downarrow0$.

**Necessity of the sum condition.** If it fails take the subsequence (14). Apply §8's modification to the independent rule for randomized ranks, with $m$ times the current randomized rank in (15). Define exceedance by a smaller randomized rank. Conditional on the candidate value and its mark, the probability of exceedance is that rank, and a nonexceeding draw is bounded above by the candidate, itself at most the truncation $a$ of (14), since its rank exceeds $\bar F(a)$. Conditional replacement draws are stochastically larger, and the chance of a replacement above $a$ is still $\bar F(a)$ divided by the rank. The variance and mean bounds follow identically by removing a set of probability equal to the rank from the full law, where the removed set includes the tail beyond $a$. All comparisons in (16) are therefore valid, using exchangeability including the marks. The positive gain survives calibration and the negligible top-tie probability.

**Block approximation on a lattice.** We give the details that address the precision of the announced total. Use the largest span $d_0>0$ of the support, obtained from the greatest common divisor of the integer differences in units of any given lattice spacing. For normal attraction replace $a_n^2=nH(a_n)$ by $a_n^2\sim nH(a_n)$. This is possible since $H$ is slowly varying by the same interval bound, and $x^2/H(x)\to\infty$. Along large positive integers the successive ratios of $x^2/H(x)$ tend to one by monotonicity of $H$ and slow variation. Use the first integer crossing of $n$ beyond a fixed starting point where $H>0$. In the stable case choose a quantile with $n\bar F(a_n)\to1$ using the relative atom bound. The weak convergence proofs of §9 work with these asymptotic equalities and randomized ranks. In particular the inverse-tail bracketing applies using the generalized inverse on the atom intervals. The independently generated marks are included in block interiors.

For each restricted block sublaw of §9, the characteristic bounds through $|z|\le w_0 a_n$ are unchanged. For $w_0\le|z|/a_n\le\pi/d_0$ the one-draw transform is bounded in modulus by a constant below one for large $n$, by maximal span, compactness and the $b/n$ perturbation. Indeed equality of modulus one would require $e^{iwX}$ constant, which by the greatest common divisor requires $wd_0\in2\pi\mathbb Z$. Fourier inversion over a lattice period therefore gives
\[
 \sup_y\left|\frac{\Pr(\text{scaled centered block sum}=y,\ \text{specified label})}{d_0/a_n}
                  -f_{\rm label}(y)\right|\to0
\]
on its translated grid, with the limiting joint density for the label from §9. To obtain the formula integrate the sublaw transform times $e^{-izy}$ over $|z|\le\pi a_n/d_0$ with factor $1/(2\pi)$, using orthogonality on the grid. The same $L^1$ Fourier bounds as in §9 give the uniform error, and differences give each label.

One must round the announced total consistently. For a fixed number $d$ of blocks, in the **continuous limiting game** round the total to its nearest translated grid value and round each of the first $d-1$ block increments to its own nearest grid value on arrival. Set the last increment to the residual. This is feasible online. For each label vector the joint rounded masses divided by $(d_0/a_n)^d$ converge uniformly on compacts to the product density at the grid points. Indeed the cells are boxes in the coordinates consisting of the first $d-1$ increments and the total, a linear transformation of absolute determinant one. Their diameters tend to zero and the densities are continuous. The actual discrete masses divided by the same volume have the same approximation by independence and the local estimate. On compact boxes there are $O((a_n/d_0)^d)$ grid points, and outside large boxes both distributions have uniformly small mass by tightness. Thus their total variation distance tends to zero. This transfers the upper bounds in §§9–10 with the announced total, without presuming that separate rounding commutes with summation. The lower bounds use the calibrated refined rule in the normal case and the finite-window policies of §10 with calibrated raw values and marks in the stable case. This completes the proof.

## 14. A smooth bounded family with limit below the benchmark

**Theorem F.** Suppose, after a deterministic change of scale, $X$ has density
\[
        f(x)=x^{a-1}h(x),\qquad 0<x<1,\qquad a>0,
\]
zero off this interval, where $\log h$ is continuous on $[0,1]$ with uniform modulus $\omega(t)=o(\sqrt t)$ as $t\downarrow0$ and the density is normalized. This includes every Hölder exponent strictly above $1/2$. Then $p_n\to1/e$. This includes the ordinary uniform law. In particular even absolute continuity, bounded support and all positive moments do not suffice for the classical limit. Here (11) fails at the upper endpoint, whereas smoothing and the right side of (12) hold.

Related results are known when the scale is unknown and no total is announced. Petruccelli (1980, Ann. Statist. 8, 1171–1174, p. 1172) reports that Samuels, extending Stewart (1978), showed that for the family of all uniform distributions a best invariant rule uses only relative ranks. Gnedin (1994, Ann. Probab. 22, 1588–1595) constructs exchangeable sequences for which a rank rule is optimal among all stopping rules. The new point here is that the exact normalized shares, which also reveal the normalized sum of the unseen terms, still give no asymptotic gain over ranks.

**Rank benchmark.** For $k$ independent continuous draws the rank-only optimum $r_k$ tends to $1/e$. Indeed successive relative ranks are independent and uniform over the available ranks by the bijection between insertion ranks and permutations. At observation $j$ a record has conditional win probability $j/k$ by independence of the prefix ordering and its ordered values. A nonrecord loses. Optimal continuation before the next draw is deterministic, since this expected reward at each time depends only on its relative rank and future ranks are independent of the past. The continuation value is nonincreasing in the current time by inclusion of policies. Hence the rule skips some $l$ draws and takes the next record. Its probability for $l\ge1$ is
\[
         \frac{l}{k}\sum_{j=l+1}^k\frac1{j-1}
\]
by conditioning on the maximum position, and for $l=0$ it is $1/k$. Integral comparison gives $(l/k)\log(k/l)+O(1/k)$ uniformly for $l\ge1$, whose limiting optimum is $1/e$. Ranks are visible from the shares, giving the lower bound.

We will also use the exact same rank value if the observations are independent with CDF $x^b$ on $(0,1)$, $b>0$, and one sees all ratios among observations **so far**. Indeed the prefix maximum is independent of the whole prefix divided by that maximum. Conditional on its value $z$ and position, the others are independently drawn below $z$ and division by $z$ restores the original law. Consequently given the observed ratios at step $j$ a record still wins with probability $j/k$, and the conditional chance that the next draw is a record is $1/(j+1)$. The latter follows by averaging $1-z^b$ over the prefix maximum. Backward induction now gives exactly the same continuation values, since at the next step the two possible optimal rewards depend only on whether it is a record. In these comparisons a fallback on the last item is allowed.

**Reduction to block ratios.** Fix $d\ge2$, $m=\lfloor n/d\rfloor$, $k=d-1$. Use $k$ initial blocks of size $m$ and a final block of size $l=n-km$. Ignore wins in the final block at cost at most $l/n$. For the other wins it suffices to select the block of the largest of the first $k$ block maxima. Write $M_j$ for these maxima, $Z_j$ for the full ordered-in-time block divided by its maximum, $Q_j$ for the sum of its entries in $Z_j$, and $Y$ for the last raw block sum. Give the player **all** $Z_j$ initially, together with
\[
           H=S_n/M_1=\sum_{j\le k}(M_j/M_1)Q_j+Y/M_1,
\]
then reveal $M_j/M_1$ on block $j$. This suffices to simulate the shares block by block. We claim that in total variation, for fixed $d$ and $m\to\infty$, this experiment together with the winning block can be replaced by one in which the initial data are independent of the maxima and the latter are independent with CDF $x^{m f(1)}$, where $f(1)$ denotes the positive left limit.

First $1-M_j=O_P(1/m)$ since $\bar F(1-z)\sim f(1)z$. Conditional on $M_j=z$ its position is uniform, and the other $m-1$ rescaled observations are independent with density $z f(zu)/F(z)$ on $(0,1)$. Its ratio to $f(u)$ is
\[
       \frac{z^a}{F(z)}\,\frac{h(zu)}{h(u)}=1+O(1-z+\omega(1-z))
\]
uniformly near $z=1$. For the product density relative to $m-1$ fresh draws the second moment of the likelihood ratio is at most $(1+C(1-z+\omega(1-z))^2)^{m-1}$ since each ratio has mean one. For $m(1-z)\le A$ this is at most $\exp(Cm(A/m+\omega(A/m))^2)=1+o(1)$. By Cauchy–Schwarz the total variation tends to zero uniformly on $m(1-z)\le A$ for fixed $A$. Increase $A$ and use tightness. Thus we may replace all $Z_j$ by independent copies with one uniform position set to 1 and all other entries fresh, independently of the maxima, retaining the formula for $H$ in this comparison.

Next replace $H$ by $\sum Q_j+Y$. Conditional on the initial shapes and maxima, compare the two affinely transformed versions of $Y$. Its centered law in units $\sqrt l$ tends in total variation to a nondegenerate centered normal by the unrestricted case of §9 (finite second moment gives $a_l/\sqrt l\to\sqrt{\mathbb EX^2}$, and Gaussian densities vary continuously in scale in $L^1$). After subtracting $\sum Q_j+l\mathbb EX$ and dividing by $\sqrt l$, the first version uses multiplier $1/M_1\to1$ in probability and shift
\[
 \frac{\sum (M_j/M_1-1)Q_j+(1/M_1-1)l\mathbb EX}{\sqrt l}=o_P(1)
\]
since $Q_j\le m$ and $d$ is fixed. The triangle inequality through the normal and continuity of normal densities under shifts and positive scalings give conditional total variation tending to zero in probability, hence also on average. The new initial data are independent of the maxima.

Finally $m(1-M_j)$ has density $f(1-y/m)F(1-y/m)^{m-1}$ on $(0,m)$, tending pointwise for $y>0$ to $f(1)e^{-f(1)y}$. The same limit holds for $m(1-M_j')$ with CDF $x^{m f(1)}$ for $M_j'$. Convergence of the integrals of the densities gives total variation convergence via the pointwise minimum. A finite product and the measurable map to the ratios and winning block prove the claim.

The replacement game has value $r_k$ by the prefix-ratio calculation and independence of the initial data. Thus $\limsup p_n\le 1/d+r_{d-1}$. Letting $d\to\infty$ finishes the proof.

## 15. Scope and unsuccessful approaches

Theorems A–F and the displayed enclosures above are the proved results. No conjecture in [CONJECTURES.md](CONJECTURES.md) is used. Several tempting shortcuts would change the information available to the player.

* Convergence of ranked shares does not imply convergence of values. Theorem B shows that even vanishing perturbations on the scale of the extremes can carry decisive information when read exactly. The local estimate in §9 controls this issue by bounding the entire observed experiment after a block relaxation.
* Merely simulating the interiors of gamma blocks given their totals proves a lower comparison for the discrete value. A player at an individual jump does not yet know its block total. The outside-record recursion in §4 proves the complementary direction.
* An independent benchmark is not an automatic upper bound for observations divided by the total. The announced sum can inform a pass near a record cutoff, as quantified by (16). Conversely, a law of large numbers for the total does not imply the classical cutoff can be implemented. The example in §14 loses information at the scale needed to distinguish the top observations.
* A general first-exceedance continuation formula would require justification. In (3) the relative level changes with both residual mass and duration. The explicit gain in §6 uses the special region where at most one future jump can beat the record. Elsewhere the full recursion is retained.

The strict monotonicity proof in §5 uses independence of gamma fractions and their total. For the stable process the remaining proportions depend on the conditioned sum. Revealing a smaller jump changes that conditioning, so (8) does not supply the same sign. Strict monotonicity of $V_*$ is left open. There is no universal $V$ for the hypotheses of question 1 by Theorem B.

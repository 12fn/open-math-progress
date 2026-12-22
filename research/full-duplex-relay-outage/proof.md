# Proof

This file proves Theorems 1 and 2 of the [README](README.md). The bound on the rise and the one-variable test are in [gap-bound.md](gap-bound.md).

## Statement and scope

The conjecture of [Wang, Dong, Xu and Tao](https://doi.org/10.1109/LCOMM.2015.2411596), stated on p. 785 directly after (18), is that $`F_\gamma(T)`$ is quasiconvex in the source's power share $`q_1`$, where $`q_1+q_2=1`$. Equation numbers such as (12) and (17) refer to their letter. The three displayed formulas tagged (1), (2) and (3) below are ours. We show that the unrestricted conjecture is **false**, that every outage level in $`(0,1)`$ can have a disconnected set of admissible shares, and that a simple condition guarantees monotonicity.

Throughout we use the equivalent SINR (signal-to-interference-plus-noise ratio) of (12) and the distribution function of (13)–(17). The approximation enters the paper in (10)–(11). We make no statement about the unapproximated log determinant in (9).

## 1. Reduction to one integral

Set $`q=q_1`$, $`u=1-q=q_2`$, $`P_s=P_r=P_t`$. For positive powers, noise levels and gains, write
```math
C=\frac{P_t|h_{sr}|^2}{N_r},\quad D=\frac{P_t\pi_{sd}}{N_d},
\quad B=\frac{P_t\pi_{rd}}{N_d},\quad A=\frac{aP_t^b}{N_r}.
```
Allow $`A\ge0`$ and $`0\le b\le1`$ as in the residual model after (4). For $`b=0`$ interpret $`u^0=1`$ by continuation, with no effect on outage at $`u=0`$. Use any $`T>0`$. For example, take $`L=100,\ \tau=1`$ and
$`r=\frac{100}{101}\log_2(1+T)`$, so that $`L`$ is a multiple of the delay and (13) gives precisely $`T`$. All parameters except the power split stay fixed within each example.

The source–relay channel is fixed. Write $`|h_{sd}|^2=\pi_{sd}X`$ and $`|h_{rd}|^2=\pi_{rd}Y`$ with $`X,Y`$ independent exponentials of mean one, as in (14)–(16). Thus
```math
s=\gamma_{sr}=\frac{Cq}{1+A u^b},\qquad
\gamma_{sd}=mX,\quad m=Dq,\qquad \gamma_{rd}=BuY.
```
Here $`s`$ is deterministic for each split and varies with the split. Formula (12) gives
```math
\gamma=\frac{sBuY+(1+s)mX}{1+s+BuY},\qquad
\gamma\ge T\quad\Longleftrightarrow\quad
mX+zY\ge T,\qquad z=Bu\frac{s-T}{1+s}.
```
Both denominators used to clear the inequality are positive. For $`q>0`$ the equality event has probability zero by conditioning on $`Y`$. At $`q=0`$ outage is one. At $`q=1`$ it is $`1-e^{-T/D}`$.

Write $`F(q)=\Pr(\gamma<T)`$ and $`S=1-F`$. For $`m,z>0`$, conditioning on $`Y`$ gives exactly the integral (14) of the letter after rescaling its variable to mean one and discarding its zero tail,
```math
F(q)=\int_0^{T/z}\left(1-e^{(zy-T)/m}\right)e^{-y}\,dy .
```
The second integral is $`e^{-T/m}\int_0^{T/z}e^{(z/m-1)y}dy`$. Consequently
```math
S(q)=
\begin{cases}
\displaystyle\frac{m e^{-T/m}-z e^{-T/z}}{m-z},&z>0,\ m\ne z,\\[4pt]
(1+T/m)e^{-T/m},&z=m>0,\\[3pt]
\displaystyle\frac{m e^{-T/m}}{m-z},&z\le0,\ m>0 .
\end{cases}\qquad\text{(1)}
```
For the last branch the conditional success integral runs to infinity with $`z/m-1<0`$. For any fixed $`q>0`$ the event boundary has zero probability, so the outage is continuous under continuous variation of $`(m,z,T)`$ with $`m,T>0`$, by dominated convergence. This also gives continuity from below at $`q=1`$.

## 2. Four finite counterexamples

In all examples $`P_t=N_r=N_d=a=b=1`$. Then $`C,D,B`$ are the squared fixed gain and the two mean squared gains, and $`A=1`$. All shares are interior, $`z>0`$ and $`m\ne z`$. The columns $`l,h`$ give strict inequalities $`l<KF(q)<h`$.

| Example | $`C,D,B,T`$ | $`K`$ | $`q`$ | $`l`$ | $`h`$ |
|---|---|---:|---:|---:|---:|
| equal gains | $`10000,1,1,2`$ | $`10^6`$ | $`1/5`$ | 891208 | 891209 |
| | | $`10^6`$ | $`1/2`$ | 908553 | 908554 |
| | | $`10^6`$ | $`19/20`$ | 871421 | 871422 |
| unequal gains | $`100,1,2,5`$ | $`10^6`$ | $`3/10`$ | 992448 | 992449 |
| | | $`10^6`$ | $`7/10`$ | 996937 | 996938 |
| | | $`10^6`$ | $`9/10`$ | 995130 | 995131 |
| low outage A | $`1000,100,100199/100000,1`$ | $`10^{12}`$ | $`19/20`$ | 9950145068 | 9950145069 |
| | | $`10^{12}`$ | $`99/100`$ | 9950166438 | 9950166439 |
| | | $`10^{12}`$ | $`999/1000`$ | 9950166359 | 9950166360 |
| low outage B | $`10000,100,19991999/19998000,1`$ | $`10^{12}`$ | $`449/500`$ | 9950203581 | 9950203582 |
| | | $`10^{12}`$ | $`237/250`$ | 9950300854 | 9950300855 |
| | | $`10^{12}`$ | $`99999/100000`$ | 9950166300 | 9950166301 |

Each triple $`q_L<q_M<q_R`$ satisfies
```math
F(q_M)>\max\{F(q_L),F(q_R)\},
```
because the lower bound in the middle exceeds both outer upper bounds. A set $`\{q:F(q)\le c\}`$ of a quasiconvex function contains the whole segment between any two of its points. With $`c=\max\{F(q_L),F(q_R)\}`$ this fails. In examples A and B all three outages are below $`1/100`$.

### Why the equal-gains example works

Let $`D=B=1`$ and let $`C\to\infty`$ at a fixed share $`0<q<1`$. Then $`m=q`$ and $`z\to1-q`$, so success becomes $`qX+(1-q)Y\ge T`$, which is symmetric in $`q\leftrightarrow1-q`$. At $`q=1/2`$ its probability is $`(1+2T)e^{-2T}`$. As $`q\to1`$ or $`q\to0`$ it tends to $`e^{-T}`$. The middle is worse than both ends as soon as
```math
(1+2T)e^{-T}<1,
```
that is, for $`T>1.2564\ldots`$. For $`T=2`$ the limiting outages are $`0.9084`$ in the middle and $`0.8647`$ at the ends. Three fixed shares with strict inequalities keep them for all sufficiently large finite $`C`$, since $`F`$ converges at each of them. This limit is the known problem of two transmit antennas, see [PRIOR_WORK.md](PRIOR_WORK.md).

### Exact arithmetic certificate

For $`t>0`$ let $`P_n(t)=\sum_{j=0}^n(-t)^j/j!`$. Taylor's theorem about zero has remainder $`e^{-\xi}(-t)^{n+1}/(n+1)!`$ with $`0<\xi<t`$. Hence
```math
P_{89}(t)<e^{-t}<P_{90}(t).
```
This holds even if the first terms increase in magnitude. For $`t\ge40`$ the checker uses $`0<e^{-t}<2^{-\lfloor t\rfloor}`$ instead, since $`e>2`$.

To reproduce the table, for each row form
```math
\lambda_d=1/(Dq),\quad\lambda_r=1/(Bu),\quad
c=\lambda_d(T-s)/(1+s).
```
Check $`c<0`$ and $`\lambda_r+c\ne0`$. In (17) the two terms added to one in the outage have coefficient and positive argument
```math
\left(-\frac{\lambda_r}{\lambda_r+c},\lambda_dT\right),\qquad
\left(-\frac{c}{\lambda_r+c},\frac{\lambda_r(1+s)T}{s-T}\right).
```
These equal the two signed terms of $`1-S`$ in (1) because $`c/\lambda_r=-z/m`$. Multiply each exponential interval by its coefficient, exchanging the ends if negative, then add both to one. The program `check.py` evaluates each polynomial by starting at one and replacing $`v`$ by $`1-tv/k`$ for $`k=n,n-1,\ldots,1`$. All operations are rational. The file `certificates.json` records the inputs and the bounding integers. A separate Lean proof evaluates the integral and verifies the bounds of the first three examples with different exponential estimates.

## 3. Every prescribed outage level can fail

**Theorem.** Fix $`T>0`$, any finite $`A\ge0`$, any $`b\in[0,1]`$, an outage target $`p\in(0,1)`$ and $`\epsilon,\delta>0`$. There are finite positive $`C,D,B`$ and
```math
\max(0,1-\delta)<q_L<q_M<q_R<1
```
such that $`F(q_L),F(q_R)<p<F(q_M)`$ and all three outages lie within $`\epsilon`$ of $`p`$. The same strict statements hold throughout some open neighborhood of the chosen $`(C,D,B)`$. Thus no positive outage cutoff alone guarantees interval sublevels uniformly over channels.

**Proof.** Put $`k=-\log(1-p)>0`$ (natural logarithm) and start with $`D_0=T/k`$. At $`q=1`$ success equals $`e^{-k}`$. Parameterize $`q=1/(1+t)`$, $`t>0`$, and $`B=\alpha T`$, $`\alpha>0`$.

First take the pointwise limit $`C\to\infty`$ for fixed $`t`$. Then $`z\to Bu`$, $`m=D_0/(1+t)`$, and $`z/m\to\alpha kt`$. Whenever $`\alpha kt<1`$, (1) gives the limiting success divided by $`e^{-k}`$ as
```math
R_\alpha(t)=
\frac{e^{-kt}-\alpha kt\exp\big(k-(1+t)/(\alpha t)\big)}
{1-\alpha kt}.
```
For fixed $`\alpha>0`$ the second numerator term is $`o(t^2)`$ at $`0^+`$, since $`e^x\ge x^2/2`$ for $`x>0`$ applied to $`x=1/(\alpha t)`$ bounds it by a constant times $`t^3`$. Taylor expansion of the first term gives
```math
R_1(t)=1+\tfrac12 k^2t^2+o(t^2),\qquad
R_\alpha(t)=1-(1-\alpha)kt+O(t^2)\quad(0<\alpha<1).
```
The first expansion has positive quadratic coefficient. Choose $`t_L>0`$ sufficiently small that $`kt_L<1`$, $`q_L>\max(0,1-\delta)`$ and limiting outage at $`\alpha=1`$ lies strictly between $`p-\epsilon`$ and $`p`$. By continuity at this fixed $`t_L`$, choose $`\alpha<1`$ positive and close enough to one to retain those inequalities. Fix this $`\alpha`$. The second expansion has negative linear coefficient. Choose $`0<t_M<t_L`$ so small that limiting outage at $`q_M=1/(1+t_M)`$ lies strictly between $`p`$ and $`p+\epsilon`$.

The two sites are now fixed, so pointwise convergence suffices. Take a single sufficiently large **finite** $`C`$ retaining both pairs of strict inequalities and $`0<z<m`$ at both sites. Increase $`D`$ slightly above $`D_0`$. By continuity both sites retain their inequalities, while $`F(1)=1-e^{-T/D}`$ is now strictly between $`p-\epsilon`$ and $`p`$. Continuity in $`q`$ yields a $`q_R\in(q_M,1)`$ with the same strict bounds. Finally, continuity at the three fixed shares preserves all inequalities for sufficiently small parameter perturbations. This proves the theorem. $`\square`$

In particular, taking $`\epsilon<\min(p,1-p)`$ as small as desired produces strict reversals even in a narrow band about the target. The construction gives no uniform lower bound on the size of the reversal.

## 4. A sufficient safe parameter range

The case $`C\le T`$ below is an immediate corollary of (14) and the second branch of (17) in the paper.

Set $`H=B\max(0,(C-T)/(1+C))`$. If $`C\le T`$ then $`F`$ is nonincreasing throughout. If $`C>T`$, a sufficient condition for the same conclusion is
```math
\boxed{H\left(1+\frac{C-T}{D}\right)\le T.}\qquad\text{(2)}
```
More locally, for $`0<q_0<1`$ the condition
```math
H\left(1+\frac{T(1-q_0)}{Dq_0}\right)\le T\qquad\text{(3)}
```
suffices for $`F`$ to be nonincreasing on $`[q_0,1]`$. These conditions hold uniformly over the allowed residual parameters.

**Proof.** The function $`s`$ increases on $`(0,1)`$ since its numerator increases and its positive denominator is nonincreasing. Thus $`f=(s-T)/(1+s)`$ increases as well. While $`s\le T`$, $`z=B(1-q)f`$ is nondecreasing, as is $`m`$. The event $`mX+zY\ge T`$ can only grow. This covers $`C\le T`$ since $`s\le Cq`$.

In the region $`s>T`$, $`q<1`$, we have $`0<z\le H(1-q)`$ and $`z'=B((1-q)f'-f)\ge-H`$. Under (3), for $`q\ge q_0`$,
```math
z-qz'\le H\le T\left(1-\frac{H(1-q)}{Dq}\right)
\le T(1-z/m).
```
Since $`H>0`$ here, $`\lambda=1-z/m>0`$. Differentiate the finite integral in §1 with respect to $`q`$. Its integrand is smooth locally and vanishes at the moving upper limit, so
```math
S'(q)=\frac{e^{-T/m}}{mq}
\int_0^{T/z}\left[T-(z-qz')y\right]e^{-\lambda y}\,dy.
```
If $`z-qz'\le0`$ this is positive. Otherwise use $`z-qz'\le T\lambda`$. The integral is at least
$`T\int_0^{T/z}(1-\lambda y)e^{-\lambda y}dy =T(T/z)e^{-\lambda T/z}>0`$.
Continuity joins the branches and extends the result to $`q=1`$. For (2) use $`q_0=T/C`$ in (3). Below that share $`s\le T`$ automatically, and $`F(0)=1`$. $`\square`$

Monotonicity gives quasiconvexity on the indicated interval. Failure of a sufficient condition does not decide the shape of a particular curve.

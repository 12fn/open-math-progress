# One Poisson count per block at every capacity

## 1. Theorem and strategy

Use the independent weighted Bernoulli problem of [the supplied proof](base/proof.md), with arbitrary fixed order, optimal adaptive online value and the expected sum of the best $k$ realized offers as comparator. For independent nonnegative integer counts $X_1,\ldots,X_{k-1}$ put $S_j=\sum_{i\le j}X_i$ and set
\[
 T=\min(\{j:1\le j<k,\ S_j<j\}\cup\{k\}),\qquad
 d_j=\mathbb E(k-S_j)^+\quad(j<k),\qquad d_k=0.
\]
Then $B=\mathbb E T$ and $D=k+1-\mathbb E d_T$. In particular $d_j$ is deterministic even when the index is chosen on a path of the counts.

**Theorem.** For every integer $k\ge1$,
\[
 \rho_k=\min_{\mu_1,\ldots,\mu_{k-1}\in[0,\infty]} B/D
 \qquad\text{with } X_j=\min(k,\operatorname{Pois}(\mu_j)),
\]
where infinity gives the constant $k$. A minimizer with all means finite exists.

We use the reduction in [base/proof.md](base/proof.md) §§1–6, in particular (7) and the equality of $\rho_k$ with the infimum for arbitrary finite Bernoulli sums in the blocks. All arguments below proving the new extremal comparison are given here. Capping any count at $k$ preserves the formula, so finite counts can be left uncapped. The result at $k=1$ is $1/2$. Take $k\ge2$.

Fix $C>1$. We will **maximize** the quantity
\[
 R=\mathbb E[C(k-T)-d_T],\qquad D-CB=k+1-Ck+R.                 \tag{1}
\]
We show there is a single vector of finite Poisson means, depending only on $k,C$, that gives $R$ at least as large as every finite Bernoulli construction. This directly compares the true two-copy expression.

Run through the blocks in increasing index order. The first copy will be called the path. If the path has counted $z$ successes, its remaining state is $m=(k-1-z)^+$. State 0 is absorbing with reward 0. At the end of block $j<k$, if still in play, stop for $m\ge k-j$. Indeed the first failure $S_j<j$ must have $S_j=j-1$, since $S_{j-1}\ge j-1$ before it. Hence on stopping $m=k-j$ and the reward is $Cm-d_j$. Reaching state 0 precludes any such failure and gives the default reward. An empty block just tests the state. Each block of Bernoulli trials is run one trial at a time, with tests only at the specified boundaries. All deficits use the full unconditional laws through those boundaries.

We construct a continuation using a rate-one Poisson process after any finite prefix. With a continuation already attached, the expected reward can only increase upon deleting the last Bernoulli trial and running the corresponding continuation from the shorter prefix. There are two effects in this comparison. Changing the trial probability moves mass between neighboring path states, and it also changes the unconditional deficit at every future stopping time. A comparison of two independent Poisson processes will handle their difference after averaging over the surviving prefix.

## 2. The Poisson continuation

Let $Y$ have the unconditional count law through a prefix, independently of a fresh rate-one Poisson process $N$. At elapsed time $t\ge0$ define
\[
 d(t)=\mathbb E(k-Y-N(t))^+,\qquad
 F(t)=\Pr(Y+N(t)<k),\qquad a(t)=C-F(t).
\]
These functions are continuous, $d'=-F$ by differentiation of the finite Poisson sums, and $d,F$ decrease weakly to zero. If $\Pr(Y<k)>0$, $F$ is strictly decreasing since $F'(t)=-\Pr(Y+N(t)=k-1)<0$ for $t>0$. In particular $a\ge C-1>0$.

Define
\[
 v_0(t)=d(t),\qquad
 v_m(t)=\int_0^\infty e^{-u}\,[v_{m-1}(t+u)-a(t+u)]^+\,du,\qquad
 U_m(t)=Cm-d(t)+v_m(t)                                         \tag{2}
\]
for $1\le m\le k-1$, with the last definition also at $m=0$, so $U_0=0$. All $v_m$ are continuous, nonnegative and weakly decreasing in time by induction and dominated convergence. They decrease weakly in $m$ as well, since $v_1(t)\le d(t)$ and the integral preserves order. The set $v_{m-1}>a$ is a bounded initial interval $[0,\theta_m)$, possibly empty ($\theta_m=0$), with
\[
 \theta_{k-1}\le\cdots\le\theta_1<\infty .
\]
Here and below all times are relative to the end of the prefix. The equality $v_{m-1}=a$ holds at most at one time by strict decrease of $F$, or never when $Y\ge k$ almost surely. At $t\ge\theta_m$ we have $v_m=0$.

Differentiating (2) after writing the integral as $e^t\int_t^\infty e^{-s}[v_{m-1}(s)-a(s)]^+ds$ gives
\[
 U_m'=F+v_m-[v_{m-1}-a]^+,\qquad
 U_m-U_{m-1}-U_m'=[a-v_{m-1}]^+\ge0.                         \tag{3}
\]
In particular $U_m'=U_m-U_{m-1}$ before $\theta_m$, and $U_m=Cm-d$ at and after it.

For a path at time $t$ in state $m>0$, wait until $\theta_m$ (stop immediately if already there or later), unless a fresh arrival first reduces the state by one. In that case repeat at the new time and state. On stopping receive $Cm_{\rm stop}-d(t_{\rm stop})$, with zero instead on exhaustion at state 0. The process driving this path has independent rate-one increments. The deficit function uses a separate copy. To see that $U_m(t)$ is exactly this rule's expectation, integrate the equality in (3) up to $b=\max(t,\theta_m)$ to get
\[
 U_m(t)=e^{t-b}(Cm-d(b))+\int_t^b e^{t-s}U_{m-1}(s)\,ds.        \tag{4}
\]
This is conditioning on the first arrival, with the state 0 identity starting induction. We will use both this realization and $U_m\ge Cm-d$ for $m>0$. No optimal stopping theorem is needed.

## 3. Two derivatives of the continuation

Suppose $Y=S+I_p$, with $S$ a fixed prefix count and $I_p$ an independent Bernoulli trial of probability $p$. Write
\[
 f(t)=\Pr(S+N(t)<k),\qquad g(t)=\Pr(S+N(t)<k-1).
\]
Thus $F=(1-p)f+pg$ and $\partial_p d=-f$. For each $p$ use (2) and its own thresholds. For any bounded continuous function $h$, denote by $L_m(h;t)$ the expectation of $h$ at the absolute stopping time in (4) starting at $t$, counting zero on exhaustion. In particular $L_0=0$. With $p$ fixed,
\[
 L_m(h;t)=e^{t-b}h(b)+\int_t^b e^{t-s}L_{m-1}(h;s)\,ds.         \tag{5}
\]
We claim
\[
 U_m'(t)=L_m(F;t),\qquad \partial_p U_m(t)=L_m(f;t)           \tag{6}
\]
for $0<p<1$, with the time derivative from the right at zero. For the first identity, $U_m'=F$ from $\theta_m$ onward, including the boundary by (3). Before it, differentiate $U_m'=U_m-U_{m-1}$ once more and integrate the resulting equation for $U_m'$ as in (4). This gives (5) with $h=F$ by induction.

For the parameter derivative, (2) implies uniform Lipschitz bounds in $p$ for each $v_m$ including the endpoints, starting with constant 1 for $d$ and increasing by at most 1 per step. Differentiate the integral using dominated convergence. The positive part's argument can be zero at only one integration time at the given $p$. Thus, with $b$ evaluated at that $p$,
\[
 \partial_p U_m(t)= f(t)+\int_t^b e^{t-s}
     [\partial_p U_{m-1}(s)-f(s)+g(s)-f(s)]\,ds .
\]
Since $f'=g-f$, the terms inside involving $f,g$ integrate to $e^{t-b}f(b)-f(t)$. This proves the second identity in (6) by (5), with no differentiation of thresholds.

Abbreviate $A_m=L_m(f;0)$, $E_m=L_m(g;0)$. Given state $m\ge1$ just before this trial, the conditional continuation reward if the trial is run is
\[
 W_m(p)=(1-p)U_m(0)+pU_{m-1}(0).
\]
The same unconditional $Y$ is used in both terms. By (3) and (6),
\[
 \begin{aligned}
 W_m'(p)&=-(U_m(0)-U_{m-1}(0))+(1-p)A_m+pA_{m-1}\\
 &\le -[(1-p)A_m+pE_m]+(1-p)A_m+pA_{m-1}\\
 &=-p(E_m-A_{m-1}).                                           \tag{7}
 \end{aligned}
\]
The remaining task is to prove the sign of the weighted sum of the differences in (7).

**Why averaging is necessary.** In fact $W_m'(p)$ need not be nonpositive in every state. Take $k\ge3$, $C=11/10$, $S\sim\operatorname{Bin}(k-1,1-\epsilon)$ with no earlier tests, and take $p=\epsilon>0$ small. In the limit at zero, $d(t)=F(t)=e^{-t}$ and
\[
 v_1(0)=\int_0^\infty e^{-u}(2e^{-u}-C)^+du=(1-C/2)^2>C-1.
\]
Thus for all sufficiently small $\epsilon$ we have $v_1(0)>a(0)$ by continuity in the capped laws (uniform in time in (2) by induction). Equation (7) is an equality for $m=2$. But $E_2\le g(0)\to0$, whereas $A_1=e^{-\theta_1}f(\theta_1)$ stays bounded below by a positive constant. Indeed $\theta_1$ is uniformly bounded since $d(t)\le\mathbb E(k-N(t))^+\to0$ and $a\ge C-1$, and $f(t)\ge e^{-t}$. Hence $W_2'(p)>0$ even though state 2 has positive probability. Here only $p$ is differentiated, with $S$ fixed at the chosen $\epsilon$.

## 4. Comparing two independent paths

Fix any thresholds as in §2. For the comparison below only their finiteness, nonnegativity and weak decrease with the state are needed. For convenience extend them to all larger positive states by setting them to zero there. For integers $m\ge1,n\ge0$, start the continuation path at time $t$ in state $m$. Independently run a second rate-one Poisson process from $t$ with allowance $n$. Write $Q_t(m,n)$ for the probability that the first path stops at positive state while the second process has used at most $n$ arrivals. Equivalently the second coordinate starts at $n$ and decreases by one on each of its arrivals, with loss when it reaches $-1$. Write $Q_t(0,n)=Q_t(m,-1)=0$. Omit the subscript at $t=0$.

**Comparison on each diagonal.** For nonnegative integers $i,j,l$ with $i\le j\le l-i$,
\[
                  Q_t(i,l-i)\le Q_t(j,l-j).                   \tag{8}
\]
This assertion only compares points up to and including the reflection of the first point.

Here are details of a proof by induction on $l$, simultaneously at all $t$. Equality for $i=j$ and the case $i=0$ are immediate. Otherwise $1\le i<j\le l-i$, in particular $l-j\ge i$. The larger first coordinate $j$ has the earlier or equal deadline $\theta_j\le\theta_i$. If $t\ge\theta_j$ its probability is 1. Otherwise look at the first arrival in either process up to $\theta_j$. With no arrival the right side wins for certain, sufficient for the inequality. For an arrival at $s<\theta_j$ the two types have equal density $e^{-2(s-t)}$ each, and the subsequent probabilities are the $Q_s$ for the decremented states. This follows from independence and the exponential waiting times. Simultaneous arrivals and equality with a fixed future deadline have probability zero.

* If $i+j<l$, compare first-coordinate decrements by applying the induction hypothesis on $l-1$ to $i-1,j-1$, and second-coordinate decrements by applying it to $i,j$.
* If $i+j=l$, the two states are $(i,j)$ and $(j,i)$. Compare the decrement leading to $(i-1,j)$ with that leading to $(j,i-1)$, and $(i,j-1)$ with $(j-1,i)$. Both comparisons are instances on $l-1$, and interchanging the types on the right is allowed by the equality of densities.

This proves (8), including the trivial initial diagonal.

## 5. Averaging over the prefix

Let $S$ count a finite prefix of independent Bernoullis. Define, extending by zero outside the supported counts,
\[
 c_i=\Pr(S=k-1-i)\quad(i\ge0).
\]
For $m\ge1$ let $w_m$ be the probability of having $S=k-1-m$ and having survived all earlier stopping tests through this prefix, just before the trial of §3. In particular no path counted by $w_m$ has reached state 0. We need two facts.

1. The sequence $c_i$ has interval support (possibly empty) and is log-concave. For completeness, convolving a sequence $u$ with a Bernoulli mass gives $y_z=q u_z+p u_{z-1}$ with $q=1-p$. Interval support is preserved. In $y_z^2-y_{z-1}y_{z+1}$ the pure terms with factors $q^2,p^2$ are nonnegative by log-concavity of $u$, and the mixed term is $pq(u_z u_{z-1}-u_{z-2}u_{z+1})\ge0$ by decreasing successive ratios on the support, or a zero outer product. Start with a point mass, then reverse and restrict the sequence.
2. There are numbers $1\ge s_1\ge s_2\ge\cdots\ge0$ with $w_m=s_m c_m$. Indeed the probability of surviving the earlier tests conditional on the current count $z$ is nondecreasing in $z$. For this argument ignore exhaustion and just impose at each tested block $j$ the lower bound $z\ge j$ for survival. This agrees with the desired events at positive remaining state by monotonicity of counts. Initially the conditional survival function is 1. On adjoining one independent trial, the new function at a supported $z$ is a weighted average of old values at $z-1,z$ with unsupported arguments omitted. At $z+1$ it averages values at $z,z+1$, so the order persists, extending through any unsupported arguments monotonically. A test multiplies by the nondecreasing indicator of meeting its lower bound. Reversing the supported counts gives the asserted $s_m$, extended monotonically as necessary.

Condition on the independent count $S$ in $f,g$ at the continuation stopping time. The second process in §4 accounts for the further increments of that copy. Thus
\[
 A_m=\sum_{n\ge0} c_n Q(m,n),\qquad
 E_m=\sum_{n\ge0} c_{n+1} Q(m,n).
\]
The shift by one is because $g$ requires strictly fewer than $k-1$ successes. The independence here is essential. It gives
\[
 H:=\sum_{m\ge1} w_m(E_m-A_{m-1})
   =\sum_{m\ge1,\ r\ge0}s_m c_m c_r
          \big[Q(m,r-1)-Q(m-1,r)\big].                         \tag{9}
\]
Terms outside the finite support can be dropped.

**Sign lemma.** $H\ge0$. Fix $l=m+r-1\ge0$. Put $q_i=Q(i,l-i)$ for $0\le i\le l$ and $q_{l+1}=0$, so also $q_0=0$. The contribution is
\[
            \sum_{i=1}^{l+1} s_i a_i(q_i-q_{i-1}),
            \qquad a_i=c_i c_{l+1-i}.                          \tag{10}
\]
The sequence $a_i$ on $0,\ldots,l+1$ is symmetric and weakly increasing up to its center. Indeed moving two supported outer indices closer together weakly increases the product by the ratio criterion for log-concavity, and a zero outer product poses no constraint. Thus $a_i$ is a nonnegative linear combination of indicators of intervals $[b,l+1-b]$ with $0\le 2b\le l+1$, using its successive increments up to the center. Similarly $s_i$ on $1,\ldots,l+1$ is a nonnegative linear combination of indicators of prefixes. For each product the nonempty intersection is an interval $[u,v]$, where $u=\max(1,b)$ and $v\le l+1-b$. Its sum is $q_v-q_{u-1}$. If $u=1$ this is nonnegative. Otherwise $u-1\le v\le l-(u-1)$, and (8) gives the sign. This proves (10) is nonnegative on every diagonal and proves the lemma.

## 6. Deleting trials and realizing the bound

Start with any finite Bernoulli blocks. Attach (2) after all their tests, which leaves the reward unchanged since any path still at positive state has stopped by the last test. More generally, at a cut after a prefix keep only the trials and tests through the cut, attaching (2) using that prefix's law to paths still in play. Compare such cut values while moving the cut backwards one operation at a time.

* Deleting a final test cannot reduce the value. For any positive state it stops, its reward is $Cm-d(0)$, at most $U_m(0)$ by (2). Other paths are unaffected. This applies also to tests of empty blocks.
* If a trial is last, vary its probability $p$ while holding the preceding prefix and its tests fixed. Rewards on earlier stops are unchanged, and the remaining contribution is $\sum_{m=1}^{k-1}w_m W_m(p)$. Here $S$ and the $w_m$ of §5 are from just before the trial, independent of its parameter. Equations (7) and (9) bound the derivative by $-pH\le0$ on $(0,1)$. Continuity at both endpoints follows from the Lipschitz bounds in §3. Thus setting $p=0$ cannot decrease the value. At zero the state and prefix law are unchanged by the trial, giving exactly the shorter construction.

After finitely many steps we obtain
\[
               R\le U_{k-1}(0)\quad\text{for }Y=0.              \tag{11}
\]
Conversely, use the thresholds for $Y=0$, setting $x_0=0$ and
\[
           x_j=\theta_{k-j},\qquad \mu_j=x_j-x_{j-1}
                     \quad(1\le j<k).
\]
Take the independent increments of one rate-one Poisson process over these successive intervals. Its first-copy rule of §2 is precisely the block test rule. In fact until the next deadline a jump can only move the deadline later or leave it fixed, since it decreases the state. At $x_j$ the test is $m\ge k-j$, and the first such failed count test has $m=k-j$. Equal deadlines are processed in increasing order of $j$, which gives the same stopping time and state, including at time zero. Exhaustion gives the default. The independent deficit is exactly $d(x_j)$. Hence (4) attains the right hand side of (11) with the required Poisson blocks.

Finally let $C=\max_{\rm Pois}D/B$, allowing infinite means. This maximum exists by continuity of the capped masses on the compact extended parameter intervals, with $B\ge1$. All saturated blocks give $C\ge(k+1)/k>1$. For this $C$ every Poisson construction has $D-CB\le0$, so (1) and (11) give the same inequality for every finite Bernoulli construction. The reverse infimum bound follows by Poisson approximation by binomials at finite means and by using $k$ sure successes at infinity, as in the supplied reduction. In particular the Poisson maximum of $D-CB$ is zero and is approached by finite Bernoulli blocks. The finite means in (11) therefore attain zero and give the ratio minimum. This proves the theorem.

Equivalently one may find $C$ as the unique zero above 1 of
$k+1-Ck+U_{k-1}(0)$ with $Y=0$. Indeed for each $C>1$ the construction and the same approximation show this expression is the maximum of $D-CB$ over the Poisson parameters. That maximum decreases by at least the increase in $C$ since $B\ge1$.

## 7. Equality cases

**Corollary.** For $k\ge2$ the minimizing Poisson parameters are unique and strictly positive and finite. In the compact family of [base/proof.md](base/proof.md) §1 the minimizing vector of capped count laws is unique as well.

Take the sharp $C$ in §6 and start with $Y=0$. Since $k+1-Ck+U_{k-1}(0)=0$, (2) gives $v_{k-1}(0)=C-1>0$. Hence $\theta_{k-1}>0$. At a positive $\theta_m$, $v_{m-1}(\theta_m)=a(\theta_m)>0$. For $m>1$ this forces $\theta_{m-1}>\theta_m$. All the means in §6 are therefore strictly positive.

First consider a prefix of pure finite Poisson blocks, followed after its tests by (2) with the unconditional prefix count law. This includes a full vector of finite Poisson blocks since no positive state survives its last test. Run on a single Poisson process from zero. Using (2) at a cut at time $x$ with $Y$ of law $\operatorname{Pois}(x)$ just translates the functions from $Y=0$ by $x$, by independent increments and (2).

The value at such a cut is at most $U_{k-1}(0)$, and equality requires every tested time $x_j$ of this prefix to be $\theta_{k-j}$. To prove this, use the following identity between successive deterministic test times $s\le t$, with $U$ evaluated for $Y=0$ throughout. Let $M(u)$ be the remaining state begun at $m$ at $s$ and decreased on each arrival down to zero with no tests in between. Then
\[
 U_m(s)-\mathbb E U_{M(t)}(t)
   =\int_s^t \mathbb E L_{M(u)}(u)\,du,\qquad
 L_i(u)=[a(u)-v_{i-1}(u)]^+\ (i>0),\qquad L_0=0.              \tag{12}
\]
Indeed the derivative of $\mathbb E U_{M(u)}(u)$ is the expected value of $U'_i+U_{i-1}-U_i$ on positive states and zero on state 0, by differentiating the finite sum over increments $0,\ldots,m-1$ and using $U_0=0$. Apply (3). At a test stopping in state $i>0$, the further loss relative to $U_i(t)$ is $v_i(t)$. Summing these nonnegative losses over the successive intervals and tests, with each new interval weighted by the probabilities of its surviving states, proves the bound.

At the first differing time $x_j$ there is positive probability of entering the interval in state $m=k-j$, by one arrival in each of the preceding, strictly positive intervals. If $x_j<\theta_m$, no arrivals in this interval gives a strictly positive test loss because $v_m(x_j)>0$ by (2). If $x_j>\theta_m$, the integral loss is strictly positive since $L_m(u)>0$ for $u>\theta_m$ by the strict threshold crossing, and there is positive probability of no further arrivals up to each such $u$ in the interval. This proves the equality assertion for pure finite prefixes.

Now suppose a minimizing vector in the compact family has a block with a positive Bernoulli trial, counting sure successes as such trials. This covers saturation by representing it with $k$ sure successes. Write each finite binomial as trials and combine independent Poisson components. Take the first block $j$ with any positive trial and put such a trial first within its block, of probability $p_*>0$. All earlier blocks are finite Poissons. The value with a continuation immediately after this trial bounds the full reward from above. Indeed approximate every Poisson by binomials, use the cut comparison of §6 on the suffix, then pass to the limit. The tests and state weights are continuous in capped block laws, and the functions $d,F$ converge uniformly in future time by conditioning on the capped prefix count. Formula (2), with positive part 1-Lipschitz and kernel of integral 1, gives uniform convergence of the continuation values by induction. The cut immediately before the trial likewise gives an upper bound on the cut after it.

Both upper bounds must then be equalities by (11), (12) and optimality. Thus the earlier pure Poisson prefix has the prescribed times. The proof of (7) still applies at the trial, and the sign lemma holds including nonnegativity on each diagonal. In fact the mass and survival facts in §5 pass to these Poisson prefixes by the same approximation, taking a convergent subsequence of the finitely many $s_m\in[0,1]$ and retaining the product inequalities for the $c_i$.

We show strict decrease for $p$ in a nonempty open subinterval of $(0,p_*)$, a contradiction.

* If $j>1$, then $S$ is Poisson of strictly positive mean, $c_1^2>c_0 c_2$ by the mass formula, and $w_1>0$. For the latter, $k-2$ arrivals in the first block and none subsequently through block $j-1$ suffice since $j-1\le k-2$. The $l=1$ contribution in (9) is
  \[
        (s_1 c_1^2-s_2 c_2 c_0)Q(1,0)>0.
  \]
  Indeed $s_1>0$, $s_2\le s_1$, and both processes can have no arrivals up to the finite deadline $\theta_1$ for the current $p$.
* If $j=1$, put $K=k-1$. Here $c_K=w_K=1$ and (9) is $Q(K,K-1)-Q(K-1,K)$. For $K=1$ the second probability is zero and the first positive. For $K>1$ and all sufficiently small positive $p$, $\theta_K>0$ by continuity of $v_K(0)$ in $p$ and its strict positivity at zero. Thus $\theta_{K-1}>\theta_K$ for these $p$ as well. The reflected comparison in §4 is strict. On the event of no arrival of either type up to $\theta_K$, the state $(K,K-1)$ wins for certain. From $(K-1,K)$, exhaustion by $K-1$ path arrivals strictly between $\theta_K$ and $\theta_{K-1}$ has positive conditional probability and prevents a win. The other part of the comparison, with a jump before $\theta_K$, still has the weak sign by §4.

Consequently (7) makes the cut inequality strict. No block with such a trial can occur at a minimum. Only finite Poissons remain, with the unique means already found. This statement concerns minimizers of the count formula.

## 8. Certified numerical evaluation

For $Y=0$ the continuation gives an efficient way to evaluate the maximum without numerical integration. Define
\[
 P(t)=\sum_{i=0}^{k-1}(k-i)t^i/i!,\qquad
 H(t)=\sum_{i=0}^{k-1}(k+1-i)t^i/i!.
\]
Then $d=e^{-t}P$ and $d+F=e^{-t}H$. On $[0,\theta_m]$ write $U_m(t)=e^t R_m(t)$, starting with $R_0=0$ everywhere. The $R_m$ are polynomials. Indeed put $J_{m-1}(t)=\int_0^t R_{m-1}(s)\,ds$. From (4),
\[
 R_m(t)=e^{-\theta_m}(mC-e^{-\theta_m}P(\theta_m))
        + J_{m-1}(\theta_m)-J_{m-1}(t).                        \tag{13}
\]
For a candidate positive deadline within the preceding polynomial's validity interval, the sign of $v_{m-1}(t)-a(t)$ is the sign of
\[
       R_{m-1}(t)+ e^{-t}(e^{-t}H(t)-mC).                       \tag{14}
\]
This uses $e^{-t}>0$. The sign changes from positive to negative at a positive deadline by §2. All deadlines at the sharp constant are positive and separated by §7.

[certify.py](certify.py) verifies [thresholds.json](thresholds.json) using integers only. Each row specifies $k$, digits $d_*$, numerator $a_*$, working precision $p_*$ and two lists of $k-1$ endpoint pairs. The result asserted is the strict interval
\[
                 a_*/10^{d_*}<\rho_k<(a_*+1)/10^{d_*}.
\]
For each ratio endpoint use its reciprocal as $C$, and check the corresponding list in increasing order of $m$. Each pair has strictly positive and increasing endpoints, with upper endpoint strictly below the previous lower endpoint when $m>1$. Check (14) strictly positive at the lower endpoint and strictly negative at the upper. Inductively this encloses the correct deadline, and (13) encloses the coefficients of the next polynomial. Integration in the basis $t^i/i!$ just prepends a zero coefficient. At the end check $k+1-kC+R_{k-1}(0)$ strictly negative for the lower ratio endpoint and strictly positive for the upper, sufficient by §6.

The time codes and all interval endpoints are in units $1/Q$, $Q=10^{p_*}$. Add endpoints exactly, negate by reversing signs and order, and multiply by taking all four products, rounding the extremes outwards after division by $Q$. Division by a positive integer also rounds outwards. Polynomials use descending nested evaluation with the term at stage $i$ equal to the coefficient plus $t$ times the preceding result divided by $i+1$. For the exponential, divide the time interval by $2^r$ for an integer $r$ chosen in the code and verify the reduced argument is in $[0,1]$. At this argument the partial sums of the alternating series for $e^{-x}$ at odd and even degrees bound it from below and above respectively. Evaluate each by descending through $i=n,\ldots,1$ with $y\gets 1-xy/i$ from $y=1$, then square the enclosure $r$ times. This proves the checker specification. [propose.py](propose.py) only searches for the input and its convergence is unnecessary for verification.

The certified results include
\[
       0.7215743822841827184753380 < \rho_4 <
       0.7215743822841827184753381 .
\]
The all-capacity argument and equality cases are independent of the numerical checks.

## 9. The ordered-mean directions

This optional section resolves the local sign question in [TARGET.md](TARGET.md). Allow each block $j$ to use the ordered Poisson CDF parameters of [base/proof.md](base/proof.md) §8, retaining coordinates $0,\ldots,k-j-1$ and repeating the last parameter through index $k-1$. At the sharp Poisson vector, **every nonempty proper prefix of the retained parameters has strictly positive directional derivative of $B/D$** when raised at unit speed. The common shift has derivative zero. This is a strict local minimum even for the ordered relaxation.

Write $K=k-1$, take $C$ sharp, and consider block $j$ of mean $\mu_j$. For $i=0,\ldots,k-1$, increasing the matched mean for cutoff $i$ at unit speed moves mass at rate $\pi_i=e^{-\mu_j}\mu_j^i/i!$ from $i$ to $i+1$, since the CDF derivative is $-\pi_i$. In particular the last retained parameter moves mass simultaneously at **all** cutoffs from $k-j-1$ to $k-1$. A common shift has derivative zero by the interior optimum of §7. Fix a prefix $0,\ldots,b$, $0\le b<k-j-1$.

Use $c_n,w_m=s_m c_m$ from §5 for the prefix just before this block. These properties apply to Poisson prefixes by the limit argument in §7. On live paths $1\le m\le k-j$. Use $Q=Q_{x_j}$ at the sharp deadlines with $Y=0$ in §2, setting $Q(a,r)=0$ whenever $a\le0$ or $r<0$. The second process starts counting at $x_j$. Denote the directional derivative by a dot. Then
\[
 CD\,\dot{(B/D)}=C\dot B-\dot D=
 \sum_{0\le i\le b<h}\pi_i\pi_h
  \sum_{m\ge1,n\ge0} s_m c_m c_n
   [Q(m-i,n-h)-Q(m-h,n-i)].                                   \tag{15}
\]
To verify this, differentiate the negative of the reward in (1) separately in the two copies.

* In the path, moving $i$ to $i+1$ at state $m$ decreases the continuation reward by $U_{m-i}(x_j)-U_{m-i-1}(x_j)$ if $m-i>0$, and by zero otherwise. Here the deadlines remain fixed, including the test at $x_j$. Since $x_j=\theta_{k-j}\le\theta_{m-i}$, (3) gives $U_{m-i}'(x_j)$ for this difference, also at equality because the deadline is positive and $v_{m-i-1}=a$ there. By (6) for time (whose proof applies to any $Y$), this is the probability that the independent count is below $k$ at the positive-state stop, counting zero on exhaustion. Resolving the independent count before and in block $j$ as $k-1-n$ and $h$ gives $Q(m-i,n-h)$, with weights $c_n\pi_h$.
* In the independent copy, moving $i$ to $i+1$ reduces the deficit by one if that copy is still below $k$ at a positive-state stop from block $j$ onward. This increases the reward. Resolving the path count in block $j$ as $h$ gives the subtracted term $Q(m-h,n-i)$ with the same weights.

Multiply by the path weights and the rates $\pi_i$. Terms with both $i,h\le b$ cancel by antisymmetry, giving (15). We may use uncapped Poisson masses for $h$ since all sufficiently large counts contribute zero.

For each $i<h$ the inner sum is nonnegative. Here are details extending (10) to a shift $d=h-i$. Put $a=m-i,r=n-i$. Terms with $a\le0$ or $r<0$ vanish. Include $a=0$ with $s_0=1$ if needed. Set $l=a+r-d$. Both terms vanish for $l<0$. Otherwise let $q_z=Q(z,l-z)$ for all integer $z$, zero outside $[1,l]$. On this diagonal we have
\[
 \sum_{a=0}^{l+d} s_{a+i}\,c_{a+i}c_{l+d-a+i}\,(q_a-q_{a-d}).
\]
As in §5, the product of masses is a nonnegative combination of centered interval indicators on $[0,l+d]$. Intersect with prefixes from the survival weights. Every nonempty intersection $[u,v]$ satisfies $u+v\le l+d$. Cancel any overlap between $[u,v]$ and $[u-d,v-d]$ in the difference of their $q$ sums. Each remaining index $y$ in the second interval is below $u$ and pairs bijectively with $x=u+v-d-y$ in the remaining first interval, above $v-d$. Thus $y<x$ and $y+x\le l$. If $y\le0$ use $q_y=0$, and otherwise (8) gives $q_y\le q_x$.

The pair $i=0,h=K$ makes a strictly positive contribution. Indeed $m\le K$ kills its second term, $c_K>0$ since the earlier means are finite, and $Q(m,0)>0$ for $m>0$ by no further arrivals through the deadline. Some $w_m>0$ by one arrival in each preceding block. Both Poisson masses are positive by §7. This proves the strict sign. In a sufficiently small neighborhood, all these finitely many prefix derivatives stay positive by smoothness and $D>0$. Each ordered block is a constant list at its last retained mean plus nonnegative multiples of the proper prefix vectors, with coefficients the adjacent drops. Removing these increments along the straight segment to the constant lists strictly reduces the ratio if any increment was positive. On constant lists use uniqueness from §7. This proves strict local minimality. No global conclusion on the enlarged ordered-mean domain is needed or drawn.

### Direct check by counts

[crosscheck.py](crosscheck.py) uses the integer interval primitives of §8 and a separate calculation. It verifies the certificates first. The sharp deadlines lie between those for the two ratio endpoints, since increasing $C$ increases $a$ and weakly decreases every $v_m$ by induction in (2). The code rounds the bracket endpoints out to at most $d_*+24$ decimal places for these checks.

In the forward recursion store the live mass at each total $z<k-1$, starting at zero successes with probability 1. Convolve with the block Poisson masses, record and remove mass $f_j$ at $z=j-1$, and discard totals $\ge k-1$ since they give the default. Compute
\[
 B=k-\sum_{j<k}(k-j)f_j,\quad D=k+1-\sum_{j<k}f_j d_j
\]
with $d_j$ from the unconditional Poisson law of mean $x_j$. Check $B-rD$ strictly positive and negative at the lower and upper ratio endpoints $r$ respectively, using the corresponding deadlines. At the sharp point check the interval contains zero.

For an independent calculation of the derivative at the sharp point write $r=\rho_k$. Use backward values $V_j(z)$ after block $j$ on a path still in play before that block, equal to $j+r d_j$ if $z<j$, and otherwise the expectation of $V_{j+1}$ after the next increment. Use $k$ for the default and for totals $z\ge k-1$. These values account for $B-rD$ up to a constant. For a transfer at cutoff $i$ the derivative of $B-rD$ per unit of transferred mass is
\[
 \sum_z w^{(j)}(z) [V_j(z+i+1)-V_j(z+i)]
   -r\sum_{l=j}^{k-1} f_l\Pr(\operatorname{Pois}(x_l-\mu_j)<k-i),
\]
where $w^{(j)}(z)$ is the stored live mass before block $j$. The two terms are path and independent-copy changes respectively. Sum with weights $\pi_i$ through each proper prefix and divide by $D$ for the ratio derivative. For the common change sum through $k-1$ and check inclusion of zero. The code also checks that the last increment is strictly largest at each tested capacity greater than two, by subtracting consecutive deadline intervals, and verifies rejection of six altered certificates. For the 15 included capacities, all 1,237 proper prefixes pass strict interval checks. In particular the minimum ratio derivative at $k=12$ is in $[1.91482,1.91483]\cdot 10^{-8}$.

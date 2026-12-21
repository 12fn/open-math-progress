# Weighted Bernoulli rewards are extremal

**Theorem.** For every positive integer $k$, let $r_k$ be the infimum of the ratio of the optimal online expected sum to the expected sum of the largest $k$ realizations. The player observes the offers one by one, making irrevocable choices with at most $k$ acceptances. The list is finite, with independent nonnegative integrable offers, known ordered laws and positive denominator. The infimum permits arbitrary fixed orders and lengths. Restricting each offer to pay a fixed nonnegative amount or zero gives infimum $\rho_k$. Then $r_k=\rho_k$.

For $k\ge4$ the shared value is $1/C$, where $C>1$ is the unique root
\[
 k+1-kC+U_{k-1}(0,0)=0
\]
with (6) below. The same formula holds for the smaller capacities. The proof uses the starting row reduction and the supplied Poisson recursion. Section 5 gives the root and Bernoulli realization directly. The new comparison uses two numbers per threshold, the sum of the past exceedance probabilities and the sum of their squares. Section 4 bounds the prophet's deficit with these numbers. Sections 6–7 show that the same correction fits the online transitions. Sections 8–9 prove the needed estimates by analysis and [certified computation](verify.py).

Sections 2 (after the increment formula) and 3 explain related approaches. The main argument can proceed directly from the increment formula to §4.

## 1. Normalization and rows

Use the conventions of [the target](TARGET.md). Write $V_j$ for the optimal expected sum with $j$ places on a suffix, $a_j=V_j-V_{j-1}$ and $P$ for the expected realized sum of the largest $k$, using zero padding. The ordered laws are known and the offers independent, integrable and nonnegative. With a new offer $X$ prepended, independence and the choice of the better action give
\[
 V'_j=V_j+\mathbb E(X-a_j)^+,\qquad
 a'_j=\mathbb E\min(a_{j-1},\max(a_j,X)),\quad a_0=\infty .
\]
The second formula follows by subtraction and proves inductively that the marginals are decreasing in the weak sense. Fix $C>1$. We want $P-CV_k\le0$ for $C=1/\rho_k$, with $\rho_k$ from [the supplied theorem](base/proof.md).

Here is the reduction of [the related proof](../prophet-general-laws/proof.md) §§3–4. Normalize the full one-place value to 1, possible since $P>0$ implies some offer has positive mean and can be taken alone. With $u_i$ the one-place value starting at $i$ and $u_{h+1}=0$, cap each $X_i$ at $u_{i+1}$. The expected excess is $u_i-u_{i+1}$. Evaluating the capped offers on the prophet’s original choices loses at most the sum of all excesses, with expectation 1. Thus $P\le D=1+$ the ordinary prophet expectation on the capped list. Replace the last capped offer (zero) by a prize of $J$ with probability $1/J$, $J\ge1$. The new positive-capacity values starting at $i$ are the old ones plus $1-u_i$. Indeed at the last offer they equal 1 and the new one-place value is always 1. For greater capacities both alternatives receive the common shift $1-u_{i+1}$ and the cap loses exactly the expected excess since the old threshold was at most $u_{i+1}$. In particular the starting online optimum is unchanged. For offers in $[0,1]$ preceding the prize the prophet expectation is within $1/J$ below $D$, since including a successful prize displaces at most one unit.

Work backwards from $(1,0,\ldots,0)$. Raise everything below $a_k$ to $a_k$ and randomly round between distinct successive marginal prices to the endpoints preserving the conditional mean. This preserves all Bellman increments by affinity and can only help the prophet by monotonicity and convexity with the other offers fixed, since the top sum is a maximum of affine functions with slopes zero and one. At each replacement the earlier offers face the same continuation values. Independent rounding is used. Hence the row law assigns mass $q_l-q_{l-1}$ to old price $a_l$, with $0=q_0\le\dots\le q_k=1$. Labels with equal prices are allowed. The update is
\[
 a'_1=1,\qquad a'_{j+1}=a_{j+1}+q_j(a_j-a_{j+1})\quad(1\le j<k).
\]
It suffices to bound $D-CA$ where $A$ is the final sum of the marginals. Conversely any finite row list is realized in the limit by the prize construction.

## 2. The rank potential

At each cut $A$ is the current sum of marginals and $D$ counts just the inserted ordinary offers plus the constant 1. Put $a_{k+1}=0$. At a cut in backwards order let $J(x)=\#\{j:a_j\ge x\}$ on $(0,1)$, $m(x)=k-J(x)$, and $Y(x)$ the count of ordinary offers already inserted reaching $x$. On $(a_{j+1},a_j)$ the new trial has probability $q_j$ and promotes the bottom fraction $q_j$ of this interval from rank $j$ to $j+1$ if $j<k$. Promotion refers to the updated deterministic marginals. The count instead gains an independent Bernoulli at each fixed level with this probability. Integrating the number of selected offers reaching each level gives
\[
 D-CA=k+1-Ck+\int_0^1[Cm(x)-\mathbb E(k-Y(x))^+]\,dx .
\]
This starts at $1-C$ and the exact increment is
\[
 \int_0^1q_{J(x)}\Pr(Y(x)<k)\,dx-C\sum_{j<k}q_j(a_j-a_{j+1}).
\]
Here $A=\int_0^1 J(x)\,dx$, and the realized number selected reaching $x$ is $\min(k,Y(x))$. The term at rank $k$ uses $q_k=1$. For fixed past, $Y(x)$ decreases pathwise as $x$ increases, so its probability of being below $k$ increases weakly.

### A first comparison and its limitation

Use $U_m(Y)$ at elapsed time zero from [the supplied continuation](base/proof.md) §§2–4. It dominates $Cm-\mathbb E(k-Y)^+$ and $U_0=0$. At sharp $C$ replacing the integrand by $U_m$ gives initial potential zero including the constant. The promotion cost
\[
 U_m(Y)-U_{m-1}(Y)
\]
increases weakly in each past trial probability. Indeed for $Y=S+I_p$ the derivative of $U_m$ in $p$ is $L_m(f)$, with $f(t)=\Pr(S+N(t)<k)$, $N$ a rate-one Poisson process and $L_m$ evaluation at the positive-state stop (zero on exhaustion), as proved in (6) there. For the same path of Poisson arrivals and the same deadlines a larger remaining state stops no later if the smaller one stops positively. Until the first stop its deadline is earlier or equal and it cannot be exhausted first. Since $f$ is nonnegative and decreasing weakly this proves the derivative sign, and continuity covers endpoints.

Consequently the change in the integral of $U_m$ on each rank interval with $m>0$ is at most the integral there of
\[
 (1-p)U_m(Y(x)+I_p)+pU_{m-1}(Y(x)+I_p)-U_m(Y(x)),\qquad p=q_j.
\]
Indeed the bottom fraction pays at least the mean promotion cost for the updated law. This comparison alone does not fix the sign of the displayed quantity. In fact the argument of [the supplied proof](base/proof.md) §3 shows that the derivative with respect to $p$ can be positive at a state even at positive probability. Sections 4–7 change the continuation to obtain an upper bound valid state by state.

## 3. A scalar recursion using conditional selection probabilities

There is an equivalent test of the universal ratio. Take any independent finite types, one draw at each time, and any offline rule selecting at most $k$. Write $d_i$ for the random conditional probability of selection given type $i$ (i.e. given just the draw at time $i$). Then $d_i\in[0,1]$. Start $u_1=\cdots=u_k=0$. For each time in chronological order update simultaneously by
\[
 u'_1=u_1+\mathbb E d_i,\qquad
 u'_{j+1}=u_{j+1}+\mathbb E(d_i-C+u_j-u_{j+1})^+\quad(1\le j<k).       \tag{1}
\]
The universal inequality $P\le CV_k$ holds if and only if every such test ends with $u_k\le C-1$.

For sufficiency let $B$ be the number already served online. Interpret $u_j=C\mathbb E(B-j+1)^+$. Given the type, serve a fraction $d_i/C$ of probability mass, taking the lowest values of $B$ first with randomization at the boundary. This is possible since $C\Pr(B=k)=u_k\le C-1$ on every prefix by monotonicity and the final bound. Types are independent of $B$. The mass taken at $B\ge j$ is $(d_i/C-1+\Pr(B\ge j))^+$, giving (1). Applied to the prophet's rule the conditional service probabilities give $P/C$. The finite laws suffice by §1.

Conversely for a finite type space consider the compact convex hull of the vectors of conditional service probabilities of deterministic online policies, dropping zero-probability types. This includes all randomized rules by presampling their randomness. Its nonnegative lower closure is achieved too, by simulated service and independent thinning. If the target vector $d_i/C$ is infeasible, separation from the convex set extended by the negative orthant gives a nonnegative linear functional strictly larger on the target. The extension is closed by compactness. Take each coefficient divided by that type's probability as its reward. The offline rule obtains strictly more than $C$ times the online optimum even allowing the online policy to see the full types. Thus the universal inequality implies feasibility for every rule. Append a new independent type with a special event of probability $\epsilon$, select that time on this event and discard all earlier selections then. The old demands become $(1-\epsilon)d_i$, and the final event requires free space with probability at least $1/C$. For any feasible exact service rule, its scaled expectations of $(B-j+1)^+$ are at least those in (1) for the same demands. Indeed at least the indicated positive part must be taken at $B\ge j$, and the update of $u_{j+1}$ is the expectation of $\max(u_{j+1},d_i-C+u_j)$, increasing in both arguments. Hence the scaled recursion on the original times with demands $(1-\epsilon)d_i$ ends at $u_k\le C-1$. Pass to the limit by continuity.

If $R_i(p)$ denotes the integral of the highest $p$ fraction of $d_i$ (using fractions of atoms), the increment in (1) at $j+1$ is the maximum of $R_i(p)-p(C-u_j+u_{j+1})$ over $[0,1]$. For arbitrary $p_i$,
\[
 \sum_i R_i(p_i)\le\mathbb E\min(k,\textstyle\sum I_{p_i})                \tag{2}
\]
with independent Bernoullis. Indeed flag each type in its highest fraction using fresh coins. The expected number selected among flags is the left side. This inequality makes the two-copy obstruction explicit.

## 4. A Poisson error bound for the expected deficit

Put $d(t)=\mathbb E(k-N(t))^+$, $F(t)=\Pr(N(t)<k)$ for a rate-one Poisson process. If $S$ is a sum of independent Bernoullis of probabilities $p_i$, $t=\sum p_i$, then
\[
 \mathbb E(k-S)^+\ \ge\ d(t)-\lambda\sum p_i^2,\qquad
 \lambda=\lambda_k=\frac{4^{k-1}}{k\binom{2k}k}.                         \tag{3}
\]
We will use slightly smaller valid coefficients for $k=4,5$. Here are details of the Poisson Stein argument, including the constants.

Take $t>0$, since the case of zero mean is trivial. Write $\pi_n=e^{-t}t^n/n!$, $h=\mathbb E(N(t)-k)^+$. Solve
\[
 t f(n+1)-n f(n)=(n-k)^+-h\quad(n\ge0).
\]
Adding 1 to $f$ gives the solution for $(k-n)^+-d(t)$ by $d(t)-h=k-t$. Multiplication by $\pi_n$ and telescoping give
\[
 -f(n+1)=\frac{h}{t}\sum_{i=0}^n\pi_i/\pi_n\quad (0\le n\le k),
 \qquad
 1+f(n+1)=\frac{d(t)}t\sum_{i>n}\pi_i/\pi_n\quad(n\ge k-1).
\]
The latter uses the centered sum on the full support and the tail starting at $n+1\ge k$. On the first range the sum is increasing and convex as a sequence in $n$, by expansion in $j!\binom nj/t^j$ for $j\ge0$. On the second it is decreasing and convex, by expansion in $t^j/\prod_{l=1}^j(n+l)$ for $j\ge1$, each summand log-convex in $n$. Thus the largest drop $f(n)-f(n+1)$ for $n\ge1$ is at $n=k$. By the recurrence and $d=(k-t)F+t\pi_{k-1}$ it equals
\[
 L(t)=\frac{d(t)h}{t^2\pi_{k-1}} .
\]
Write $S_i$ for the sum omitting trial $i$. Taking expectations of the recurrence at $S$ gives
\[
 d(t)-\mathbb E(k-S)^+=h-\mathbb E(S-k)^+
  =\sum_i p_i^2\mathbb E[f(S_i+1)-f(S_i+2)].
\]
It remains to bound $L$. Multiplying the two series for $d,h$ gives
\[
 L(t)=e^{-t}\sum_{n\ge0} c(k,n+1)\frac{t^n}{n!},\qquad
 c(a,b)=\sum_{0\le i<\min(a,b)}
 (a-i)(b-i)\frac{(a-1)!(b-1)!}{i!(a+b-i)!}.                       \tag{4}
\]

We show $c(a,b)$ is maximized at $b=a$ for fixed positive integer $a$. Write $N=a+b$, $M=\max(a,b)$, $m=\min(a,b)$, $z=M-m$, $r=a-i$, $s=b-i$, $w_i=(a-1)!(b-1)!/[i!(N-i)!]$, $W=\sum_{i<m}w_i$, $c=c(a,b)$. All unmarked sums here run from $i=0$ to $m-1$. The telescoping rule
\[
 \sum (r+s)w_i g_i = m w_m g_{m-1}+\sum_{1\le i<m}i w_i(g_{i-1}-g_i)
\]
follows from $(N-i)w_i=(i+1)w_{i+1}$. With $g_i=1,r+s,rs$ in order this yields
\[
 \sum (r+s)w_i=1/M,\quad
 \sum (r+s)^2w_i=(z+1)/M+NW,\quad
 \sum (r+s)rs w_i=1.
\]
For the last identity, $g_{m-1}=z+1$, $g_{i-1}-g_i=r+s+1$, and $\sum i(r+s+1)w_i=(m-1)/M$ by the same rule with $g_i=i$. Hence $4c=(z+1)/M+(N-z^2)W$. By Cauchy–Schwarz, $B=MW$ satisfies $NB^2+(z+1)B\ge1$, whence
\[
 B\ge (z+1)/(N+2z+z^2).
\]
Indeed substituting this lower endpoint into the quadratic gives at most 1 since $N^2-2N-z^2-2z=4M(m-1)\ge0$.

For $b>1$ direct subtraction (including a zero term at $i=b-1$ if needed) gives
\[
 2(b-1)(c(a,b)-c(a,b-1))
 =2\sum r(a-rs)w_i=a/M-1+(a-b)(aW-c).
\]
If $a\ge b$, $4M(aW-c)=(N+2z+z^2)B-z-1\ge0$. If $a<b$ the right side of the difference formula is $-z(1/M+aW-c)\le0$, since
$4M(1/M+aW-c)=(N-2z+z^2)B+3-z\ge0$
by the same lower bound (after clearing the denominator the numerator is $4N+4z$). At $a=b=k$ summing the symmetric binomial second moment on half its range gives $c(k,k)=\lambda_k$ because the sum of $(k-i)^2\binom{2k}i$ over $i<k$ is $k4^{k-1}$. This proves (3).

For any integer $M_0\ge1$, multiplication of the series in (4) by $e^{(M_0-1)t}$ inside $e^{-M_0t}$ also bounds $L$ by
\[
 \sup_{n\ge0}\mathbb E c(k,1+\operatorname{Bin}(n,1/M_0)).
                                                                    \tag{5}
\]
We can cap the argument of $c$ at any $b_0\ge k$ to upper bound it. Once the probability of being below the cap is small, all subsequent bounds follow by monotone coupling of the binomials.

## 5. A Poisson continuation with a bonus

For now take $k\ge4$ and a parameter $C>1$. Write $\varepsilon=C-1$. Use (3) with $\lambda=217/1000$ for $k=4$, $192/1000$ for $k=5$, and $\lambda_k$ otherwise. For the past count at a threshold set
\[
 t=\sum_i p_i,\qquad b=\lambda\sum_i p_i^2
\]
using all past probabilities at that threshold. The actual deficit is at least $d(t)-b$. Add the bonus $b$ only at a positive-state stop in the supplied Poisson continuation. More precisely, with $a=C-F$, define
\[
 v_0(t,b)=d(t)-b,\qquad
 v_m(t,b)=\int_0^\infty e^{-s}[v_{m-1}(t+s,b)-a(t+s)]^+\,ds,
 \qquad U_m=Cm-d+b+v_m.                                      \tag{6}
\]
Here $0\le m\le k-1$ and the recursion starts at 1. Thus $U_0=0$, even when $v_0<0$. For $m>0$ we have $U_m\ge Cm-d(t)+b\ge Cm-\mathbb E(k-Y(x))^+$ by (3). For $m=0$ the last quantity is nonpositive, so the integral bound holds there too. We will choose $C$ so the initial value $k+1-Ck+U_{k-1}(0,0)$ is zero, as in [the supplied proof](base/proof.md) §6.

For this choice of $C$ we use the following estimates in §§6–7. They are verified in §§8–9. Write $T$ for the root $d(T)+F(T)=C$, which exists by the supplied result. There is a cutoff $0<L\le T$ such that
\[
 \lambda\le 1/4,\quad \varepsilon>\lambda,\quad F(T)\ge2\lambda,
 \quad 2\lambda/F(t)+\lambda/a(t)\le1 \quad(0\le t\le L),     \tag{7}
\]
and if $L<T$ then $v_1(L,0)<\varepsilon-\lambda$. We will also have at least one of the bounds
\[
 \text{(i) } \varepsilon\ge11\lambda/8,\qquad
 \text{(ii) } \lambda/\varepsilon+6\lambda/(1-2\lambda)\le1 .             \tag{8}
\]

Here are the analytic facts needed for (6). Put $R_m=-\partial_t v_m$ and $H_m=\partial_b U_m$. Then $R_0=F$, $H_0=0$. For $m>0$ the function $v_m$ decreases weakly in $t,b$ and is nonnegative, directly by induction. Also $v_1\le v_0^+$ and $v_{m+1}\le v_m$ for $m\ge1$, using $a>0$. For fixed $b$ the set $v_{m-1}>a$ is a bounded initial interval $[0,\theta_m)$, possibly empty. These deadlines decrease weakly with $m$ and for the root parameter are bounded by $T$ since $F$ strictly decreases and $d'=-F$. On and beyond the deadline $v_m=0$. Writing the integral as $\exp(t)\int_t^\infty \exp(-s)[v_{m-1}(s,b)-a(s)]^+\,ds$ and differentiating gives
\[
 R_m=[v_{m-1}-a]^+-v_m,\qquad
 \partial_t U_m=F-R_m,\qquad
 U_m-U_{m-1}=\partial_t U_m+[a-v_{m-1}]^+.                     \tag{9}
\]
The derivatives are continuous, including at deadlines. For the bonus derivative, each $v_m$ is 1-Lipschitz in $b$ and the positive part has at most one exceptional integration point, so dominated convergence gives the derivative and its continuity inductively. Endpoint derivatives are one-sided. For $m>0$, both $H_m$ and $\partial_t U_m$ have the form
\[
 Z_m(t)=e^{t-u}h(u)+\int_t^u e^{t-s}Z_{m-1}(s)\,ds,
 \qquad u=\max(t,\theta_m),\quad Z_0=0,                    \tag{10}
\]
with $h=1,F$ respectively. For $H_m$ this follows by differentiating (6). For the time derivative, differentiate (9) again in the continuation interval and solve the resulting linear equation with terminal value $F$. Thus both quantities increase weakly with $m$. Indeed (10) is expectation of $h$ at the deadline stop of §2 with these fixed deadlines and zero on exhaustion. The same path comparison applies. In detail, run the states with the same Poisson jumps, decreasing by one on a jump and stopping when absolute time first reaches or passes the current deadline. With no jumps up to $u$ the stop from $m$ is at $u$. Conditioning on an earlier first jump gives the integral in (10). Until either path stops the larger state has an earlier or equal deadline, and if the smaller stops positively the larger cannot have been exhausted first. This gives the claimed order since $h$ is nonnegative and nonincreasing. In particular the promotion cost $U_m-U_{m-1}$ increases weakly with **both** $t$ and $b$.

### The root and the Bernoulli examples

Here we give the part of [the supplied Poisson argument](base/proof.md) needed to identify the constant, so the comparison can be checked without relying on its trial-deletion argument. This paragraph also works at $2\le k\le3$, with no use of (7)–(8). At $b=0$ the function of $C$ on the left of the root equation equals $1-C+v_{k-1}(0,0)$. It is continuous and strictly decreasing by (6), with limit negative at infinity since $v_{k-1}\le k$. At $C=1$ it is positive. Indeed $v_0(0,0)=k$ and inductively the integrand is positive near zero since $a(0)=0$. Continuity in $C$ at 1 follows by dominated convergence. Thus there is a unique root, and at the root every deadline at $b=0$ is positive since $v_{k-1}(0,0)=C-1>0$. In particular $T=\theta_1$.

At any $C>1$ and $b=0$, $U_m$ equals the expected payoff $Ci-d(s)$ for a positive stop at time $s$ with state $i$, zero on exhaustion, under the deadline rule just described. Indeed (9) solves to (10) with terminal term $e^{t-u}(Cm-d(u))$ in place of $e^{t-u}h(u)$ and integrand $U_{m-1}$ in place of $Z_{m-1}$. This is precisely first-arrival conditioning. In particular $U_m\ge0$ by (9) and $\partial_t U_m\ge0$ from (10), which give $U_m\ge U_{m-1}$. Waiting a deterministic length without stopping and evaluating $U$ at the new time and state cannot improve it. Differentiation of the finite sum over counts below exhaustion gives expected derivative $\partial_t U_i+U_{i-1}-U_i\le0$ on positive states, and zero at exhaustion.

For the root take times $x_j=\theta_{k-j}$ for $1\le j<k$, $x_0=0$. Run independent Poisson counts of means $x_j-x_{j-1}$ and denote prefix totals by $S_j$. Put $T_*=\min(\{j<k:S_j<j,\ j\ge1\}\cup\{k\})$. This is the deadline rule from $k-1$ at time zero. Until the first failed test, the state $k-1-S_j$ when positive is at most $k-j$ at test $j$, and the failure has $S_j=j-1$. Jumps can only delay the deadline. Exhaustion gives the default $T_*=k$. Consequently
\[
 0=k+1-Ck+U_{k-1}(0,0)
  =1+k-\sum_{j<k}\Pr(T_*=j)d(x_j)-C\mathbb E T_* .
\]

To see the finite Bernoulli realization, approximate each count by $n$ independent trials of success probability $(x_j-x_{j-1})/n$, for sufficiently large $n$. Use the same definition of $T_*$ for the resulting counts. Start with the terminal prize and work backwards. In block $j=1,\ldots,k-1$ use the marginal $a_j$ at the start of that block as the success price $t_j$ throughout the block. This price stays fixed since entries up to $j$ stay fixed. By the clamp recursion the random-rank law shifts every rank at least $j$ up by one on a success, capped at $k$, leaving smaller ranks fixed. This is a distributional statement, obtained by applying the update to all tail probabilities $a_l=\Pr(J\ge l)$ with a Bernoulli of price $a_j$. Thus we can represent the final rank by starting at 1 and applying these shifts with the independent trials. The rank freezes at $j$ at the first failed test, hence has law $T_*$. In particular $t_j=\Pr(T_*\ge j)$, including $t_k$ defined as the final $a_k$. Prepend $k$ sure offers at $t_k$, preserving the online values. The ordinary count on $(t_{j+1},t_j)$ is precisely the unconditional total through block $j$, and it reaches $k$ below $t_k$. Thus $A=\mathbb E T_*$ and $D$ is $1+k$ less the sum of the failed-test probabilities times the corresponding unconditional deficits. Independence across blocks and convergence of the finitely many count probabilities below $k$ give convergence to the Poisson formula above. Sending the prize $J$ to infinity gives ratios tending to $1/C$. This proves $r_k\le\rho_k\le 1/C$.

## 6. A differential inequality

For positive $a,F$ define the increasing function $r(v;a,F)$ for $v\ge0$ by its inverse
\[
 y(x)=\frac{A x^2}{1-x/F},\qquad A=\frac1{4a}+\frac1{2F},
 \qquad 0\le x<F.                                              \tag{11}
\]
We claim that for every $m\ge1$,
\[
 R_m(t,b)\ge r(v_m(t,b);a(t),F(t)).                             \tag{12}
\]
For $m=0$ this holds wherever $v_0\ge0$ since $R_0=F$.

Two facts give the comparison. First $\partial_F r(v;C-F,F)\le1$ for $v>0$. At fixed $x$ the derivative of $A$ along this variation is $1/(4a^2)-1/(2F^2)$. Implicit differentiation with $z=x/F$ gives
\[
 \partial_F r=\frac{z^2}{2-z}
       -\frac{A'}{A}\frac{x(1-z)}{2-z}
 \le\frac{z}{2-z}\le1,
\]
since $A'/A\ge-1/F$. Second for $v>0$, $x=r(v)$,
\[
 r(v+x+a)\ge x+x/y'(x).                                      \tag{13}
\]
In fact $q=x/y'(x)=(1-z)^2/[A(2-z)]$ is strictly less than $F-x$ since $A>1/(2F)$. Substitution gives
\[
 y(x+q)-y(x)-x=
 \frac{1-z}{A(2-z)^2-(1-z)(2-z)/F}\le\frac1{4A-2/F}=a.
\]
The inequality uses $(2-z)^2\ge4(1-z)$.

Fix $b$ and run time backwards from $\theta_m$ on the positive interval. Use a dot for this reversed derivative and put $\pi=\dot F\ge0$. There
\[
 \dot v_m=R_m,\quad v_{m-1}=v_m+R_m+a,\quad
 \dot R_m=R_{m-1}+\pi-R_m .
\]
For $0\le R_m<x=r(v_m)$ the induction hypothesis and concavity of $r$ (inverse of increasing convex $y$) give
\[
 \dot R_m\ge r(v_m+R_m+a)+\pi-R_m
       \ge R_m/y'(x)+\pi\ge \dot x.
\]
For the middle inequality interpolate in $R_m$ between 0 and $x$ using (13). For the last one differentiate $x$ as a function of $v_m$ and $F$, using $\dot v_m=R_m$ and the bound on $\partial_F r$. At the deadline $R_m=x=0$. On any open component where $R_m-x<0$ the difference is nondecreasing in reversed time, impossible by continuity at its beginning. This proves (12). See also [the Lean verification](lean/README.md) of a polynomial form of this comparison.

In particular at any positive deadline
\[
 R_{m-1}(\theta_m,b)\ge2\lambda .                             \tag{14}
\]
For $m=1$ use $F(T)$ in (7). Otherwise $v_{m-1}=a\ge \varepsilon$ implies $t\le L$ since $v_1(t,0)\ge v_{m-1}$. There $y(2\lambda)\le a$ by (7). To see this equivalence multiply through by $a(1-2\lambda/F)$ and cancel the factor $a+\lambda$. More generally (14) holds wherever $v_{m-1}\ge a$. On the continuation interval (including its right endpoint if positive) this yields the stronger comparison
\[
 \partial_t U_m-\partial_t U_{m-1}=R_{m-1}-R_m\ge2\lambda H_m.  \tag{15}
\]
Indeed subtract (10) for the two consecutive states, integrating only up to $\theta_m$ where the difference is at least $2\lambda$ by (14) and $R_m=0$. The source is the preceding difference for $m>1$ because $\theta_{m-1}\ge\theta_m$, and is zero for $m=1$. Induct using (10) with $h=1$. A zero deadline with equality at time zero uses (14) directly.

## 7. A finite trial and the telescoping inequality

For $m>0$ we claim
\[
 W(p)=(1-p)U_m(t+p,b+\lambda p^2)+pU_{m-1}(t+p,b+\lambda p^2)
          \le W(0)\qquad(0\le p\le1).                         \tag{16}
\]
Evaluate unmarked functions at the updated arguments, write $v=v_{m-1}$, and put $\delta=a-v$. By (9) and monotonicity of $H_m$ in $m$,
\[
 W'(p)\le -\delta^+-p(R_{m-1}-R_m)+2\lambda p H_m.
\]
For $\delta\le0$ use (15). For $\delta>0$ we have $R_m=0$, $H_m=1$. As $p\le1$, it suffices that
\[
                   \delta+R_{m-1}\ge2\lambda .                 \tag{17}
\]
For $m=1$ this follows since $\delta+F=C-v_0$ is nondecreasing along the update and at the first crossing gives at least $F(T)$ (if already stopped at the start, $v_0(t,b)\le d(T)$ for $t\ge T$ and $\delta+F\ge F(T)$ for $t<T$).

Now take $m>1$. We only need the derivative sign at $0<p<1$ with $W(p)>W(0)$. For $\delta>0$ the exact difference is
\[
 W(p)-W(0)=p v+\lambda p^2-\int_0^p a(t+s)\,ds-v_m(t,b).       \tag{18}
\]
Thus $v>\varepsilon-\lambda$ and the updated time lies in $[0,L]$ by (7). If $a\ge2\lambda$, (17) follows by concavity of $r$ between $0$ and $a$ and $r(a)\ge2\lambda$. Now take $a<2\lambda$. In case (8)(i) we have $F>1-5\lambda/8\ge3\lambda$. Using (7) gives
\[
 y(\lambda)\le\frac{\lambda}{4(1-\lambda/F)}
                  \le3\lambda/8\le \varepsilon-\lambda.
\]
Consequently $r(\varepsilon-\lambda)\ge\lambda$ in this case, and at $v=\varepsilon-\lambda$ we have $a-v\ge\lambda$. The concave lower bound $a-v+r(v)$ is therefore at least $2\lambda$ both at $\varepsilon-\lambda$ and at $a$, proving (17) throughout the interval.

It remains to treat $a<2\lambda$ in case (8)(ii) when $W(p)>W(0)$. Freeze the bonus at $b'=b+\lambda p^2$ and go backwards from $t+p$ for $0\le u\le p$. Throughout, $F\ge1-2\lambda$ and $a\ge \varepsilon$. Condition (ii) implies
\[
 y(4\lambda)\le4\lambda,\qquad
 r(w)\ge2\sqrt{\lambda w}\quad(0\le w\le4\lambda)
\]
by (11), since $y(x)/x^2$ is increasing. The denominator is positive by (ii). In particular if $v\ge\lambda$ we have $R_{m-1}\ge r(\lambda)\ge2\lambda$ at the updated point by (12), proving (17). Suppose $v<\lambda$. From (12), integrating the derivative of the square root until $4\lambda$ is reached, we obtain
\[
 v_{m-1}(t+p-u,b')\ge\lambda(z+u)^2,\qquad z=\sqrt{v/\lambda}\in(0,1).
\]
The right side is at most $4\lambda$ and the left side is nondecreasing in $u$. Use $b\le b'$ in (6), keep just the interval of length $p$, and bound the cost of replacing $a(t+s)$ by $\lambda$ by the integral of $a(t+s)-\lambda\ge0$. This gives
\[
 v_m(t,b)\ge\lambda\int_0^p e^{-s}[(z+p-s)^2-1]^+\,ds
             -\int_0^p(a(t+s)-\lambda)\,ds .
\]
The first integral equals $[(z+p-1)^+]^2$, by differentiating $-e^{-s}(z+p-1-s)^2$ on the positive interval. This square is at least $p(z^2+p-1)$. If $z+p\le1$ the latter is nonpositive, otherwise the difference is $(1-p)(1-z)^2$. Substitution in (18) gives $W(p)\le W(0)$, as required. Thus $W'\le0$ on each open component where $W>W(0)$, which proves (16) by continuity.

Finally integrate (6) using the time and bonus at each threshold. Both increase weakly down the threshold axis toward smaller $x$, also after the trial in each interval. The bottom fraction of the interval is promoted, so the monotone promotion cost of §5 gives the integral comparison of §2 with the new potential. Its right side is nonpositive by (16), and rank $k$ has constant potential zero. Explicitly, on an interval $I$ write $U,V$ for the two values at the updated arguments, with states $m,m-1$. For its bottom subinterval $I_0$ of length $p|I|$ the new contribution is
\[
 \int_I U-\int_{I_0}(U-V)\le\int_I((1-p)U+pV)
   \le\int_I U_m(t(x),b(x))\,dx ,
\]
where the first inequality compares the mean cost on $I_0$ with the mean over $I$ (and is equality when $p=0$ or 1). The last integral uses the old arguments. The potential starts at zero including the constant, so §5 proves $D-CA\le0$ for every finite array, subject only to the scalar checks below.

## 8. Uniform estimates on the constants

We prove the estimates for all capacities, using [a finite integer check](verify.py) in §9. The first useful observation is that any particular stopping strategy for the supplied Poisson process starting at state $k-1$ gives a lower bound on $U_{k-1}(0,0)$ for any proposed $C_0>1$ in place of $C$. We need only finitely many deterministic test times, with zero paid on exhaustion and the option of exhaustion instead of a positive stop. Indeed $U_m$ dominates the stopping payoff and zero, and waiting for a deterministic interval cannot increase expected $U$, as proved in §5. Apply these facts backwards at the test times. Thus if a strategy has expected reward at least $C_0k-k-1$, the strict decrease proved in §5 gives $C\ge C_0$.

For $k\ge64$,
\[
 \lambda\le .445/\sqrt k
\]
since $\lambda_{k+1}/\lambda_k=2k/(2k+1)$ and $\sqrt k\lambda_k$ therefore decreases, with the start checked by integers. We use the standard Stirling bounds $\sqrt{2\pi n}(n/\exp(1))^n\le n!\le\sqrt{2\pi n}(n/\exp(1))^n\exp(1/(12n))$. For a Poisson variable of integer mean $n\ge1$ let $p_n$ be the probability of $n$. Thus $p_n<.4/\sqrt n$, and $p_n>.398/\sqrt n$ for $n\ge100$. Also
\[
 .5-p_n\le\Pr(N(n)<n)\le .5 .
\]
For the upper bound pair masses at $n-1-j$ and $n+j$ for $j\ge0$. They start equal, and the right to left ratio grows by $n^2/(n^2-(j+1)^2)$ while both exist. For the lower bound let $D_j$ be the mass at $n-j$ minus that at $n+j$ for $j\ge1$. The ratio of right to left starts below 1, and changes by factors $n^2/((n+j+1)(n-j))$ increasing in $j$ until the left side vanishes. Thus $D_j$ is first nonnegative then nonpositive. Since $\sum jD_j=0$ by the mean, $\sum D_j\ge0$, proving the bound.

If $T\le k$ then $F(T)\ge F(k)\ge.45$. Otherwise $d(T)/F(T)\le d(k)/F(k)$ since conditional on being below $k$ a Poisson variable increases stochastically with its parameter (reweight the finite mass list by an increasing geometric sequence). As $d(k)=kp_k$, in both cases
\[
 F(T)\ge f_*=(1+8\sqrt k/9)^{-1}
\]
using $F(T)+d(T)=C>1$. At $F=f_*$ we have
\[
 2\lambda/F+\lambda/(C-F)
 \le .445\left(16/9+3/\sqrt k+9/(8k)\right)<1.
\]
The left side as a function of $F$ on $[f_*,1]$ is convex. Thus with $L=T$, (7) follows for $k\ge64$ once $2\lambda+\lambda/\varepsilon\le1$. The latter inequality and (8) are certified through $99999$ in §9.

### A two-time witness for all $k\ge100000$

It suffices to prove $\varepsilon\ge .45/\sqrt k$. This implies (8)(ii) and $2\lambda+\lambda/\varepsilon\le1$ by the displayed bound on $\lambda$ and $\sqrt k>316$. Put $\varepsilon_0=.45/\sqrt k$, $C_0=1+\varepsilon_0$, $u=\lfloor .19k\rfloor$, $w=5u$, and $X=N(u)$, $Y=N(w)$. Stop at $u$ if $X<u$. Otherwise stop at $w$ if $Y\le w$ and take zero in all other cases. Both stops have positive remaining state. At time $s=u,w$ the reward is
\[
 C_0(s-N(s))+\varepsilon_0(k-s)-C_0-\mathbb E(N(s)-k)^+ .
\]
The last expectation is at most $w\Pr(Y\ge k)$ by the Poisson mass recurrence and monotonicity. Markov's inequality applied to $(k/w)^Y$ bounds this product by $k\exp(-.00125 k)<.001$ since $w/k\le.95$ and $-\log(1-x)-x\ge x^2/2$ for $0\le x<1$.

The expected fluctuation $u-X$ on the first stopping event, counting zero off it, is $u p_u$. For the second event the corresponding expectation is
\[
 \mathbb E[(w-Y)\mathbf1_{X\ge u,Y\le w}]
 = w p_w\Pr(X\ge u\mid Y=w)
        -u p_u\Pr(N(w-u)\le w-u).
\]
Indeed in the $Y$ term shift the independent counts $X$ and $Y-X$ down one separately by the mass recurrence. The extra strip for the first shift is $X=u-1,Y\le w-1$. Given $Y=w$, $X$ is binomial with parameters $5u,1/5$ by division of masses. Its probability of being at least $u$ is at least half. Pair $u-1-j$ with $u+j$ as before. The right mass starts larger, and the ratio increases by factors
$((4u+1)^2-(j+1)^2)/(16(u^2-(j+1)^2))\ge1$ while both exist.

Since $\sqrt{u/k}>.435$, $\sqrt{w/k}>.974$, $p_u<.003$ and $p_{w-u}<.002$, the expected reward is at least
\[
 \sqrt k\,[.398(.435\cdot .498+.974\cdot .5)+.45\cdot .81\cdot .497]
       -C_0-.001 > .45\sqrt k-1 .
\]
Here we dropped the nonnegative second-stop $\varepsilon_0(k-w)$ and used $C_0\ge1$ on the combined positive expected fluctuation. This proves the required estimate by the first paragraph of this section.

## 9. Finite verification

Run `./run python3 verify.py` in this directory. It uses integer and rational operations only. There is no optimizer input. Here is the certificate specification.

* For $k=4,5$ use (5) with $M_0=20$, cap $b_0=13$, and propagate integer binomial weights with common denominator $20^n$, retaining overflow at the cap. Check the bound at $n=0,\ldots,200$. At 200 also upper bound the coefficients below the cap by their maximum and check again. Since the mass below the cap is nonincreasing this covers the infinite tail.
* For each $4\le k<64$ check a lower bound $C_0=1+\varepsilon_0$ by a stopping grid described below. Check directly $\lambda\le1/4$, $\varepsilon_0\ge11\lambda/8$ and $2\lambda+\lambda/\varepsilon_0\le1$. Let $T_0$ solve $F+d=C_0$, so $T\le T_0$. Enclose $T_0$ between consecutive multiples $l,u$ of $10^{-6}$ by checking the endpoint signs after bisection. Check $F(u)\ge2\lambda$. At $k\ge9$ use $L=T$ and $f=F(u)$ as a lower bound on $F(L)$. At $4\le k\le8$ put $s=l-.65$, $L=\min(T,s)$, and use $f=F(s)$. Here the extra check is
\[
 d(s)-C_0+\exp(-.65) F(l)<\varepsilon_0-\lambda .
\]
Indeed $v_1(s,0)$ decreases as $C$ increases by (6). Its value at $C_0$ is $d(s)-C_0+\exp(s-T_0)F(T_0)$ by (9) or first arrival. In all cases check $2\lambda/f+\lambda/(C_0-f)\le1$ at a lower bound on $f$. Convexity and the check at 1 prove (7).
* For $64\le k<100000$ use consecutive intervals of capacities starting at $k$ with common upper bound $w=.445\cdot10^6/\lfloor10^6\sqrt k\rfloor$ on $\lambda$, by §8. Test $2w+w/\varepsilon_0\le1$ and (8) at $w,\varepsilon_0$. All these inequalities persist under decreasing $\lambda$ and increasing $\varepsilon$. In all ranges the candidate $\varepsilon_0$ is specified by rational arithmetic in the verifier. For $k=4,\ldots,9$ use $385,337,303,278,257,241$ respectively in thousandths. Otherwise use $w=\lambda_k$ below 64 and the bound above starting at 64, taking
\[
 \varepsilon_0=\max\left(\frac{w}{1-2w},\min\left(\frac{11w}8,\frac{w(1-2w)}{1-8w}\right)\right)
\]
where the last option is ignored when $8w\ge1$.

### Checking the stopping grids

Use times $n/h$ with $h=10$ below capacity 10 and $h=1$ otherwise. Take multiples $n$ of $\max(1,\lfloor k/J\rfloor)$ from zero through the largest such multiple at most $h(k+2\lfloor\sqrt k\rfloor)$. Here $J$ is 60 below capacity 300, 20 from 300 through 999, and 8 thereafter. Work backwards through these times with values indexed by remaining state $1\le m\le k-1$. Take the maximum of zero, $C_0m-d(n/h)$ and expectation of the next values after an independent Poisson increment, with zero outside the retained states or beyond the last time. Retain only states within $5(1+\lfloor\sqrt k\rfloor)$ of $k-\lfloor n/h\rfloor$. Thus any omissions can always receive zero. Round values down in units of $1/V$ with $V=10^9$. Use upper bounds on $d$ and lower bounds on masses. This gives a lower bound on $U_{k-1}(0,0)$ for $C_0$ by §8.

For clarity on the mass computation, start at the mode $\lfloor n/h\rfloor$ with weight $Q=10^{26}$ and step each way by the Poisson ratios, rounding down to integers until zero or the left endpoint. Each factor is at most one, so each accumulated rounding loss is at most the number of steps. The checked length is below $200000$. At the first rounded zero on the left there are at most $110000$ further indices (all times are checked at most $110000$). At a rounded zero on the right, subsequent ratios are at most $t/(t+1)$ for $t=n/h$. Thus the omitted and rounding losses in the total are bounded by $200000(200000+110000+110001)<10^{12}$. Add $10^{12}$ to the computed sum for an upper bound on the normalization. Divide the rounded weights by that bound and round down again to units of $1/P$, $P=10^{12}$. At zero time use the exact point mass. The missing probability gives upper bounds on $F$ and $d$ by charging it 1 and $k$ respectively. Equivalently for a grid stop subtract the lower expected capped count from $k$.

The convolution of the nonnegative integer arrays is implemented by multiplication after packing in base $2^{96}$. All coefficients are at most $2kVP<2^{96}$ since $C_0<2$, the values never exceed $2k$, and each retained probability list has total at most 1. No carries occur. The coefficient index is the state minus the sum of the two starting indices, since the next state plus the increment is the current state.

Let $g$ be the computed initial lower bound plus $1-k\varepsilon_0$. Each grid has $g>0$. For $k\ge64$ this lower bound on the sharp $C$ covers the entire interval through $k+\lfloor g/\varepsilon_0\rfloor$. Indeed simulate the same stopping rule at $k+j$, using the old capacity to decide when to stop, with the option of exhaustion on every old zero path. Each positive stop has $j$ extra places and its deficit increases by at most $j$, so its reward cannot decrease. The root expression loses at most $j\varepsilon_0$ from the constant term. This justifies the interval jumps in the checker, which takes 174 grids in total.

## 10. Conclusion and small capacities

The scalar checks close (16) and §7 for $k\ge4$. For $k=1$ the normalized value is 1 and $D\le2$. A sure unit followed by the terminal prize approaches equality, as predicted by the root with $U_0=0$. For $k=2$ each row is represented by a sure low price followed chronologically by a Bernoulli at 1, with maximum having the row law. For $k=3$ use the supplied general-law comparison in the following explicit form. At old prices $(1,a,b)$ use chronological independent trials at $b,a,1$ with probabilities $1,(q_2-q_1)/(1-q_1),q_1$, using zero for the middle probability when $q_1=1$. Backwards the 1 trial updates the second entry to $a+q_1(1-a)$ and the third to $b+q_1(a-b)$. The $a$ trial fixes the second and brings the third to $b+q_2(a-b)$. The sure trial is inert, as in the two-place construction. Thus the marginals match at all row boundaries. The prophet can take the maximum within each group, so the Bernoulli inequality applies also to the original rows, passing to the terminal prize limit of §1.

For $k\ge4$, the lower bound $P\le CV_k$ and the realization $r_k\le\rho_k\le1/C$ identify both infima. Thus $P\le V_k/\rho_k$ in every capacity. The reverse inequality of infima follows from inclusion. Therefore
\[
                         \boxed{r_k=\rho_k\quad(k\ge1)}.
\]
At $k=2,3$ the scalar formula for $\rho_k$ is [the supplied theorem](base/proof.md) §6. For all larger capacities §5 and §7 together identify both infima with the reciprocal of the root.

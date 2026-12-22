# Choosing the largest uniform spacing

## 1. Statement and result

Yi-Shen Lin, [Optimal rules for the sequential selection of uniform spacings](https://www.tandfonline.com/doi/abs/10.1080/17442508.2020.1755286), *Stochastics* 93 (2021), 479–512, abstract, writes

> Moreover, we conjecture that the limiting optimal probability is the same as in the full-information best-choice problem.

Take the spacings $D_1,\ldots,D_n$ between consecutive members of the ordered list consisting of 0, $n-1$ independent uniform points on $[0,1]$, and 1. The observer knows $n$ and the model, sees the lengths in order and must select one on arrival, without recall. Write $p_n$ for the optimal probability of selecting the largest. Any fixed permutation, or an independent random permutation, gives the same joint distribution. Let $v_n$ be the analogous probability for independent uniform observations. All logarithms are natural.

We have read only the abstract of the article. That the player knows $n$ is our reading of it. Here $n$ counts spacings, so there are $n-1$ points. With $N$ points the value is $p_{N+1}$, and the limit is the same.

**Theorem.** For $n\ge2$, let $B=2\log n$ and
```math
R_n=\frac4n+\frac{2B}{n}\sum_{m=1}^{n-1}\left(\frac{1}{\sqrt m}+\frac{B}{m}\right).
```
Then
```math
0\le p_n-v_n\le R_n,\qquad
0\le v_n-v\le 1/n,\qquad
0\le p_n-v\le \frac5n+\frac{4B}{\sqrt n}+\frac{2B^2(1+\log n)}n .
```

This bound is only useful for very large $n$: $R_n$ first drops below 1 near $n=19{,}000$ and below $1-v$ near $n=10^5$. The rate is not claimed to be sharp.
In particular $p_n\to v$ with error $O((\log n)/\sqrt n)$. With $`J(t)=\int_0^t(e^s-1)\,ds/s`$ (continuous integrand at zero), $J(c)=1$, the limit is
```math
v=e^{-c}+(e^c-1-c)\int_c^\infty e^{-s}\,\frac{ds}{s}.
```
This is the classical full-information constant. See [Gnedin and Miretskiy (2007), §1](https://arxiv.org/abs/math/0510568) for the independent problem and its history. We derive the limit and bounds below. For $n=1$ both values are 1.

## 2. What can be transferred

Use the first index attaining a maximum throughout. Both laws have unique maxima almost surely for $n\ge2$ by densities (for spacings use the simplex density below). The answer is unchanged if every tied maximum counts. Tie conventions for observed records can also be fixed arbitrarily on these null events.

A rule for scores $Y$ has values in $`\{1,\ldots,n\}`$ and $`\{\tau\le i\}\in\sigma(Y_1,\ldots,Y_i)`$ for $`i<n`$. At $n$ this event is certain. Equivalently use Borel decision sets on prefixes and stop at the first acceptance, defaulting to $n$. Indeed, each stopping event is a preimage of a Borel set, and taking first acceptance handles even inconsistent off-support prefixes. Completing the fields changes no value, since finitely many decisions can be replaced by raw versions off a common null set. A rule allowed to pass on the last draw can only improve by taking it when still active. Independent randomization gives no improvement over the supremum for deterministic rules, by fixing the entire random seed and averaging. Finite backward induction, comparing conditional success with optimal continuation, attains these suprema. Independent rate-one exponentials give the same $v_n$ by the strictly increasing coordinate map $x\mapsto1-e^{-x}$ onto the uniform scale, invertible almost surely.

**The simplex and the total.** The density of the first $n-1$ spacings on the positive open simplex of sum less than one is $(n-1)!$, with the last coordinate the residue. Ordering gives the factorial and partial summation has determinant one. If $G$ independently has density $e^{-g}g^{n-1}/(n-1)!$ on $g>0$, then $X_i=GD_i$ are independent rate-one exponentials. Indeed the map from the first $n-1$ fractions and $g$ to all $X_i$ has absolute Jacobian $g^{n-1}$ (add the first rows to the last). This proves the converse decomposition of independent exponentials as well. We use gamma sums of integer shape $k$, which have this density with $k$ replacing $n$ by convolution, and mean and variance $k$ by addition.

A spacing player can draw $G$ privately at the start and feed $GD_i$ online to any independent-score rule. The indices of the maxima agree exactly. Fixing the seed as above gives $p_n\ge v_n$. The same normalization in reverse would require knowing an unseen sum.

**A coupling preserving every optional decision.** Take independent rate-one $E_1,\ldots,E_n$. Set $S_1=1$ and for $`i<n`$, $m=n-i$, put
```math
D_i=S_i(1-e^{-E_i/m}),\qquad S_{i+1}=S_i-D_i,\qquad D_n=S_n
```
where the last assignment is made after the recursion. The conditional density of $D_i$ at $`0<d<S_i`$ is $m(S_i-d)^{m-1}/S_i^m$, by the exponential tail. The product telescopes to $(n-1)!$, proving the spacing law. It also follows by rescaling the same recursion that conditional on any proper prefix the remaining vector divided by its remaining sum is uniform on its simplex (one remaining coordinate means a point mass).

For $`i<n`$ the inverse is $E_i=-m\log(1-D_i/S_i)$, where $`S_i=1-\sum_{j<i}D_j`$. Thus the two prefix fields agree up through $n-1$. All formulas are Borel on the positive interiors, with arbitrary default decisions allowed elsewhere. The spacing player can reconstruct every needed innovation and the exponential player can compute every needed spacing. At the final step $E_n$ remains an independent draw and $D_n$ is predictable. The event of still being active is already decided at $n-1$, so both players take $n$ on that event. This argument neither supplies $E_n$ early nor discards it from the comparison of maxima.

On this space also draw an independent $G$ as above and form $X=GD$. In this coupling $G$ is **hidden** from both players. $X$ is used only for analysis. Write $I$ for its maximizing index (also that of $D$), $K$ for that of $E$. For every shared rule the two win indicators agree on $I=K$. Taking suprema in each direction gives
```math
|p_n-v_n|\le \Pr(I\ne K).
```
In particular no equality of the final observation fields is needed.

## 3. A quantitative comparison at the two winners

Let $A_X,A_E$ be the gaps from largest to second largest, with multiplicities. If $I\ne K$ then
```math
A_X+A_E\le X_I-X_K+E_K-E_I=(X_I-E_I)+(E_K-X_K).
```
Consequently either $A_X\le X_I-E_I$ or $A_E\le E_K-X_K$. We bound these events separately, using only the marginal independent structure of each vector.

For any independent rate-one exponential sample $Z$, each index wins with probability $1/n$. Conditional on a specified index $i$ winning and on all the other scores, its gap is exponential of rate one, by conditioning $Z_i$ to exceed their maximum. This stays true with extra conditioning on any independent auxiliary variable. Also, conditional just on $i$ winning, the other scores are jointly stochastically smaller than independent exponentials in the coordinatewise order. Indeed, given the winning value $b$ and index, they are independent exponentials conditioned to lie in $(0,b)$. Generate them by $-\log(1-U_j(1-e^{-b}))$ with fresh independent uniforms $U_j$, bounded by $-\log(1-U_j)$. Mix over $b$. These two conditional statements will be used in succession.

Discard either maximum above $B$ at total probability at most $2ne^{-B}$, and either winner last at cost at most $2/n$. For $`i<n`$ put $m=n-i$.

* Suppose $I=i$. Write $z=X_i$ and $T=\sum_{j>i}X_j$. The inverse gives $E_i=m\log(1+z/T)$. For $z\le B$,
```math
z-E_i\le \frac{B}{m}\big((T-m)_++B\big).
```
Indeed $\log(1+z/T)\ge z/(T+z)$ by integration. If $T+z\le m$ the difference is nonpositive, and otherwise bound $z(T+z-m)/(T+z)$ by the displayed expression. The bound depends only on the other $X$'s. For $`i<n`$, $E_i$ is itself a function of $X_i$ and $T$, so the gap event involves no further randomness. Conditional on $I=i$ and those scores, the probability of the gap event with $z\le B$ is at most that bound, since $1-e^{-a}\le a$ for $a\ge0$. We have dropped the cap event after bounding its intersection, without conditioning the gap on the cap. Under $I=i$, $\mathbb E[(T-m)_+]\le\sqrt m$ by the stochastic comparison with a sum of $m$ fresh exponentials and Cauchy–Schwarz.

* Suppose $K=i$. Write $z=E_i$ and $`Q=GS_i=G\exp(-\sum_{j<i} E_j/(n-j))`$. Then $X_i=Q(1-e^{-z/m})$. Since $e^{z/m}\ge 1+z/m$, for $z\le B$,
```math
z-X_i\le z\frac{m+z-Q}{m+z}\le \frac{B}{m}\big((m-Q)_++B\big).
```
Given the other $E$'s and $G$ this is again a bound independent of the winning coordinate. Use the same gap estimate. The deficit $(m-Q)_+$ increases weakly with the earlier innovations for fixed $G$, so its conditional expectation under $K=i$ is bounded by its unconditional expectation. Unconditionally $Q=\sum_{j\ge i} X_j$ has gamma shape $m+1$, and dropping a summand bounds the expected deficit by $\sqrt m$.

For clarity, the first conditional estimate integrates to $\Pr(I=i,\ A_X\le X_i-E_i,\ X_i\le B)\le B(\sqrt m+B)/(nm)$, and the second gives the same bound with $K,E,X$ in place of $I,X,E$. Adding these bounds for $`i<n`$ and using $2ne^{-B}=2/n$ gives $R_n$. The integral comparisons $`\sum_{m<n}m^{-1/2}\le2\sqrt n`$ and $`\sum_{m<n}1/m\le1+\log n`$ give the claimed simplified bound once §4 is proved.

## 4. Independent dynamic program and the limiting constant

Here and below, at a record the stop payoff is the conditional probability that no later score exceeds it. The continuation value is the optimal probability of selecting a later maximum beating the record. A nonrecord has zero stop payoff. The expected optimal value equals the **sum over times of the expected positive parts of stop minus continuation**, on the original, unstopped observations. Indeed let $W_i$ be the optimal conditional value from draw $i$ onward after seeing that draw, and $W_{n+1}=0$. If $H_i$ is the conditional stop payoff and $C_i=\mathbb E[W_{i+1}\mid\mathcal F_i]$, backward induction gives $W_i=C_i+(H_i-C_i)_+$. Take expectations and telescope. This includes the final record contribution $1/n$ by symmetry.

For uniforms with $m\ge1$ future draws and current record $u$, the stop payoff $u^m$ increases strictly, while continuation decreases weakly. For the latter, the set of possible future policies is fixed and winning becomes harder for each as the outside record rises. Continuation is continuous, since changing that level can change any fixed policy's payoff by at most the probability that the future maximum lies between the levels. Thus there is one cut $d_m$ where the two agree, with stopping optimal above it. At zero continuing gives positive probability, at one stopping wins. Put $d_0=0$.

We have $d_m>d_{m-1}$. For $m=1$ this follows directly. For $m>1$, at $u=d_{m-1}$, if the next draw is below $u$, optimal play after observing it yields the continuation payoff against $u$ with $m-1$ draws, equal to $u^{m-1}$. This branch already contributes $u^m$. Above $u$ there is additional positive chance of success. Hence the strict inequality. With $u\ge d_{m-1}$ and the current draw passed, the first later exceedance, if any, will be taken. If there is none, even the forced final acceptance loses.

By exchangeability, with $k>0$ exceedances the first of them wins with probability $1/k$. Equivalently, summing over the time $h$ of the first exceedance, the continuation value in this region is
```math
\sum_{h=1}^m u^{h-1}\int_u^1 y^{m-h}\,dy
= u^m\sum_{j=1}^m\frac{u^{-j}-1}{j}\qquad (u>0).
```
Thus, writing $F_m(u)=1-\sum_{j=1}^m(u^{-j}-1)/j$, $F_0=1$, for $m\ge1$ the unique root of the strictly increasing $F_m$ is $d_m$ and the positive gain at a record is $u^m(F_m(u))_+$. This holds also below $d_{m-1}$ since there both positive parts vanish. The earlier $n-m-1$ draws lie below $u$ with probability $u^{n-m-1}$. Substitute $u=e^{-x/n}$ in the gain sum to get
```math
v_n=\int_0^\infty e^{-x}\frac1n\sum_{m=0}^{n-1}
\left(1-\sum_{j=1}^m\frac{e^{jx/n}-1}{j}\right)_+dx.
```
The inner sum over $j$ is a right rectangle sum with mesh $1/n$ for $`f_x(t)=(e^{xt}-1)/t=\int_0^x e^{st}\,ds`$, nonnegative and increasing. It lies between $J(mx/n)$ and $J((m+1)x/n)$, by integrating on the intervals immediately to the left and right of its sample points. Therefore the average over $m$ lies between the right and left sums of the decreasing $g_x(t)=(1-J(tx))_+$ on $[0,1]$. The sums differ by $(g_x(0)-g_x(1))/n\le1/n$, and the integral lies between them too. Integration against $e^{-x}$ therefore gives absolute error at most $1/n$. For the sign we give a short additional argument.

For any integer $q\ge1$, divide $qn$ observations into $n$ consecutive blocks of size $q$. A player seeing each entire block at its end can simulate a $qn$-draw rule, selecting the block in which it stops. A fine-scale win implies the chosen block contains the overall maximum. For this block objective, observing each block maximum suffices. Given that maximum $b$, put it at a uniform position and fill the other positions independently uniformly on $[0,b]$. This conditional law follows by splitting the constant joint density by maximizing position. The conditional simulations use only fresh independent randomness as blocks arrive. The maxima are independent with distribution function $b^q$, so the block value is $v_n$. Hence $v_{qn}\le v_n$. Sending $q\to\infty$ gives
```math
0\le v_n-v\le 1/n,\qquad v=\int_0^\infty e^{-x}\int_0^1 g_x(t)\,dt\,dx.
```

The function $J$ increases continuously from zero to infinity. For $a=\min(x,c)$ and $x>0$, integration by parts gives $`\int_0^1 g_x(t)\,dt=(e^a-1-aJ(a))/x`$. On $(0,c)$ the integrand including $e^{-x}$ is the derivative of $e^{-x}J(x)$. Above $c$ it equals $(e^c-1-c)e^{-x}/x$. This proves the stated expression and completes the theorem.

## 5. Independent check by the spacing Bellman equation

This section derives the exact formulas used for the finite checks without using the error estimate. Lin's abstract already reports an optimal rule. This derivation makes no priority claim for such a rule.

Write $t_m$ for a cut on the **fraction of the stick present just before the current draw**, with $m$ draws still to follow. At a record of size $y$ when the sum after it is $s$, set $r=y/s$. With $m$ future spacings scaled to sum one, let $A_m(r)$ be the probability their maximum is at most $r$, and $U_m(r)$ the best probability of selecting their maximum strictly above $r$. The difference is increasing weakly, by the fixed-policy argument of §4. For $m\ge2$ both terms are continuous by the same argument, and $A_m$ increases strictly on $[1/m,1]$ because every open subinterval there contains attainable maxima on an open subset of the simplex. Below or at $1/m$, $A_m=0$ and $U_m>0$ by taking a fixed coordinate. At one $A_m=1$, $U_m=0$. There is a unique equality $r_m$, and $t_m=r_m/(1+r_m)$. For $m=1$ the future length is known. Take the record exactly when $r\ge1$, so use $r_1=1$, $t_1=1/2$, with the earlier draw winning a tie. In all cases take an optimal stopping action at indifference.

For $m\ge2$, inclusion-exclusion gives
```math
A_m(r)=\sum_{j=0}^m(-1)^j\binom mj(1-jr)_+^{m-1}.
```
Indeed imposing $j$ specified exceedances translates the simplex and scales its linear size by $1-jr$ when positive. Put $A_1(r)=\mathbf1_{r\ge1}$ and $`U_1(r)=\mathbf1_{r<1}`$. For $`0\le x<1`$, integrating over the first spacing $z$ of a unit total gives
```math
\begin{aligned}
U_{m+1}(x)/m
={}&\int_0^x(1-z)^{m-1}U_m(x/(1-z))\,dz\\
&+\int_x^1(1-z)^{m-1}
\max\{A_m(z/(1-z)),U_m(z/(1-z))\}\,dz .
\end{aligned}
```
Here $x$ is the outside record, the first integral skips a nonrecord, and the second compares stopping and continuing at a new record. The factor $m(1-z)^{m-1}$ is the first spacing density from §2. Set $U_{m+1}=0$ for $x\ge1$. The answer is $p_n=U_n(0)$. These are exact recursive specifications using algebraic cuts, since each step integrates polynomials on pieces as shown next. Roots are selected by the unique crossing above.

**Why a first-exceedance shortcut is unsafe.** A future record need not be accepted merely because it beats the outside level. For example, with unit sum and outside level $2/5$, if the next draw is in $(2/5,1/2)$ and only one draw follows, the last draw is larger. Earlier tiny observations can leave this situation possible even after many draws. The calculation uses the entire continuation function.

### Certifying the computation

The spacing certificate supplies rational proposed cuts $b_m$ (listed integers divided by $10^{24}$). Let $V_m$ be the success probability for this policy with outside record $x$, obtained by the same recursion with $V_1=U_1$, using $V$ throughout and replacing the maximum by $A_m$ for $z\ge b_m$ and $V_m$ otherwise. This policy still skips nonrecords except at the forced end. It is a genuine policy for each outside level.

Set $\epsilon_1=0$, $b_1=1/2$, $\epsilon_2=0$. For $m\ge2$ compute
```math
\rho_m=|A_m(w)-V_m(w)|,\quad w=b_m/(1-b_m),\quad
\epsilon_{m+1}=\epsilon_m+\rho_m.
```
Then $0\le U_m-V_m\le\epsilon_m$ uniformly. To verify the induction, at a nonrecord the loss is at most $\epsilon_m$. At a record of scaled level $r\ge w$ the policy stops, and $U_m(r)-A_m(r)\le U_m(w)-A_m(w)\le\epsilon_m+\rho_m$. Below $w$, if continuing is optimal the loss is at most $\epsilon_m$. Otherwise $A_m(r)-V_m(r)\le A_m(w)-U_m(w)+\epsilon_m\le\rho_m+\epsilon_m$. Average over $z$. This proof uses monotonicity of the optimal continuation function only. In addition, signs of $A_m-V_m$ at the transformed levels for $b_m\pm10^{-17}$, with margins exceeding $\epsilon_m$, certify the true optimal cut between those endpoints for $2\le m\le13$.

Here is the exact integration used by the verifier. Suppose $V_m$ has degree at most $m-1$ on each piece. Define for $u>0$
```math
F(u)=-\int_u^\infty V_m(s)s^{-m-1}\,ds,\qquad P(u)=u^m F(u).
```
On a piece with $`V_m(s)=\sum_{j<m}a_js^j`$, $`P(u)=\sum_{j<m}a_ju^j/(j-m)+C u^m`$. Take zero above one and match continuously at positive knots from right to left. Substitution $s=x/(1-z)$ makes the first integral
```math
(1-x)^m P(x/(1-x))-P(x).
```
At zero use the polynomial extension, which gives zero as required. In the second integral each piece is a polynomial since $(1-z)^{m-1}$ clears all denominators. Integrate from the right and match constants. The resulting degree is at most $m$. Split at the old $V_m$ knots, the images $a/(1+a)$ of $V_m$ and $A_m$ knots, and the new decision cut. This proves the claimed piecewise representation and the algorithm for rational policy cuts. The same derivation works with the true algebraic cuts.

The independent certificate gives brackets of width at most $10^{-50}$ (units $10^{-50}$) for each $d_m$. The verifier recomputes the signs using the binomial count of exceedances, checking the lower endpoint exceeds the previous cut's upper bound. For $k$ exceedances the signed gain is $1$ for $k=0$ and $-1/k$ for $k>0$. For each $`1\le m<n`$ it integrates from the lower endpoint $l$ to 1 using
```math
M_k=\int_l^1 u^{n-1-k}(1-u)^k\,du,\quad M_0=(1-l^n)/n,\quad
M_k=\frac{kM_{k-1}-l^{n-k}(1-l)^k}{n-k}
```
by parts, multiplying by $\binom mk$ and the signed gain. The signed integrand after summing over counts has absolute value at most one, so the total endpoint error is at most $(n-1)10^{-50}$. Include $1/n$ for the last draw.

Each game value is certified to round to the integer given in units of $10^{-15}$, with strict half-unit margin after allowing the error bound. These are rigorous enclosures of optima, not assertions that the rounded decimals are exact. As a hand check, $p_2=1$. For $m=2$ and $r\in[1/2,1]$, $A_2=2r-1$ and $U_2=2(1-r)$ since the larger of two can always be selected. Thus $t_2=3/7$. For $n=3$ and first draw $y$, the loss probability integrated against its density is
```math
\int_{1/3}^{3/7}2(3y-1)\,dy+\int_{3/7}^{1/2}4(1-2y)\,dy=1/21,
```
so $p_3=20/21$. The two integrands cover passing the maximum and accepting a nonmaximum respectively.

## 6. Certifying the decimal for the limit

The verifier brackets $c$ in $(0,1)$ by summing $`J(x)=\sum_{j\ge1}x^j/(j\,j!)`$ through 60, with remainder bounded by $2/61!$ from a geometric majorant. It rounds endpoints outward to $l,u$ of mesh $10^{-14}$ in $(1/2,1)$. For $e^x$ on this range the degree-20 sum has error below $2/21!$. For the decreasing tail integral $E_1(x)$ evaluate at both endpoints. Up to 32 the approximation is
```math
5\log 2+\log(1/x)+\sum_{k=1}^{150}\frac{(-32)^k-(-x)^k}{k\,k!}.
```
Taylor's theorem for $e^{-s}$ bounds the integrated error by $32^{151}/(151\cdot151!)$. For the logs use $`2\sum_{k\text{ odd},\,1\le k\le41} y^k/k`$ with $y=(z-1)/(z+1)\in[0,1/3]$ for argument $z$, obtained by integrating the geometric series. The error is at most $3(1/3)^{43}$. The integral beyond 32 is at most $`e^{-32}/32<(2/5)^{32}/32`$. The verifier checks these rational bounds, allows $10^{-12}$ total error for each $E_1$ evaluation and uses interval arithmetic in §1. It yields $`0.5801642<v<0.5801643`$. No decimal computation is needed for the equality of limits.

## 7. Strict comparisons suggested by the checks

For completeness, the numerical orderings $p_n>v_n$ for $n\ge2$, $`p_n<p_{n-1}`$ for $n\ge3$ and $`t_m<t_{m-1}`$ for $m\ge2$ have direct proofs.

First, use the independent rule of §4 in the random-total simulation of §2. Whenever $D_1>1/2$, taking it wins surely. With positive probability this happens and $G$ is so small that $`1-\exp(-GD_1)<d_{n-1}`$. The simulation would pass and necessarily lose. Overriding it on $D_1>1/2$ therefore gives a strict improvement.

Next, for $k\ge2$ reveal the minimum $a$ and its position in a vector of $k$ spacings before play. Delete it, subtract $a$ from each survivor and divide the survivors by $1-ka$. The resulting ordered vector is uniform on the simplex of size $k-1$, independently of this extra information. Indeed, on each choice of minimizing position take its coordinate and any $k-2$ other coordinates as free variables. The Jacobian for the new variables is $(1-ka)^{k-2}$, independent of the survivor fractions, with $`0<a<1/k`$. For $k=2$ the survivor is deterministic. The deleted position cannot win and can be simulated when reached. Thus with the extra information the value is exactly $p_{k-1}$.

For $k\ge3$ this is a strict improvement. Restrict to the event that the minimum is last and write $y$ for the first observed length. Conditional on the minimizing position, $(a,y)$ has a positive density on
```math
0<a<1/k,\qquad a<y<1-(k-1)a,
```
by the preceding change of variables. For every $`1/k<y<t_{k-2}`$ (a nonempty interval since $t_{k-2}\ge1/(k-1)$), the first survivor fraction $(y-a)/(1-ka)$ is below $t_{k-2}$ for $a$ close to zero, and above it for $a$ close to $(1-y)/(k-1)$ from below, since the fraction tends to one. Both sets have positive conditional probability. The two strict optimal actions differ by §5, including the two-survivor case. A player seeing just $y$ must therefore suffer positive conditional loss in at least one set, even allowing optimal informed play subsequently. Apply this to an attaining rule and integrate.

Finally take $k\ge3$ and outside record $r=r_{k-1}$. The extra information transforms the outside level to $(r-a)/(1-ka)>r$ since $kr>1$. Thus $U_k(r)\le U_{k-1}(r)$, while $A_k(r)>A_{k-1}(r)$ by strict increase up to one and $`r<1`$. So $`r_k<r_{k-1}`$, hence also $`t_k<t_{k-1}`$. For $k=2$ this follows from $t_2=3/7$. These arguments give no order for successive differences $p_n-v_n$.

# Accidental bias of imbalance coins

Write $`b_k=2p_k-1,\ q_k=1-p_k,\ M=\sup b_k`$, and use $`b(s)=\mathrm{sgn}(s)b_{|s|}`$, zero at zero. Start the integer chain $`D`$ at zero and put $`T_i=D_i-D_{i-1}`$. At $`k>0`$ take a step down with probability $`p_k`$ and up with probability $`q_k`$, reflect this law at negative $`k`$, and use a fair sign at zero. Thus the one-step mean is $`-b(s)`$. Write $`P`$ for the transition operator and $`C_n`$ for the covariance of the first $`n`$ steps. Reflection centers each step. Use only the states through the first barrier $`B`$ with $`p_B=1`$, or set $`B=\infty`$.

## Main result

**The bound $`1+M`$ does not extend from constant to nondecreasing coins.** (Asking for this extension was our idea. Markaryan and Rosenberger conjectured the bound only for the constant coin.) In §A an exact example uses $`n=240,\ M=1/100`$ and just one increase in the balancing probability. Section B proves that the worst eigenvalue over monotone profiles of ceiling $`M`$ stays bounded away from 1 as $`M\downarrow0`$. The exact stationary limit is at most $`1+M^2`$ for monotone profiles. From balance, 2 is an all-length bound even without monotonicity, and it equals $`1+M`$ for the big stick, Chen's design and the power family, since each has $`M=1`$. Sections 1–4 prove these claims and determine sharpness at 2.

## A. Two certified counterexamples to the monotone bound

Let $`b_k=0`$ for $`k<K`$ and $`b_k=1/100`$ for $`k\ge K`$. Write $`Q(x)=E[(\sum_i x_iT_i)^2]/\sum_i x_i^2`$. The following enclosures use concatenation of blocks, with the superscript in parentheses giving the number of repetitions.

| $`K`$ | $`n`$ | $`x`$ | $`\sum_i x_i^2`$ | $`\lfloor 10^{12} Q(x)\rfloor`$ |
|---:|---:|---|---:|---:|
| 14 | 240 | $`4^{(40)},2^{(20)},0^{(20)},(-1)^{(160)}`$ | 880 | 1010121909524 |
| 30 | 800 | $`1^{(400)},(-1)^{(400)}`$ | 800 | 1011304491543 |

In each row $`Q>1.01=1+M`$, so the largest eigenvalue exceeds the proposed bound. The second vector is a contrast. The violation in the first row is also kernel checked in [Lean](lean/Example.lean) including existence of a real eigenvalue above the bound.

Here are details of the exact computation in [check.py](check.py). Start with mass 1 and moments 0 at imbalance zero. At each state $`s`$ keep the triple $`(u,v,w)`$ of integer path-weighted sums of 1, the score so far, and its square. On a step of sign $`e`$ add
```math
h(u,\ v+eu x_i,\ w+2e x_i v+x_i^2u)
```
to the fresh triple at $`s+e`$, where $`h`$ is 100 below the threshold in absolute value, 101 on balancing steps at or above it, and 99 otherwise. This follows by expanding the square of the updated score. Thus the final sum of third entries is the numerator of $`Q`$ over denominator $`200^n\|x\|^2`$. The script checks both integer inequalities defining each displayed enclosure.

An independent backward recursion counts $`H`$, the sum of $`|x_i|`$ over steps agreeing with the coefficient sign. Then the score is $`2H-\|x\|_1`$, and $`EH=\|x\|_1/2`$ by reflection. At a node with $`s`$ steps left, its two successors have first and second moment numerators $`u,v`$ over $`z=200^{s-1}`$. Replace these by $`u+dz,v+2du+d^2z`$ on an edge adding $`d`$ to $`H`$. Weight the results by the two edge numerators and add. The leaves start at zero. This is also the recursion in the formal proof, which proves its connection to the path expectation by induction for every additive offset to the score.

Finite path probabilities are polynomials in the finitely many used probabilities. Therefore the strict violations persist even for strictly increasing profiles. For example take a sufficiently small positive convex mixture weight on $`b'_k=M(1-2^{-k})`$, retaining the same supremum.

## B. A discontinuity at the fair coin

There is a constant $`\eta>0`$ such that **for every sufficiently small $`M>0`$** some monotone profile of ceiling $`M`$ has a finite trial and a unit contrast with variance at least $`1+\eta`$. In particular no uniform bound tending to 1 with $`M`$ is possible, even with strict monotonicity by the preceding perturbation (reduce $`\eta`$ if necessary).

Take even $`n`$, $`K=\lceil\sqrt n\rceil`$, $`f(s)=\mathrm{sgn}(s)1_{\{|s|\ge K\}}`$ and $`b=Mf`$. Put $`x_i=1`$ through $`n/2`$ and $`-1`$ thereafter, $`U_t=\sum_{i\le t}x_iT_i`$ and $`L_t=\sum_{i\le t}x_i=\min(t,n-t)`$. A subscript on expectation specifies the ceiling, so $`E_0`$ uses fair independent signs. Expansion one step at a time gives
```math
Q=1-\frac{2M}{n}\sum_{t=1}^{n-1} x_{t+1} E_M[U_t f(D_t)].
```
Under the fair law the likelihood ratio $`W_t=\prod_{i=1}^t(1-M T_i f(D_{i-1}))`$ has mean 1 and second moment at most $`(1+M^2)^t`$ by conditioning on each previous prefix. For $`nM^2\le1`$, Cauchy–Schwarz and $`E_0 U_t^2=t`$ give
```math
|E_M[U_t f(D_t)]-E_0[U_t f(D_t)]|
\le \sqrt{t(e^{tM^2}-1)}\le \sqrt2\,t M.
```
Under the fair law each sign has conditional mean $`D_t/t`$ given $`D_t`$, by exchangeability of the first $`t`$ signs. Hence $`E_0[U_tf(D_t)]=(L_t/t)\,E_0[|D_t|1_{\{|D_t|\ge K\}}]`$. Substituting this in the formula for $`Q`$ and summing the errors, with $`(2M/n)\sum_{t<n}\sqrt2\,tM\le\sqrt2\,nM^2`$, gives
```math
\left|Q-1-M\sqrt n\,A_n\right|\le\sqrt2\, n M^2,\qquad
A_n=-\frac{2}{n}\sum_{t=1}^{n-1}
x_{t+1}\frac{L_t}{t}\,\frac{E_0[|D_t|1_{\{|D_t|\ge K\}}]}{\sqrt n}.
```
For $`t=\lfloor nu\rfloor,\ 0<u<1`$, the last fraction tends to
$`\sqrt{2u/\pi}\exp(-1/(2u))`$ by the ordinary central limit theorem. Indeed $`D_t/\sqrt n`$ converges in law to a centered normal of variance $`u`$, the moving thresholds converge to 1 with no atom there or at $`-1`$, and the second moments are at most 1, giving uniform integrability. Integrating the two normal tails with weight $`|x|`$ gives the stated value. All summands inside the average are bounded by 1. Regard them as step functions of $`u`$, with zero for $`t=0`$. Dominated convergence and reflection of the first half of the integral give
```math
A_n\longrightarrow A=2\sqrt{2/\pi}\int_{1/2}^1
(1-u)\,[g(u)-g(1-u)]\,du,\qquad
g(u)=u^{-1/2}e^{-1/(2u)}.
```
This is strictly positive since $`g'(u)=g(u)(1-u)/(2u^2)>0`$ for $`0<u<1`$. Thus the late weights extract more of the change in covariance than the early ones lose.

Choose $`0<c<\min(1,A/(2\sqrt2))`$ and $`n=2\lfloor c^2/(2M^2)\rfloor`$. Then $`M\sqrt n\to c`$ as $`M\downarrow0`$, and $`\liminf Q\ge 1+cA-\sqrt2 c^2>1+cA/2`$. This proves the assertion, for instance with $`\eta=cA/2`$.

For a numerical constant, $`g(3/4)>1/2`$ because $`\log 2>2/3`$ by strict Jensen applied to $`1/x`$ on $`[1,2]`$. Also $`g(1/4)=2e^{-2}<2/7`$ by the exponential series. Restricting the integral to $`[3/4,1]`$ gives $`A>(3/2)(3/14)/32=9/896>1/100`$, using $`\pi<32/9`$. Thus one can take $`c=1/300`$ and $`\eta=1/60000`$, with room for a strictly increasing perturbation. The argument is asymptotic and does not specify the onset in $`M`$.

Equivalently, take the supremum $`U(M)`$ over finite lengths and nondecreasing profiles of ceiling exactly $`M`$. Allowing smaller ceilings gives the same supremum because levels $`k\ge n`$ are unused at length $`n`$ and may be assigned bias $`M`$. Thus $`U`$ is nondecreasing. Together with §1 this proves $`U(0)=1`$ but $`1+1/60000\le U(0+)\le2`$. In particular $`U(M)\ge1+1/60000`$ for every $`0<M\le1`$.

## 1. A universal bound of 2

Assume only $`0\le b_k\le1`$. Put $`c_0=1,\ c_k=c_{k-1}q_k/p_k`$ on the positive side, with $`c_B=0`$ at a finite barrier. Use as reversible weights
```math
m(0)=2,\qquad m(\pm k)=c_{k-1}+c_k.
```
An infinite total mass is allowed here. The common flow along the edge from $`k-1`$ to $`k`$ and back is $`c_{k-1}`$, including $`k=1`$. Write $`\mu_i`$ for the law at time $`i`$. Then $`\rho_i=\mu_i/m=P^i\rho_0`$ by reversibility. It is even and nonincreasing in radius on each parity class. This holds initially and is preserved since the possible next radii from $`k`$ are all at most those from $`k+2`$, for $`k\ge0`$. In particular for $`k>0`$
```math
a_i(k)=E[T_i\,1_{\{D_i=k\}}]
=c_{k-1}\rho_{i-1}(k-1)-c_k\rho_{i-1}(k+1)\ge0,
```
omitting absent edges. This array is odd by reflection. In particular, for any odd function $`g`$ nonnegative on positive states we have $`E[T_i g(D_i)]\ge0`$. The operator $`P`$ preserves oddness and nonnegativity on the positive half for odd functions, since zero separates the two halves. Using the Markov property after step $`i`$, with $`E[T_j\mid D_i]=-P^{j-i-1}b(D_i)`$ for $`j>i`$ and $`\sum_{j=1}^n T_j=D_n`$, gives
```math
-C_{ij}=\sum_s a_i(s)(P^{j-i-1}b)(s)\ge0\quad (i<j),\qquad
d_i=\sum_{j=1}^n C_{ij}=\sum_s a_i(s)(P^{n-i}\mathrm{id})(s)\ge0 .
```
With $`A_{ij}=-C_{ij}`$ off the diagonal and zero on it, this gives
```math
x^\top(2I-C_n)x=\sum_i d_i x_i^2+\sum_{i<j} A_{ij}(x_i+x_j)^2.\qquad\text{(1)}
```
Indeed the coefficient of $`x_i^2`$ is $`d_i+\sum_{j\ne i}A_{ij}=1`$, since $`C_{ii}=1`$, and the cross terms agree. All covariates are allowed.

For $`B\ge2`$ the inequality is strict for every nonzero vector. Indeed $`P^t\mathrm{id}`$ is positive on the positive half because the recursion on odd functions drops all paths upon hitting zero, and a positive-probability path stays positive by heading toward 1 and then bouncing between 1 and 2. Thus $`d_i=0`$ forces $`a_i=0`$, hence no later neighbors. Since the incident weights then sum to 1, this index has an earlier neighbor with nonzero $`a_j`$ and hence $`d_j>0`$. A null vector in (1) must vanish first on the positive row sums and then at every remaining index. For $`B=1`$, opposite pairs attain 2 for $`n\ge2`$.

## 2. Exact stationary maximum

Suppose the weights have finite total $`Z`$ and finite second moment after normalization to $`\pi=m/Z`$. This holds at a finite barrier or if $`b_k`$ is eventually bounded below by some positive number. The stationary start uses $`\pi`$. We also consider starting with $`\pi`$ conditioned on either parity, as in a late block of the original chain. For $`1\le k\le B`$ put
```math
r_k=\frac{\sum_{j\ge k}(-1)^{j-k}(c_{j-1}-c_j)}{c_{k-1}},
\qquad R=\frac{\sum_{k\ge1} c_{k-1}r_k^2}{\sum_{k\ge1}c_{k-1}}.\qquad\text{(2)}
```
Stop all sums at the barrier. We claim the stationary largest eigenvalue tends to $`1+R`$, for all three starting laws.

Indeed $`|r_k|\le1`$ by telescoping, and adding the alternating numerators for $`k,k+1`$ leaves $`c_{k-1}-c_k=m(k)b_k`$. Dividing by $`m(k)`$ gives $`p_k r_k+q_k r_{k+1}=b_k`$, with an absent term taken as zero.

Mark an edge between $`k-1`$ and $`k`$ by $`r_k`$ in both directions and its reflection by $`-r_k`$. Let $`Y_i`$ be the mark on step $`i`$. Given the state before a step its conditional mean is $`b`$ there. Given the state after the step, the same holds by reversibility. In the parity-conditioned law this uses the fact that each parity has stationary mass $`1/2`$ and the condition on the previous parity is automatic. Every edge is crossed with the same total probability under all three laws (the parity fixes direction and doubles that directed probability), so $`E Y_i^2=R`$ since $`Z=4\sum_k c_{k-1}`$. The reverse mean of $`T_i`$ given $`D_i`$ is $`b(D_i)`$ because reversing flips its sign. For $`i<j`$ the two forward means given $`D_i`$ are $`P^{j-i-1}b(D_i)`$ for $`Y_j`$ and its negative for $`T_j`$. Conditional independence of past and future therefore gives
```math
E[Y_iY_j]=-E[T_iT_j],\qquad (1+R)I-C_n^{\rm stat}=E[YY^\top].
```
Reflection still centers the assignments. Define an odd function $`F`$ by $`F(0)=0,\ F(k)=r_k-F(k-1)`$. Then $`|F(k)|\le |k|`$ and $`Y_i=F(D_{i-1})+F(D_i)`$. The alternating sum of the marks leaves only two endpoint terms, with second moment uniformly bounded by the moment assumption. Testing the last matrix identity on alternating signs divided by $`\sqrt n`$ proves the claim.

For nondecreasing $`b_k`$, one has
```math
|r_k-b_k|\le M-b_k,\qquad R\le M^2.
```
In fact $`r_k-b_k=-(q_k/p_k)(r_{k+1}-b_k)`$, and $`|r_{k+1}-b_k|\le |r_{k+1}-b_{k+1}|+b_{k+1}-b_k`$. This proves the claim by backward induction for an eventually constant profile with constant tail value $`M`$ (on that tail $`r_k=M`$ by geometric summation). For an infinite profile, replace the tail after level $`L`$ by $`M`$. At fixed $`k`$ the change is at most $`2c_L/c_{k-1}\to0`$. A finite barrier starts the induction with $`r_B=1`$. The all-fair chain is instead iid with covariance $`I`$ and has no stationary probability on the integers.

For $`0<M<1`$ equality $`R=M^2`$ holds exactly for a fair initial segment (possibly empty) followed by constant bias $`M`$. Indeed equality requires $`|r_k|=M`$ for all $`k`$. If $`b_k>0`$, then $`q_k/p_k<1`$ gives $`|r_k-b_k|<M-b_k`$ whenever $`b_k<M`$, impossible. Conversely, a constant tail has mark $`M`$, and on the fair segment the marks alternate in sign with unchanged magnitude. In particular the violating profiles in §A maximize the stationary limit at their ceiling, and even that maximum is smaller than the claimed finite bound.

## 3. Transferring strictness and sharpness

Retain the moment assumptions of §2. Write $`\Lambda=\sup_{n\ge1}\lambda_{\max}(C_n)`$ for the trials starting at zero. It is also their limit since shorter covariance matrices are leading principal submatrices. We will show $`1+R\le\Lambda\le2`$ and $`\Lambda=2`$ if and only if $`R=1`$.

Each parity subsequence converges in total variation to the corresponding parity law. One elementary proof couples the radial processes from zero and the stationary even law in order, coalescing at equality. Order before meeting is automatic by parity. The upper process hits zero almost surely. In fact, for every positive initial radius, before hitting zero its radius is a supermartingale. Stopping on hitting zero or a level $`L`$ above the start bounds the probability of hitting $`L`$ first by the starting radius divided by $`L`$. Exit from the finite interior is almost sure by repeated chances of consecutive down steps. Send $`L`$ to infinity, or use the down-step argument directly at a finite barrier. Reflection determines signed laws from radial ones.

Every fixed late block therefore approaches the corresponding stationary block, so the supremum from balance is at least $`1+R`$. We also need that *all* blocks starting sufficiently late obey a bound $`1+R+o(1)`$, uniformly in length. For fixed $`i`$ the sum of absolute changes along the forward part of row $`i`$, comparing with the process started from $`\pi`$ conditioned on even states (superscript $`{\rm par}`$, with $`\pi_t^{\rm par}`$ its law at time $`t`$), satisfies
```math
\sum_{i<j\le n}|C_{ij}-C^{\rm par}_{ij}|\le \sum_s |a_i(s)-a_i^{\rm par}(s)|\,|s|
\ \le\ \sum_s (1+|s|)|\mu_{i-1}(s)-\pi_{i-1}^{\rm par}(s)|.
```
Indeed $`\sum_{t=0}^{N-1}P^t b=\mathrm{id}-P^N\mathrm{id}`$ and every summand has the sign of the state or is zero. The first inequality follows from the triangle inequality and $`\sum_{t<N}|P^t b(s)|\le |s|`$. The second inequality uses that the next radius is at most $`1+|s|`$ given current state $`s`$. The right side tends to zero by convergence on finite sets and domination of the radial tails by the stationary parity laws in the coupling.

To control column sums as well, the upper triangular difference has column sums in absolute value at most 2, since each covariance matrix has nonpositive off-diagonals with absolute row sums off diagonal at most 1. For the parity law use $`a_i^{\rm par}=\pi_i^{\rm par} b`$ and note that the row sum is $`E[T_i D_n]-E[T_i D_0]`$, where $`E[T_i D_0]=-E[D_0(P^{i-1}b)(D_0)]\le0`$. Thus the strictly upper triangular difference on the tail tends to zero in operator norm by the square root of the product of the two sum bounds (Cauchy–Schwarz), and so does the symmetric difference.

Suppose $`R<1`$. To prove the supremum from balance is strictly below 2, assume for contradiction that there are finitely supported unit vectors with Rayleigh quotients tending to 2. Extend by zeros as needed and evaluate on prefixes whose lengths tend to infinity. In (1) each fixed edge with positive weight forces the sum of its two coordinates to tend to zero. Pass to a subsequence converging coordinatewise. The limit has squared norm at most 1 by finite truncations and has constant absolute value on every connected component of the graph of positive weights. It vanishes on infinite components.

For a finite component take a prefix containing it. Some vertex in that component must have positive row sum, since otherwise the indicator of this component would have zero variance under $`C_n`$. In fact $`C_n`$ is positive definite for $`B\ge2`$ by conditioning just before the last nonzero coefficient. There is positive probability of being at radius 0 or 1 then by alternating steps, and the next step there has positive conditional variance. For a vertex in the finite component this row sum stays unchanged for all larger prefixes. Hence (1) forces the limit to vanish there too. Since $`R<1`$ excludes $`B=1`$, this proves vanishing on every fixed prefix. Removing a fixed sufficiently long prefix now changes the quotient by $`o(1)`$, using the uniform operator bound 2. This contradicts the uniform tail estimate.

There is also a direct criterion for $`R=1`$. All accessible positive levels with $`b_k>0`$ must have the same parity, and this suffices. Indeed $`|r_1|=1`$ requires equality in the triangle inequality for an alternating sum of nonnegative differences totaling 1. The differences are positive exactly on those levels. Conversely one parity gives $`|r_k|=1`$ in every tail. Among monotone coins satisfying the moment assumptions this singles out big stick, including $`B=1`$. An intermediate positive bias followed by a level of the other parity prevents equality.

## 4. Applications

* Big stick at any positive integer $`B`$ has $`b_k=0`$ for $`k<B`$, $`b_B=1`$. Formula (2) gives $`r_k=(-1)^{B-k}`$ and $`R=1`$, recovering the limit of Soares and Wu (1983, Proposition 1). The supremum from balance is 2, attained at finite length only for $`B=1`$.
* Chen's coin has $`b_k=2p-1`$ below $`B`$, $`b_B=1`$. For $`1/2<p<1,\ B\ge2`$, put $`m=2p-1,\ h=(1-p)/p`$. Then $`c_{k-1}=h^{k-1}`$ and $`r_k=m+(1-m)(-h)^{B-k}`$. This gives the exact stationary limit by (2), with $`R<1`$ since $`|r_{B-1}|<1`$. Even the supremum from balance is strictly below 2. For $`B=1`$ one always has big stick at 1. The probability endpoints are big stick at $`B`$ or at 1.
* For the power family with $`a>0`$, $`c_{k-1}=1/((k-1)!)^a`$. Substitution in (2) gives an absolutely convergent expression for the stationary limit. Each $`|r_k|<1`$ because the alternating numerator has strictly positive terms of both signs at later levels before summing. The stationary series can also be enclosed by cutting at $`L`$. Put $`S_L=\sum_{k=1}^L c_{k-1}`$ and use (2) truncated at $`L`$ in both sums and in each numerator, keeping the actual $`c_L`$. The error in $`R`$ is at most $`(2L c_L+2c_L/(1-(L+1)^{-a}))/S_L`$. Indeed the change in each included $`r_k`$ is at most $`c_L/c_{k-1}`$, both marks have magnitude at most 1, and the omitted conductance sum is bounded by a geometric series. Thus (2) is an effective exact limit, and the supremum from balance is strictly below 2. At $`a=0`$ the chain is all fair.
* Without monotonicity take $`p_k=19/20`$ on odd levels and $`1/2`$ on even levels. Then $`M=9/10`$. Already at $`n=12`$ alternating unit signs normalized by $`\sqrt{12}`$ give quotient $`97395731/51200000>19/10`$. The exact path sum in [witness.py](witness.py) uses integer weights 10 at even states, 19 inward and 1 outward at odd states, with denominator $`20^{12}`$. Its weighted sum of squared unnormalized scores is $`93499901760000000`$. The true supremum is 2 for this example and for every fixed positive odd-level bias with even levels fair. The conductances decay geometrically every two levels, and all nonzero differences in (2) have one parity, giving $`|r_k|=1`$. This also shows the best universal bound for unrestricted profiles with any fixed $`0<M<1`$ is 2.

# A Michaelis–Menten mean does not determine turnover noise

## Statement and verdict

The [quoted conjecture](README.md#the-conjecture) is from Moffitt and Bustamante, [*FEBS Journal* 281 (2014), p. 508, after Fig. 4](https://febs.onlinelibrary.wiley.com/doi/full/10.1111/febs.12545). The equations are on pp. 507–508. We test the implication for a fixed choice of kinetic rates as concentration varies.

Write $`x>0`$ for the substrate concentration, $`T`$ for a time between successive product releases, and $`r=\operatorname{Var}(T)/(\mathbb ET)^2`$. With $`z=x/K_M`$, the mean in Eq. 22 and the form in Eq. 23 (equivalently the reciprocal of Eq. 24) are

```math
\mathbb ET=\frac{1+1/z}{k_{\rm cat}},\qquad
r=\frac{1/N_L+2\alpha z/(N_LN_S)+z^2/N_S}{(1+z)^2}.
```

The parameters are constant in concentration. Throughout, “quadratic” includes polynomials of lower degree. The unrestricted implication is **false**, even with independent, identically distributed cycles, a finite continuous-time Markov chain and one irreversible substrate capture per cycle. We rule out even arbitrary real coefficients for the numerator.

## 1. A renewing kinetic model

The following graph lists all transitions. The label $`P`$ marks product release. In the repeating chain, both edges ending at $`P`$ release one product and land in $`A`$. For timing one cycle, stop on this event and make $`P`$ absorbing.

| From | To | Rate | Event |
|---|---|---:|---|
| $`A`$ | $`B`$ | $`1`$ | free conformational change |
| $`B`$ | $`A`$ | $`1`$ | free conformational change |
| $`A`$ | $`U`$ | $`x`$ | substrate capture |
| $`B`$ | $`V`$ | $`x`$ | substrate capture |
| $`U`$ | $`P`$ | $`1`$ | product |
| $`V`$ | $`W`$ | $`2`$ | bound rearrangement |
| $`W`$ | $`P`$ | $`2`$ | product |

We start in $`A`$ immediately after product release. A free return from $`B`$ to $`A`$ produces nothing. Each cycle uses exactly one of the two capture edges, since the bound network has no return to a free state before product. All rates are finite at every fixed $`x>0`$. Reset to the same state with fresh exponential clocks makes successive cycle times iid. Thus the initial condition applies to each turnover, including turnovers after the process has run for a long time.

## 2. Conditioning on capture

Allow rates $`a>0`$ for $`A\to B`$ and $`b>0`$ for $`B\to A`$. Set $`s=a+b`$. Let $`C_t`$ be the two-state free chain started at $`A`$. Independently draw $`H\sim\operatorname{Exp}(x)`$, with $`x`$ the rate. Run $`C`$ until $`H`$ and use $`J=C_H`$ to choose the pathway. This construction realizes the free part of the graph. At each entry into a free state, conditional on survival, the residual capture clock has rate $`x`$ and is independent of the future switching clocks. Ties have probability zero. Capture occurs almost surely.

With $`p(t)=\Pr(C_t=B)`$, the two flow rates give $`p'=a(1-p)-bp`$ and $`p(0)=0`$. Consequently
```math
\Pr(J=B\mid H=t)=p(t)=\frac a s(1-e^{-st}),\qquad
q(x):=\Pr(J=B)=\int_0^\infty xe^{-xt}p(t)\,dt=\frac a{x+s}.
```
The conditional formula is a version obtained by integrating the independent path law at each fixed time. It is strictly increasing on the support of $`H`$. **The clock is independent of the whole free trajectory, while the state sampled at that clock time depends on the time.** Memorylessness of the clock alone says nothing about stationarity of the trajectory.

Let $`Y`$ be the post-capture duration. Given the branch, use fresh clocks independent of the earlier history. Suppose both branch means are one and their finite variances are $`v`$ (from $`A`$) and $`w`$ (from $`B`$), with laws independent of $`x`$ given the branch. Then
```math
 \mathbb E[Y\mid H,J]=1,\qquad
 \operatorname{Var}(Y\mid H,J)=v+(w-v)\mathbf1_{\{J=B\}}.
```
In particular $`\operatorname{Cov}(H,Y)=0`$, although when $`v\ne w`$ the conditional second moment $`1+v+(w-v)p(t)`$ depends on $`t`$. Applying total expectation and total variance to $`T=H+Y`$ given $`(H,J)`$ yields
```math
 \mathbb ET=1+\frac1x,\qquad
 \operatorname{Var}(T)=\frac1{x^2}+v+\frac{a(w-v)}{x+s}. \tag{1}
```
The coefficient of $`1/x`$ and the constant term in the mean force $`K_M=k_{\rm cat}=1`$. Hence
```math
 F(x)=(1+x)^2r(x)=x^2\operatorname{Var}(T)
     =1+v x^2+a(w-v)\frac{x^2}{x+s}. \tag{2}
```
Since $`x^2/(x+s)=x-s+s^2/(x+s)`$,
```math
 F'''(x)=\frac{6a(v-w)s^2}{(x+s)^4}. \tag{3}
```
For any positive switching rates the quadratic condition holds exactly when $`v=w`$. Either sign of the departure is possible by exchanging the downstream paths. These variances can be varied within finite Markov chains, for instance by using $`k`$ independent successive rate-$`k`$ exponentials, whose means sum to one and whose variances sum to $`1/k`$ for every positive integer $`k`$.

For the graph in §1 we have $`a=b=1`$, $`v=1`$ and $`w=2(1/2)^2=1/2`$. Both paths have mean one. Thus
```math
 \boxed{F(x)=1+x^2-\frac{x^2}{2(x+2)},\qquad F'''(x)=\frac{12}{(x+2)^4}>0.}
```
This contradicts Eq. 23. Once the mean fixes $`K_M`$, an equivalent finite witness is
```math
 (F(1),F(2),F(3),F(4))=(11/6,9/2,91/10,47/3),\quad
 F(4)-3F(3)+3F(2)-F(1)=1/30.
```
The same difference annihilates each of $`1,x,x^2`$ by substitution.

## 3. Independent generator calculation

In order $`A,B,U,V,W`$, with rows indexed by the state of departure, the negative transient generator is
```math
 M=-Q=\begin{pmatrix}
 x+1&-1&-x&0&0\\
 -1&x+1&0&-x&0\\
 0&0&1&0&0\\
 0&0&0&2&-2\\
 0&0&0&0&2
 \end{pmatrix}.
```
The row sums $`0,0,1,0,2`$ are the exit rates to product. The two diagonal blocks give $`\det M=4x(x+2)>0`$.

For first and second raw moments $`m_i,u_i`$ from $`i`$, put $`m_P=u_P=0`$. All are finite by the exponential capture construction and the finite downstream sums, including for a start at $`B`$. Write $`\lambda_i`$ for the total rate and $`k_{ij}`$ for each jump rate. The first holding time is independent of the jump destination, has moments $`1/\lambda_i,2/\lambda_i^2`$, and the destination has probabilities $`k_{ij}/\lambda_i`$. Expanding the time and its square gives
```math
 \lambda_i m_i=1+\sum_j k_{ij}m_j,\qquad
 \lambda_i u_i=\frac{2}{\lambda_i}
       \left(1+\sum_j k_{ij}m_j\right)+\sum_j k_{ij}u_j.
```
Thus $`Mm=\mathbf1`$ and $`Mu=2m`$. The last three rows give $`(m_U,m_V,m_W)=(1,1,1/2)`$ and $`(u_U,u_V,u_W)=(2,3/2,1/2)`$. The free rows have coefficient matrix with inverse
```math
 \frac{1}{x(x+2)}
 \begin{pmatrix}x+1&1\\1&x+1\end{pmatrix}.
```
For the first moments the right side is $`(1+x,1+x)^t`$, giving $`m_A=m_B=1+1/x`$. For the second it is $`(2m_A+2x,2m_B+3x/2)^t`$, giving
```math
 u_A=2+2/x+2/x^2-\frac1{2(x+2)},\qquad
 u_B=3/2+2/x+2/x^2+\frac1{2(x+2)}.
```
Subtracting $`m_A^2`$ from $`u_A`$ recovers (1). For general $`a,b,v,w`$, the two free rows instead have diagonal $`x+a,x+b`$, off-diagonal $`-a,-b`$, and second-moment right side $`(2m_A+x(1+v),2m_B+x(1+w))^t`$. Their determinant is $`x(x+s)`$, and multiplying the first row by $`x+b`$ and the second by $`a`$ and adding gives (1) again.

## 4. When can free switching be invisible?

Here is a more general characterization for **one capture at a common rate**. Take any finite free chain with row generator $`G`$ and fixed initial law $`\rho`$. Use an independent rate-$`x`$ capture clock. Given capture in state $`i`$, the subsequent duration has fixed first and second raw moments $`\mu_i,\nu_i`$ and is conditionally independent of the past. Regard $`\mu,\nu`$ as columns and assume finite second moments. Define
```math
 L_f(t)=\rho e^{tG}f.
```
Then the mean equals $`1+1/x`$ for all $`x>0`$ if and only if $`L_\mu(t)\equiv1`$. Given this mean, $`F`$ is quadratic if and only if $`L_\nu`$ is constant.

**Proof.** For any column $`f`$, define $`D_f(x)=\int_0^\infty xe^{-xt}L_f(t)\,dt`$. This is bounded by $`\max_i |f_i|`$ since the transition matrix is stochastic. We show $`D_f`$ is constant $`c`$ exactly when $`L_f`$ is constant $`c`$. One direction is integration. For $`x>\|G\|_\infty`$ (maximum absolute row sum), expand the exponential and integrate term by term to obtain
```math
 D_f(x)=\sum_{j\ge0}\frac{\rho G^j f}{x^j}.
```
Indeed integration by parts gives $`\int_0^\infty xe^{-xt}t^j/j!\,dt=x^{-j}`$ and the absolute integrals are bounded in sum by $`\|f\|_\infty\sum_j(\|G\|_\infty/x)^j`$. If this series is constant, uniqueness of power series at $`1/x=0`$ forces $`\rho f=c`$ and $`\rho G^j f=0`$ for every $`j\ge1`$. The exponential series then gives $`L_f\equiv c`$.

Now $`\mathbb ET=1/x+D_\mu(x)`$ proves the first equivalence. Under that mean, $`\mathbb E[Y\mid H=t]=1`$, so $`F=1+x^2(D_\nu(x)-1)`$. If $`F`$ is quadratic, boundedness of $`D_\nu`$ as $`x\downarrow0`$ forces the constant and linear coefficients of $`F`$ to be $`1`$ and $`0`$ respectively. Thus $`D_\nu`$ is constant, which proves necessity. Sufficiency follows from the same formula. For $`n`$ free states the tests $`\rho G^j f=0`$ need only $`1\le j\le n`$, since Cayley–Hamilton multiplied by successive positive powers of $`G`$ then gives every higher test. $`\square`$

**Choice of units.** If the mean for this common clock is $`A+B/x`$ with positive constants, boundedness of $`D_\mu`$ at zero forces $`B=1`$. Replacing $`T`$ by $`T/A`$ and $`x`$ by $`Ax`$ gives the normalization above. The randomness is unchanged.

For instance, with initial probability $`p_0`$ of $`B`$ in the two-state chain, the same differential equation gives $`p(t)=a/s+(p_0-a/s)e^{-st}`$. The capture weight becomes $`p_0+(a-sp_0)/(x+s)`$. With unequal variances and common mean one the extra term disappears exactly at the stationary initialization $`p_0=a/s`$. Reset to $`A`$ in §1 deliberately avoids it.

## Scope

The two capture edges represent alternatives at a single substrate-binding event. Lumping the free states preserves the exponential capture time but loses the dependence of the subsequent law on the capture time. Reset between cycles does not furnish independence within a cycle. The counterexample leaves intact the review's nearest-neighbour results and its separate discussion of a single free state coupled to a general bound network. The criterion in §4 makes no assertion about repeated unbinding or state-dependent capture rates. The displayed graph uses irreversible steps as a simplification. [Theorem 1 of the further results](further-results.md#1-reversible-binding-and-internal-steps) allows every binding and internal step to run both ways, with product concentration held at zero. Neither example describes a measured enzyme.

The [four-state equations](parallel.md) of Kou and coauthors (2005) and Kumar, Maity and Dua (2015) already admit examples with unequal capture rates. See [prior work](PRIOR_WORK.md) for the role of the reset.

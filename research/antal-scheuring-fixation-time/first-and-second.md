# The first and second conjectures of Antal and Scheuring

> **Checking status** — written by an AI referee and checked by one more AI session. The first referee wrote the first-conjecture argument, the examples at 2500 and above, the large-size construction and the continuum comparison. A second AI referee checked these, gave the corrected arguments and wrote the proof through 14, the 2494 examples and the signed example. The AI session building this page checked both contributions, including independent integer calculations for the finite results. A third AI referee recomputed the finite results with separate programs and found no error. No human review.

Use [the model and formula (1)](proof.md) with $`n=N-1`$, $`T_0=Nn`$, $`r_i=g_i/f_i`$, $`\rho_A=1/D`$ and $`\rho_B=q_n/D`$. Write $`\tau`$ for the number of updates to absorption. With $`i`$ copies of A the total payoffs are
```math
 f_i=a(i-1)+b(N-i),\qquad g_i=ci+d(N-i-1),\qquad 1\le i\le n.
```
Both are positive in all mixed states. The identity we use repeatedly is
```math
 \frac1{N\lambda_i q_i}=\frac1{(N-i)q_i}+\frac1{i q_{i-1}} .\qquad\text{(2)}
```

## 1. The first conjecture

[Theorem 1](proof.md) gives $`T\le T_0`$ for nonincreasing $`r_i`$, strictly for $`N\ge3`$ unless all ratios equal one.

In the first conjecture $`a>c`$ and $`d>b`$. Positivity forces $`b,c>0`$ from $`f_1=nb`$ and $`g_n=nc`$. Then $`a,d`$ are positive too. Direct expansion gives
```math
 g_i f_j-g_j f_i=(j-i)\big[(N-2)(ad-bc)+bd+ac-2bc\big].
```
Indeed the coefficient is $`(a-b)(d(N-1))-(c-d)(bN-a)`$. Here $`ad>bc`$ and
```math
 bd+ac-2bc=b(d-b)+c(a-c)+(b-c)^2>0.
```
Thus for $`N\ge3`$ the ratios decrease strictly, proving $`T<T_0`$. Equality holds at $`N=2`$. If $`b=0`$ or $`c=0`$, the corresponding mutant cannot take its first upward or downward step to fixation in a well-defined chain. Conditioning on that success is undefined. The assertion does not assign a conditional time to a null event.

For comparison, the two endpoint signs of conjecture 3 imply $`r_1>1>r_n`$. The same determinant, constant after division by $`j-i`$, then gives decreasing ratios. The first region need not have these signs, e.g. $`(a,b,c,d)=(2,2,1,5/2)`$ at $`N=3`$ has $`f_1=4>7/2=g_1`$.

At $`N=5`$, $`(a,b,c,d)=(0,2,7,0)`$ gives $`f_1-g_1=1`$ and $`f_4-g_4=-26`$, yet $`T=303750/15811<20`$. Thus fast fixation does not imply the endpoint signs of conjecture 3. This example does not satisfy the premises of conjecture 2.

The first referee gave this example. Formula (1) gives $`\rho_A=96/15811`$ and $`\rho_B=14406/15811`$. Both zero entries may be made slightly positive by continuity.

## 2. Exact counterexamples to conjecture 2

If both single-mutant fixation probabilities exceed neutrality, the conjectured conditional mean time is at least neutral.

That is, the prediction is $`T\ge T_0`$ when $`N\rho_A>1`$ and $`N\rho_B>1`$.

At $`N=2494`$, take $`b=1`$, $`c=0.0005959814`$, $`d=0.9983794352`$. Both $`a=0`$ and $`a=10^{-10}`$ give counterexamples by exact integer evaluation. At fixed $`b,c,d`$, the time ratio decreases from $`0.99999500033455\ldots`$ to $`0.99999481319906\ldots`$. The derivative at zero is negative. The smaller of the two scaled fixation probabilities also decreases, remaining above one. The least failing size for nonnegative payoffs is unknown.

The second referee located the 2494 games by a [numerical search](audit-opus/second/search.cpp) near the boundary $`N\rho_B=1`$. A [wider search](audit-opus/second/widen.cpp) missed even this failure. Neither search proves minimality. The proof below uses only the stated integer inputs.

### A determinant check

Use integer payoffs after a common rescaling. For $`s\ge0`$ take the first-step equations for
$`\mathbb E_i[(1+s)^{-\tau}\mathbf1_{\{X_\tau=N\}}]`$.
After multiplying each equation by $`(1+s)/\lambda_i`$ and then $`f_i`$, the interior matrix has diagonal
```math
 f_i+g_i+s w_i,\qquad w_i=\frac{N(if_i+(N-i)g_i)}{i(N-i)}
```
and lower and upper entries $`-g_i,-f_i`$. The right side is $`f_n`$ at the last position and zero elsewhere. Write $`K_j(s)`$ for the leading determinant of size $`j`$. It obeys
```math
 K_0=1,\quad K_1=f_1+g_1+s w_1,\quad
 K_j=(f_j+g_j+s w_j)K_{j-1}-g_j f_{j-1}K_{j-2}.
```
The matrix is invertible at zero by uniqueness of the absorbing boundary problem, and near zero by continuity. By the corner cofactors the two single-mutant transforms are $`\prod f_i/K_n(s)`$ and $`\prod g_i/K_n(s)`$. Their negative logarithmic derivatives at zero are the conditional times, giving $`T=K'_n(0)/K_n(0)`$. Differentiation is justified by the finite first moment. In particular $`K_n(0)>0`$.

The program [verify.py](audit-opus/second/verify.py) updates the last two values and first derivatives at zero, clearing derivative denominators by the running least common multiple of $`i(N-i)`$. Thus at each failure it directly checks
```math
 N\prod f_i>K_n(0),\quad N\prod g_i>K_n(0),\quad
 K'_n(0)<Nn K_n(0),
```
as well as positive fitnesses and $`f_1>g_1,\ f_n<g_n`$. Exact integer payoffs follow. The three displayed results are truncated to nine places, each with error less than $`10^{-9}`$.

| $`N`$ | $`(a,b,c,d)`$ | $`N\rho_A`$ | $`N\rho_B`$ | $`T/T_0`$ |
|---:|---|---:|---:|---:|
|2494|$`(0,10000000000,5959814,9983794352)`$|4.881693208|1.000010690|0.999995000|
|2494|$`(1,10000000000,5959814,9983794352)`$|4.881693333|1.000008871|0.999994813|
|2500|$`(0,10000000,5946,9983826)`$|4.883488374|1.000540319|0.999943865|
|3000|$`(0,10000000,5011,9985680)`$|5.134355472|1.002393461|0.991775437|
|3000|$`(1,100000000,50110,99856800)`$|5.134369738|1.002168302|0.991752478|
|10000|$`(0,100000,16,99942)`$|6.648896995|1.150900467|0.949432715|
|10000|$`(1,1000000,160,999420)`$|6.652252426|1.054708732|0.940767666|

Divide by $`b`$ to put each matrix in the unit interval. Both endpoint tests for invasion hold in every row. The program [perturb.py](audit-opus/second/perturb.py) differentiates the same recurrence with respect to normalized $`a`$ at zero. It represents each integer expression by its value and derivative, starting with $`(0,10^{10})`$ for the scaled first payoff and zero derivatives for all other inputs. Addition is componentwise and $`(x,X)(y,Y)=(xy,xY+Xy)`$. For the resulting ratio $`U/V=T/T_0`$, integer comparison gives
```math
 -1872 V^2 < U'V-UV' < -1871 V^2 .
```
Thus the derivative is strictly negative while both premises hold in a neighborhood.

If negative entries are admitted subject to positive interior fitnesses, the integer matrix $`(-99999000000000,14800001000000000,3451111486,14688740199999524)`$ fails at $`N=150`$. Exact evaluation gives $`N\rho_A>2.3982`$, $`N\rho_B>1.00009`$, and $`T/T_0<0.99840`$.

### Independent check by first steps

[shoot.py](checks/shoot.py) starts with $`h_0=v_0=v_1=0`$, $`h_1=1`$. Write $`\Delta h_i=h_i-h_{i-1}`$, and similarly for $`v`$. March forward by
```math
 \Delta h_{i+1}=r_i\Delta h_i,\qquad
 \Delta v_{i+1}=r_i\Delta v_i-h_i/\lambda_i.
```
Thus $`h/h_N`$ gives the success probabilities, and $`(v-v_N h/h_N)/h_N`$ solves the time-weighted first-step equations with both boundary values zero. At state one their quotient is $`-v_N/h_N`$. The code clears denominators by multiplying by the running product of $`f_i`$ and, for $`v`$, also by $`\mathrm{lcm}(1,\ldots,n)`$. It differentiates these updates at fixed $`b,c,d`$ as an independent check on the sign above.

## 3. Failure by an arbitrary factor at every sufficiently large size

**Theorem.** Given any $`\delta>0`$, there exists $`N_0`$ such that for every integer $`N\ge N_0`$ there is a matrix in $`(0,1]^4`$ with $`\rho_A,\rho_B>1/N`$ and
```math
 T/T_0<\min(1,\delta).
```

First work with $`a=0,b=1`$. For fixed $`\varepsilon>0`$ and $`0<\eta<1`$ set
```math
 u=1-\varepsilon/N,\qquad c=(u+\eta)/(N-1),\qquad d=u+c .
```
For $`N>2\varepsilon`$ these payoffs give $`f_i=k`$, $`g_i=uk+\eta`$ at $`k=N-i`$, so $`r_i=u+\eta/k`$. When $`N\to\infty`$ with both parameters fixed,
```math
 q_n\ge u^N\prod_{k=1}^n(1+\eta/k)\longrightarrow\infty .
```
Indeed $`u^N\to\exp(-\varepsilon)`$ and $`\log(1+\eta/k)\ge\eta/[(1+\eta)k]`$.

**Products and mass.** For $`0\le j\le n`$ the product uses $`k=N-j,\ldots,N-1`$. For every $`j/N\to x<1`$ one has
```math
 \log q_j=-\varepsilon j/N+\eta\sum_{k=N-j}^{N-1}1/k+O(1/N)
 \longrightarrow -\varepsilon x-\eta\log(1-x).
```
The quadratic log remainders sum to $`O(1/N)`$ since $`k`$ is bounded below by a positive multiple of $`N`$. This estimate is local away from $`1`$. For all $`0\le i\le j\le n`$, use $`\log(u+\eta/k)\le\eta/k`$ and compare the harmonic sum after its first term to an integral. This gives
```math
 q_j/q_i\le \exp(\eta)\left(\frac{N-i}{N-j}\right)^\eta .\qquad\text{(4)}
```
Put $`Q(t)=\exp(-\varepsilon t)(1-t)^{-\eta}`$, $`I=\int_0^1 Q`$, $`P(x)=\int_0^x Q`$. We first give the bounds needed for the time limit.

**Time.** From (1)–(2),
```math
 \frac{T}{N^2}=\frac ND\,\frac1N\sum_{i=1}^n B_{i,N},\qquad
 B_{i,N}=\frac{L_i}N\frac{R_i}{(N-i)q_i}
         +\frac{R_i}N\frac{L_i}{i q_{i-1}} .
```
With $`M=N-i`$, (4) implies
```math
 \frac{R_i}{M q_i}
 \le\exp(\eta)M^{\eta-1}\sum_{k=1}^M k^{-\eta}
 \le\frac{\exp(\eta)}{1-\eta}.
```
For the last inequality integrate $`t^{-\eta}`$ from zero to $`M`$. Since $`r_i\ge u`$, every $`q_a/q_{i-1}`$ for $`a<i`$ is bounded by $`u^{-N}\le\exp(2\varepsilon)`$ for $`N>2\varepsilon`$. Thus $`L_i/(i q_{i-1})\le\exp(2\varepsilon)`$. Also $`L_i/N,R_i/N\le D/N\le\exp(\eta_*)/(1-\eta_*)`$, and $`D/N\ge u^N\ge\exp(-2\varepsilon)`$. All these bounds are uniform in $`i,N`$ and $`0\le\eta\le\eta_*`$ for fixed $`\varepsilon`$ in this range of $`N`$.

For $`N>2\varepsilon`$ and $`0\le\eta\le\eta_*<1`$, put $`Q_N(t)=q_{\lfloor Nt\rfloor}`$ for $`0\le t<1`$. Then $`Q_N(t)\le e^{\eta_*}(1-t)^{-\eta_*}`$. For fixed $`\eta`$ the logarithm expansion on each compact subinterval away from 1 gives convergence to $`Q`$ there, hence convergence in $`L^1`$ on the full interval. The primitives converge uniformly. Use the $`i`$th time summand on $`[i/N,(i+1)/N)`$ and zero on the first cell. Both $`q_i`$ and $`q_{i-1}`$ tend to $`Q(t)`$ at each interior $`t`$. Since $`D/N`$ is bounded above and away from zero, the two estimates give a constant majorant also after multiplication by $`N/D`$. This majorant passes to the limiting integrands for all $`0\le\eta\le\eta_*`$. Thus both dominated-convergence steps are valid. Finally $`T/[N(N-1)]=(T/N^2)N/(N-1)`$, and the positive perturbation of $`a`$ may depend on $`N`$.

In particular $`D/N\to I`$, and the left and right sums divided by $`N`$ tend to $`P(x)`$ and $`I-P(x)`$ when $`i/N\to x`$. At $`\eta=0`$, $`I=(1-\exp(-\varepsilon))/\varepsilon<1`$. The integrable bound on $`Q_N`$ also bounds $`Q`$, so $`I`$ is continuous at zero. For sufficiently small fixed positive $`\eta`$ we then have $`D<N`$ and $`D<Nq_n`$ eventually. The same limits in the time formula give
```math
 \lim_{N\to\infty}\frac{T}{T_0}
 =\lim_{N\to\infty}\frac{T}{N^2}
 =C(\varepsilon,\eta)=\frac1I\int_0^1
 \frac{P(x)(I-P(x))}{x(1-x)Q(x)}\,dx .\qquad\text{(5)}
```
The uniform bound just proved gives $`C(\varepsilon,\eta)\to C(\varepsilon,0)`$ as $`\eta\downarrow0`$.

**Parameter choice.** Define $`\psi(t)=\int_0^1\exp(-ty)\,dy`$, equal to $`(1-\exp(-t))/t`$ for $`t\ne0`$. At $`\eta=0`$, (5) becomes
```math
 C(\varepsilon,0)=\int_0^1\frac{\psi(\varepsilon x)\psi(\varepsilon(1-x))}{\psi(\varepsilon)}\,dx .\qquad\text{(6)}
```
By strict Hölder for distinct exponential parameters, $`\psi`$ is strictly log-convex. Since $`\psi(0)=1`$, interpolation between $`0`$ and $`\varepsilon`$ bounds the ratio by one, strictly inside the interval. For fixed interior $`x`$ it is at most $`1/[\varepsilon x(1-x)(1-\exp(-\varepsilon))]`$, which tends to zero as $`\varepsilon\to\infty`$. The dominating function is one. Thus $`C(\varepsilon,0)\to0`$.

Put $`\gamma=\min(1,\delta)`$. Choose $`\varepsilon`$ large enough that $`C(\varepsilon,0)<\gamma/3`$, then $`\eta>0`$ small enough that $`I<1`$ and $`C(\varepsilon,\eta)<2\gamma/3`$. Keep them fixed. Choose $`N_0`$ so that for all $`N\ge N_0`$ both premises hold and $`T/T_0<\gamma`$. At each such $`N`$, (1) is continuous in the payoffs on the open set of positive interior fitnesses. Choose $`a_N>0`$ small enough to preserve all strict inequalities. Divide the matrix by its largest entry. No uniform lower bound on $`a_N`$ or interchange of the $`\varepsilon,\eta,N`$ limits is needed.

### How the unperturbed construction works

In this construction the up move is favored when $`N-i>\eta N/\varepsilon`$ and disfavored when $`N-i<\eta N/\varepsilon`$. The latter fraction can be made small. For fixed positive $`\eta`$, the final product grows without bound with $`N`$, whereas the normalized time tends to a limit continuous at $`\eta=0`$. This explains how the two effects can coexist. The construction gives no sharp onset size.

**Numerical values in (6).** Expanding the two exponentials in the integral representations of the factors and integrating the absolutely convergent series gives the numerator integral
```math
 \sum_{k\ge0}(-\varepsilon)^k\,\frac{2H_{k+1}}{(k+2)!},\qquad H_j=\sum_{\ell=1}^j1/\ell .
```
Indeed $`\int_0^1 x^m(1-x)^l dx=m!l!/(m+l+1)!`$ by integration by parts, and summing $`1/[(m+1)(l+1)]`$ over $`m+l=k`$ gives $`2H_{k+1}/(k+2)`$. The denominator series has coefficients $`1/(k+1)!`$ in $`(-\varepsilon)^k`$. For $`0<\varepsilon\le50`$ the absolute successive ratios past 219 are bounded by $`2\varepsilon/(k+3)`$ and $`\varepsilon/(k+2)`$, respectively. [continuum.py](audit-opus/second/continuum.py) brackets both sums by the partial sums through 219 and 220 and divides opposite bounds. At $`\varepsilon=1,3,5,11,50`$ the results round to $`0.986,0.896,0.778,0.523,0.179`$.

## 4. Where the second conjecture does hold

For $`N=2`$ the two probabilities sum to one, so the strict premises cannot both hold. For $`N\ge3`$ they say
```math
 q_0>D/N,\qquad q_n>D/N .\qquad\text{(7)}
```
In (7) and below the products can be multiplied by a common positive factor. Reversal exchanges the endpoint tests and preserves the time. For later use define $`S_j=\sum_{i<j}q_i`$, $`U_j=\sum_{i>j}q_i`$ on indices $`0,\ldots,n`$. By collecting denominators $`q_j`$ in (2),
```math
 G:=D(T/N-n)=\sum_{j=1}^{n-1}
 \frac{1}{q_j}\left[
 \frac{S_j(U_j-(n-j)q_j)}{N-j}
 +\frac{U_j(S_j-jq_j)}{j+1}\right].\qquad\text{(8)}
```
Indeed the first numerator uses $`L_j=S_j`$, $`R_j=U_j+q_j`$ and subtracts $`S_j`$ after division. The second uses $`R_{j+1}=U_j`$, $`L_{j+1}=S_j+q_j`$ and subtracts $`U_j`$. The end terms at $`j=0,n`$ vanish after subtraction, and all subtractions sum to $`nD`$.

**Two hand checks.** At $`N=3`$, write $`q=(1,x,y)`$, $`x=r_1,y=r_1r_2`$. Then $`2G=2r_2-1-y`$. The premises imply $`x+y<2`$ and $`2y>1+x`$, whence $`x<1`$. Therefore
```math
 (2-x)r_2>\frac{(1+x)(2-x)}{2x}\ge1
```
since $`2-x-x^2\ge0`$. Thus $`G>0`$.

At $`N=4`$ write $`q=(p,x,y,s)`$, $`z=(x+y)/2`$. Both endpoints exceed $`z`$ by (7). At $`p=s=z`$, (8) gives $`G=5z(x-y)^2/(4xy)`$. On $`p,s\ge z`$,
```math
 \partial_pG=\frac56\left(\frac{y+s}{x}+\frac{s}{y}\right)-\frac76>0 ,
```
because the parenthesis is at least $`1+(3y/x+x/y)/2\ge1+\sqrt3`$. Reflection gives the same sign for $`\partial_s G`$. Hence $`G>0`$. Neither hand check requires affine fitnesses.

**Integer certificate through $`N=14`$.** For positive affine fitnesses the ratios are monotone in one direction since the cross difference is a fixed multiple of $`j-i`$. The nonincreasing direction is impossible under (7), as then every $`q_i\ge\min(q_0,q_n)`$ by unimodality. Thus the ratios increase, so $`q_j^2\le q_{j-1}q_{j+1}`$. By AM–GM the sequence $`q`$ is convex in the ordinary sense. Its minimum occurs at some interior $`m`$. By reflection assume $`1\le m\le\lfloor n/2\rfloor`$. The following certificate works for every positive convex sequence satisfying (7).

Represent the interior values by
```math
 p_i=z+\sum_{j=2}^{m}x_{j-1}(j-i)_+
       +\sum_{j=m}^{n-2}x_j(i-j)_+,\qquad 1\le i<n .
```
Here $`z=q_m>0`$, the $`x`$'s are nonnegative and $`t_+=\max(t,0)`$. This represents $`p_i=q_i`$ by taking the successive increments of the outward slopes on each side of $`m`$, starting from slope zero at the minimum. Put $`S=\sum_{i=1}^{n-1}p_i`$ and
```math
 L=\begin{cases}2p_1-p_2&m>1,\\p_1&m=1,\end{cases}
 \qquad
 R=\begin{cases}2p_{n-1}-p_{n-2}&m<n-1,\\p_{n-1}&m=n-1.\end{cases}
```
Then $`q_0\ge L,q_n\ge R`$ by convexity and minimality. By (7), $`nq_0>S+q_n\ge S+R`$, and $`nq_n>S+q_0\ge S+L`$. Thus the following linear forms can equal $`2nq_i`$ with both $`u,v`$ strictly positive,
```math
 \begin{aligned}
 W_0&=(2-A)(S+R)+nA L+u,\\
 W_i&=2n p_i\quad(1\le i<n),\\
 W_n&=(2-B)(S+L)+nB R+v .
 \end{aligned}
```
Use $`A=\mathbf1_{\{m>1,\ (n,m)\ne(13,2)\}}`$ and $`B=\mathbf1_{\{m<n-1\}}`$. Each choice either uses the strict lower bound alone or averages it with the extrapolated bound. At $`(13,2)`$ the strict bound alone for the left endpoint avoids negative coefficients in this expansion. For either choice, subtracting the indicated lower bound from the true scaled endpoint leaves strictly positive slack.

Substitute $`W`$ for $`q`$ in (8), which scales $`G`$ by $`2n`$. Multiply by $`H\prod_{j=1}^{n-1}W_j`$ where $`H=\mathrm{lcm}(1,\ldots,n)`$. All factors are positive. The resulting homogeneous polynomial has degree $`n`$. To specify the entire finite calculation, let $`E_j`$ be $`H`$ times the bracket in (8) evaluated at $`W`$. Start with $`(P,F)=(1,0)`$ and for $`j=1,\ldots,n-1`$ update simultaneously
```math
 (P,F)\ \gets\ (P W_j,\ F W_j+P E_j).
```
Induction gives $`F=P\sum_{\ell\le j} E_\ell/W_\ell`$. Polynomial addition adds coefficients and multiplication uses convolution. [small.py](audit-opus/second/small.py) stores the exponent vector in base $`n+1`$ in variable order $`z,x_1,\ldots,x_{n-2},u,v`$. Since all intermediate degrees are at most $`n`$, adding keys in a multiplication never carries. The code tests each final nonzero coefficient for positivity via its minimum, and separately tests the coefficient of $`z^{n-1}u`$ for strict positivity.

For $`n=2,\ldots,13`$ and every listed $`m`$, all 42 cases pass, covering 12,067,200 nonzero coefficients in total. Since $`z,u>0`$, this proves $`G>0`$ and $`T>T_0`$ throughout the stated range. This argument makes no prediction for larger sizes.

### Independent expansion

[convex.cpp](checks/convex.cpp) builds the two sides of the minimum by adding successive slopes. It uses (2) directly, with every sum evaluated at $`W`$. Before clearing interior denominators the expression for $`2nH G(W)`$ is
```math
 2nH(R_1+L_n-nD)+
 \sum_{j=1}^{n-1}\frac{H}{p_j}
 \left(\frac{L_jR_j}{N-j}+\frac{L_{j+1}R_{j+1}}{j+1}\right).
```
The outside terms cancel $`W_0`$ and $`W_n`$ in their denominators. Clear the $`p_j`$ in descending order. This gives the same polynomial up to a positive constant. Four bits per exponent suffice since the degree is at most 13. Compilation with `-ftrapv` traps signed overflow. The second expansion checks the count, all signs and the same strictly positive coefficient in each case.

## 5. Continuum comparison

Let $`Q`$ be positive and log-concave on $`[0,1]`$. For $`0<x<1`$ let $`A_L=P(x)/x`$ and $`A_R=(I-P(x))/(1-x)`$, using $`P(x)=\int_0^xQ`$ and $`I=P(1)`$. The normalized integrand of (5) is $`A_L A_R/(Q(x)I)`$. Its reciprocal is $`Q(x)(x/A_R+(1-x)/A_L)`$.

At each $`0<x<1`$ choose a supporting line to $`\log Q`$ with slope $`-k`$. Then $`Q(t)\le Q(x)\exp[-k(t-x)]`$, so $`A_L\le Q(x)\psi(-kx)`$ and $`A_R\le Q(x)\psi(k(1-x))`$. The reciprocal is at least $`x/\psi(k(1-x))+(1-x)/\psi(-kx)=\psi(k)/[\psi(kx)\psi(k(1-x))]\ge1`$ by log-convexity, with $`\psi(0)=1`$. This bounds the normalized integrand throughout the open interval. Its one-sided limits at the endpoints are one.

The identity uses $`\psi(-t)=\exp(t)\psi(t)`$. The logarithm is bounded below by its endpoint chord and above by any interior supporting line, so it has finite one-sided limits. The shrinking averages converge to the corresponding interior limits of $`Q`$. Use those limits also for the degenerate averages. The discrete comparison needs the matching in [Theorem 1](proof.md). For $`N=3`$ and $`q=(1,2,4)`$ the first contribution to $`T/N`$ is $`15/14>1`$.

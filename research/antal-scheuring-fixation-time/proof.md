# Comparing fixation times and locating the minimum fixation probability

## Common conventions

At size $`N\ge2`$ let $`f_i,g_i>0`$ be the fitnesses of types A and B at A-count $`i`$, $`1\le i<N`$. Use the transition probabilities of [Antal and Scheuring (AS), Eqs. 3–4](https://arxiv.org/pdf/q-bio/0509008#page=3) and [Pires and Broom (PB), Eqs. 5–7](https://arxiv.org/pdf/2207.07716#page=4). Thus
```math
 \lambda_i=\frac{i f_i}{i f_i+(N-i)g_i}\frac{N-i}{N},\qquad
 \mu_i=\lambda_i g_i/f_i .
```
The remaining probability is a holding step. Put
```math
 q_0=1,\qquad q_j=\prod_{i=1}^j g_i/f_i,\qquad
 D=\sum_{j=0}^{N-1}q_j,\qquad L_i=\sum_{a<i}q_a,\quad R_i=D-L_i .
```
Starting from one A, the probability of hitting $`N`$ before zero and the mean number of updates conditional on this event are
```math
 \rho=1/D,\qquad T=\frac1D\sum_{i=1}^{N-1}\frac{L_i R_i}{\lambda_i q_i}.\qquad\text{(1)}
```
These are AS Eqs. 9, 24–25 and PB Eqs. 8, 32.

To derive (1), let $`h_i`$ be the probability of exiting at $`N`$. Its first-step equation gives $`h_{i+1}-h_i=(g_i/f_i)(h_i-h_{i-1})`$. Thus its increments are proportional to $`q_{i-1}`$ and the boundary data give $`h_i=L_i/D`$. Let $`v_i`$ be the expected number of updates times the indicator of success, with the indicator inside the expectation. This is finite because at fixed parameters there is a positive lower bound on the probability of reaching a boundary within $`N`$ updates from any mixed state. The first-step equation is
```math
 \frac{v_{i+1}-v_i}{q_i}-\frac{v_i-v_{i-1}}{q_{i-1}}
 =-\frac{h_i}{\lambda_i q_i}.
```
Sum from 1 to $`j`$, multiply by $`q_j`$ and sum from $`j=0`$ to $`N-1`$. Both boundary values of $`v`$ vanish, giving $`Dv_1=\sum_i R_i h_i/(\lambda_i q_i)`$. Now $`T=v_1/h_1`$ gives (1).

A lone B has probability $`1-h_{N-1}=q_{N-1}/D`$ and the same conditional time. Indeed reflection replaces $`q_j`$ by $`q_{N-1-j}/q_{N-1}`$, exchanges the partial sums up to that scaling and takes the up probability at reflected index $`N-i`$ to $`\mu_i`$. The identity $`\mu_i q_{i-1}=\lambda_i q_i`$ makes (1) invariant.

## I. A finite comparison without a size cutoff

**Theorem 1.** For [AS §5](https://arxiv.org/pdf/q-bio/0509008#page=17) the following comparison suffices. If $`g_i/f_i`$ is nonincreasing then $`T\le N(N-1)`$. For $`N\ge3`$ equality holds exactly when all the ratios are one. In particular the third conjecture of AS holds strictly under its two strict endpoint comparisons.

For the last implication, for positive affine fitnesses the cross difference $`g_i f_j-f_i g_j`$ is a constant times $`j-i`$. Its value at $`(1,N-1)`$ is positive under the premise, so the ratios decrease strictly. The premise is impossible at $`N=2`$. No restriction on the position of the fitness crossing is needed. At neutrality (1) gives $`N(N-1)`$ directly, and at $`N=2`$ it always gives two.

The same theorem gives the first conjecture of that section (a > c and b < d), again strictly for N ≥ 3, because (N−2)(ad−bc) + b(d−b) + c(a−c) + (b−c)² > 0 makes g_i/f_i decrease. The second conjecture is false: at N = 10000 the payoffs (0,1,0.00016,0.99942) satisfy its premise and give T < 0.95 N(N−1).

See [the companion proof](first-and-second.md) for the determinant calculation, exact counterexamples and the small-size proof.

### Rearranging the gap

Use
```math
 \frac1{N\lambda_i q_i}=\frac1{(N-i)q_i}+\frac1{i q_{i-1}}.
```
The gap $`D(N-1-T/N)`$ equals
```math
 \sum_{0\le a<i\le r<N}\left[
 \frac{q_a}{N-i}\left(1-\frac{q_r}{q_i}\right)+
 \frac{q_r}{i}\left(1-\frac{q_a}{q_{i-1}}\right)\right].\qquad\text{(2)}
```
Indeed the two positive summands at each $`i`$ sum to $`L_i+R_i=D`$.

For each lag $`d\in\{0,\ldots,N-2\}`$ put $`m=N-1-d`$ and $`r_x=q_{x+d}/q_x`$ for $`0\le x\le m`$. This sequence is nonincreasing by multiplication of the one-step inequalities. On the triangle $`0\le a<i\le m`$ set
```math
 X(a,i)=q_a(1-r_i),\qquad Y(a,i)=q_{i+d}(1-1/r_a).
```
In the first term of (2) take $`d=r-i`$. In the second take $`d=i-1-a`$ and use the pair $`(a,r-d)`$. Each parametrization covers the triangle exactly once at each lag. Thus the contribution is
```math
 \sum_{a<i\le m}\big[h(i)X(a,i)+h(m-a)Y(a,i)\big],\qquad
 h(0)=0,\quad h(k)=1/(N-k)\quad(1\le k\le m).\qquad\text{(3)}
```

### The pair inequality

We claim
```math
 X(a,i)+Y(b,j)\ge0\qquad(b\le a\le j\le i,\ a<i,\ b<j).\qquad\text{(4)}
```
Write $`p=q_a`$, $`t=q_{j+d}`$, $`r=r_i`$, $`u=r_b`$, so $`0<r\le u`$. Decreasing successive ratios imply that $`q`$ is unimodal, with no interior dip below both endpoints of an interval. Once $`q_y<q_x`$ with $`x<y`$, it decreases thereafter.

* If $`r>1`$, then $`q_i\ge q_a`$ since $`q_{i+d}>q_i`$. Both $`q_{a+d}\ge pr`$ and $`q_{i+d}\ge pr`$, so $`t\ge pr`$. Hence $`t(1-1/u)\ge pr(1-1/r)=p(r-1)`$.
* If $`u<1`$, then $`q_{b+d}<q_b`$ implies $`t\le q_{a+d}\le pu`$. Hence $`t(1-1/u)\ge pu(1-1/u)=p(u-1)\ge p(r-1)`$.
* If $`r\le1\le u`$, both terms in (4) are nonnegative.

Each comparison is strict if $`r<u`$.

### Matching the weights

Write $`h(i)=\sum_{k=1}^i[h(k)-h(k-1)]`$. In layer $`1\le k\le m`$, match each $`X`$ indexed by $`i\ge k`$ to one $`Y`$ indexed by $`b+k\le m`$. The map on triangle indices is
```math
 (a,i)\mapsto(b,j)=
 \begin{cases}
 (m-i,a)&a+k>m,\\
 (a,m-i)&a+k\le m,\ i+k>m,\ a+i<m,\\
 (a,i)&\text{otherwise}.
 \end{cases}\qquad\text{(5)}
```
In the first case $`m-i\le m-k<a`$. In the second, $`a<m-i<k\le i`$. The last case has $`a+k\le m`$. Thus (4) applies and the image condition holds. Among the pairs indexing the second sum, the first branch reaches exactly those with $`j+k>m`$ and $`b+j<m`$ (inverse $`(j,m-b)`$). The second branch reaches exactly those with $`j<k`$ and $`j+k\le m`$ (inverse $`(b,m-j)`$). For the latter, $`b<j`$ ensures $`b+(m-j)<m`$. The remaining pairs have $`j\ge k`$ because $`j<k`$ and $`j+k>m`$ imply $`b+j<m`$ by $`b\le m-k`$. They are fixed. This proves bijectivity.

Every layer sum is nonnegative and all layer increments are positive. This proves (3) is nonnegative and hence the bound. If the one-step ratios vary, choose $`d=1`$, $`(a,i)=(0,m)`$, $`k=1`$ so $`b=0`$ and $`r_i<r_b`$. If instead they are constant $`R\ne1`$, the same pair has $`j\ge1`$ and $`t=pR^{j+1}`$, giving strictness in the relevant first or second case. This proves the equality assertion. The Lean certificate proves the weak inequality including both affine applications.

## II. The global minimum under weak selection

In Part II fitness is $`1-w+w\pi`$, where $`\pi`$ is the payoff sum against the other $`N-1`$ players divided by $`N-1`$. We minimize the probability $`\rho_N`$ of a single A taking over. Use PB Eqs. 3–4 with fixed real payoffs $`(a,b,c,d)`$, baseline one, and sufficiently small $`w>0`$. Set
```math
 \alpha=b-d>0,\quad \beta=c-a>0,\quad K=\alpha+\beta,\qquad
 F(x)=\alpha x-Kx^2/2.
```
These hypotheses describe strict anti-coordination. Define
```math
 Q_s(x)=e^{-sF(x)},\quad I_s=\int_0^1 Q_s(x)\,dx,\quad H(s)=s I_s.
```

**Theorem 2.** Suppose $`\alpha>\beta`$, or $`\alpha=\beta`$ and $`a\ge d`$. For all sufficiently small $`w>0`$ the sequence $`\rho_N`$ on integers $`N\ge2`$ strictly decreases up to its global minimum and strictly increases afterwards, allowing a tie of two adjacent minimizers. For every choice of minimizer,
```math
 N_{\min}=s_*/w+O(1),\qquad \rho_{N_{\min}}/w\longrightarrow 1/H(s_*),
 \qquad H'(s_*)=\int_0^1(1-s_* F)Q_{s_*}\,dx=0,\qquad\text{(6)}
```
where $`s_*>0`$ is unique. Writing $`P_s(x)=\int_0^x Q_s(t)\,dt`$, the conditional time there satisfies
```math
 \frac{T}{N_{\min}^2}\longrightarrow C(s_*)=
 \frac1{I_{s_*}}\int_0^1
 \frac{P_{s_*}(x)(I_{s_*}-P_{s_*}(x))}
 {x(1-x)Q_{s_*}(x)}\,dx .\qquad\text{(7)}
```
In particular $`w^2 T\to s_*^2 C(s_*)`$. For the remaining strict anti-coordination games there is no finite global minimizer for sufficiently small positive $`w`$.

### Uniqueness of the continuum optimum

Here $`F\ge0`$, its maximum is $`M=\alpha^2/(2K)`$, and $`E=F(1)=(\alpha-\beta)/2`$. The density of $`F(x)`$ under uniform $`x`$ is
```math
 h(y)=\frac{1+\mathbf1_{y>E}}{\sqrt{\alpha^2-2Ky}},\quad 0<y<M.
```
Indeed each inverse branch has this absolute derivative without the numerator. The density increases and is integrable. Put $`J(s)=e^{Ms}H'(s)`$. Differentiating on the bounded interval,
```math
 J'(s)=\int_0^M h(y)\,\partial_y\big[y(M-y)e^{s(M-y)}\big]dy
      =-\int_{(0,M)} y(M-y)e^{s(M-y)}\,dh(y).
```
Integration by parts includes the upward jump if $`0<E<M`$. At $`M`$ the boundary product is $`O(\sqrt{M-y})`$, and the last integrand against the continuous derivative is integrable there. At zero the boundary term vanishes too. Thus $`J'(s)\le J'(0)<0`$ for $`s\ge0`$, while $`J(0)=1`$. There is one zero, with $`H''(s_*)<0`$.

### Products and sign of the full product exponent

Write $`n=N-1`$, $`s=nw`$ and $`D_n=\sum_{j=0}^n q_{j,n}`$, making the size dependence explicit. Define
```math
 A(x)=b-1+(a-b)x,\quad B(x)=d-1+(c-d)x,\quad
 U=\log(1+wA),\quad V=\log(1+wB).
```
All fitnesses are positive uniformly for small $`w`$. The exclusion of self-interaction is important here. In fact
```math
 \log q_{j,n}=\sum_{l=1}^j[V(l/n)-U((l-1)/n)] .\qquad\text{(8)}
```
Let $`L(w)=\int_0^1(V-U)`$. The first order term is $`-wE`$. If $`\alpha=\beta`$, $`A`$ and $`B`$ have the same mean and slopes $`a-d-\alpha`$ and $`a-d+\alpha`$. The second order term of $`L`$ is $`-w^2\alpha(a-d)/6`$ by integrating the squares. For $`a=d`$ in this case the two functions are reflections so $`L=0`$. Consequently $`L\le0`$ for small $`w`$ in the theorem's minimizing cases. Otherwise $`L>0`$ and (8) gives $`\log q_{n,n}=nL+O(w)`$ by the rectangle rule, so $`\rho_N\to0`$ at fixed small $`w`$. Positivity rules out a finite minimizer there.

### Compact ranges of $`s`$

On every compact subinterval of $`(0,\infty)`$ one has smooth functions $`G_1,G_2`$ such that
```math
 wD_n=H(s)+wG_1(s)+w^2G_2(s)+O(w^3) .\qquad\text{(9)}
```
We give details because mere convergence of the values does not control the discrete turns. For $`x=j/n`$ the Euler–Maclaurin formula applied to (8) gives
```math
 n\int_0^x(V-U)+\tfrac12[(V+U)(x)-(V+U)(0)]
 +\frac{(V'-U')(x)-(V'-U')(0)}{12n}+O(w/n^3).
```
The error is uniform even for partial sums by the fourth derivative remainder and the order-three endpoint term, since derivatives up to order four are uniformly $`O(w)`$. Substituting $`n=s/w`$ gives a smooth expression at $`w=0`$ by removing the factor $`w`$ in the integral. Its leading term is $`-sF(x)`$. Exponentiating and Taylor expanding yields $`Q_s(x)+wP_1(s,x)+w^2P_2(s,x)+O(w^3)`$ uniformly, with smooth coefficients on the compact rectangle. Sum these three coefficients on the closed grid with weight $`w`$, using the same quadrature formula (now both endpoints have positive half weight). The integral multiplier is $`s`$, the endpoint multiplier $`w/2`$, and the first derivative multiplier $`w^2/(12s)`$. This proves (9) with a uniform remainder, since $`w(n+1)`$ is bounded.

With forward differences in $`n`$ at fixed $`w`$, (9) gives
```math
 \Delta D_n=H'(s)+O(w),\qquad
 \Delta^2 D_n=wH''(s)+O(w^2).\qquad\text{(10)}
```
Indeed each remainder in $`D_n`$ is $`O(w^2)`$ even before differencing. The compact estimates may be used on slightly enlarged intervals.

### Both tails, uniformly over all integer sizes

Here and below constants can depend on the fixed payoffs. For a fixed prefix length $`j`$ interpolate $`n`$ by a real $`t\ge\max(1,j)`$ in (8). Differentiation gives
```math
 \partial_t\log q_{j,t}
 =-\frac{w}{t^2}\sum_{l=1}^j
 \left[\frac{(c-d)l}{1+wB(l/t)}
       -\frac{(a-b)(l-1)}{1+wA((l-1)/t)}\right].
```
The sum is $`Kj^2/2+O(j+wj^2)`$. Consequently $`\left|\partial_t\log q_{j,t}\right|\le Cwj^2/t^2`$. There are fixed $`j_0,c_0>0`$ such that for $`j\ge j_0`$ and small enough $`w`$ the signed derivative satisfies $`\partial_t\log q_{j,t}\le -c_0wj^2/t^2`$. Also $`|\log q_{j,t}|\le Cwj`$.

For $`nw`$ small, the changes in the $`n+1`$ old terms sum in absolute value to $`O(wn)`$ by this derivative bound. The added term $`q_{n+1,n+1}=1+O(wn)`$, hence $`\Delta D_n>0`$ for $`nw\le\delta`$ with fixed sufficiently small $`\delta>0`$.

For $`\alpha>\beta`$, (8) and the linear first order terms give
```math
 \log q_{j,t}=-wj(\alpha-Kj/(2t))+O(wj/t+w^2j).
```
Since $`\alpha-K/2>0`$, this gives $`q_{j,t}\le C e^{-cwj}`$ for all $`j\le t`$. For $`nw\ge S`$ with fixed sufficiently large $`S`$, consider old terms with $`1/w\le j\le2/w`$. There are at least $`1/(2w)`$ such terms for small $`w`$, all bounded below by $`e^{-2C}`$ on $`[n,n+1]`$. For each such $`j`$, $`\partial_t q_{j,t}\le -e^{-2C} c_0/(w(n+1)^2)`$. Integrating over the unit interval and summing gives a total change at most $`-c_1/(nw)^2`$ for some $`c_1>0`$. Other terms with $`j\ge j_0`$ do not increase. Smaller indices contribute at most $`Cw/n^2`$, and the added term at most $`Ce^{-cnw}`$. Choosing $`S`$ large and then $`w`$ small gives $`\Delta D_n<0`$ throughout this unbounded tail.

For $`\alpha=\beta`$ and $`L\le0`$ split at $`p=\lfloor n/2\rfloor`$. Write
```math
 D_n=\sum_{j=0}^p q_{j,n}+q_{n,n}\sum_{j=0}^{n-p-1}\widetilde q_{j,n},
 \qquad \widetilde q_{j,n}=q_{n-j,n}/q_{n,n}.
```
The tilde product has the same form (8) for the swapped matrix $`(d,c,b,a)`$, with the same $`\alpha=\beta`$. On each half the preceding exponential bound holds since $`\alpha-Kj/(2n)\ge\alpha/2`$ there. Each cutoff increases by zero or one. The preceding change estimate applies to both unmultiplied sums, with any added term bounded by $`Ce^{-cnw/2}`$ and with the block $`[1/w,2/w]`$ included for sufficiently large $`S`$. Each sum is $`O(1/w)`$ by the geometric bound. For the multiplier, Euler–Maclaurin at $`x=1`$ as above gives
```math
 \log q_{n,n}=nL+B_0(w)+B_1(w)/n+O(w/n^3),\qquad B_i=O(w).
```
Thus $`q_{n,n}=O(1)`$ and its increase is at most $`Cw/n^2`$ because $`L\le0`$. Multiplying this possible increase by the second sum costs $`O(1/n^2)`$, absorbed by the decrease $`c_1/(nw)^2`$ of the first sum for small $`w`$. This proves the large-tail sign also on the boundary.

Combining the tails with (10), the first differences are positive below any sufficiently small fixed neighborhood of $`s_*`$ and negative above it. Inside a slightly larger neighborhood $`H''`$ is bounded away from zero on the negative side, so the differences strictly decrease through the transition. This gives a unique maximum of $`D_n`$ or two consecutive equal maxima. At any maximum the neighboring differences straddle zero, so $`H'(s)=O(w)`$ by (10). Since $`H''(s_*)<0`$, $`s=s_*+O(w)`$. Replacing $`n`$ by $`N=n+1`$ and using (9) proves (6).

### Time at the minimum

In fact for any sequence $`Nw\to s\in(0,\infty)`$, $`N\to\infty`$, we have $`q_j=Q_s(j/N)+o(1)`$ uniformly by (8), including the harmless grid change. These products stay bounded above and away from zero. Put $`x=i/N`$. The averages $`L_i/i`$ and $`R_i/(N-i)`$ differ uniformly by $`o(1)`$ from $`P_s(x)/x`$ and $`(I_s-P_s(x))/(1-x)`$, respectively. Compare each grid value with the average on its own cell using uniform continuity before averaging, which works even for one cell. Also $`D/N\to I_s`$ and $`\lambda_i/[x(1-x)]\to1`$ uniformly. In $`T/N^2`$ the summands of (1) thus form a Riemann sum with mesh $`1/N`$ for (7), with continuous extension at both ends by the average formulas. This proves the stated limit.

## III. Exact finite verification

### Enclosures for dove fixation

For $`(11/2,5,6,3)`$, $`F=2x-5x^2/4`$, $`M=4/5`$. The checked rational intervals are
```math
 2.341623982718819251 < s_* < 2.341623982718819252,
 \qquad 1.12526346770320<C(s_*)<1.12526346770321.
```
Here is the precise justification of the standalone arithmetic in `checks/check_dove.py`. For proposed endpoints $`2<a<b<3`$ and $`z=sF(x)`$ on that bracket, $`0\le z\le3`$. Use the degree 31 and 32 Taylor polynomials as lower and upper bounds for $`e^{-z}`$ by the signed Taylor remainder. The lower bound is positive since $`e^{-3}>1/27`$ and $`3^{32}/32!<1/27`$. For $`e^z`$ use the degree 31 sum and that sum plus twice the degree 32 term, by the geometric tail bound. The checker expands powers binomially over rationals and integrates monomials exactly. To bound $`H'`$ at one endpoint, subtract the upper bound for the integral of $`z e^{-z}`$ from the lower bound for the integral of $`e^{-z}`$, or vice versa. The verified strict signs and uniqueness isolate the root.

On the full bracket take the lower polynomial for $`Q_b`$ and the upper polynomial for $`Q_a`$, using monotonicity in $`s`$. For each of these polynomials $`p`$ form
```math
 \frac{(\int_0^x p)(\int_x^1 p)}{x(1-x)}.
```
The division is exact by vanishing at both endpoints. These nonnegative bounds multiply the corresponding bounds for $`e^{sF}`$ at $`a`$ and $`b`$. Integrate and divide by the opposite bounds for $`I_s`$. The checker verifies strict enclosure in the proposed time interval. The decimal search only proposes endpoints.

### An additional coefficient certificate through 100

This computation addresses the stronger [coefficient conjecture](CONJECTURES.md). Theorem 1 is independent of it. Set $`x=f_1`$, $`y=g_{N-1}`$, $`u=g_1-f_1`$, $`v=f_{N-1}-g_{N-1}`$. Clear the common interpolation denominator $`N-2`$ by using
```math
 F_i=(N-1-i)x+(i-1)(y+v),\qquad
 G_i=(N-1-i)(x+u)+(i-1)y .
```
Let $`H=\mathrm{lcm}(1,\ldots,N-1)`$, $`c_i=H/(N-i)`$, $`e_i=H/i`$. Check every coefficient in
```math
 \mathcal P_N=H\left(\prod_{i=1}^{N-1}F_i\right)D(N-1-T/N).
```
Write a word as a product with one letter per position, using the corresponding linear form there. The positive part is $`(N-1)H`$ times the sum of one-cut words $`G^*F^*`$ (all cuts, including both ends). By (1) the negative part is a sum over $`0\le a<i\le r<N`$ of
```math
 G^a F^{i-1-a}(c_iF_i+e_iG_i)G^{r-i}F^{N-1-r}.\qquad\text{(11)}
```
Indeed the two denominators $`q_i,q_{i-1}`$ cancel the prefix of $`q_r`$ through $`i`$ or $`i-1`$, leaving disjoint products with $`q_a`$.

For an independent check, read suffixes backwards. For the empty suffix initialize $`(S,W,V,U)=((N-1)H,(N-1)H,-1,-1)`$. Here $`U`$ counts negative all-F words, $`V`$ counts negative one-cut words, $`W`$ allows only F before the marked factor in (11) or the positive weighted all-F word if there is no mark. $`S`$ also allows an initial run of G before entering $`W`$. Prepending position $`i`$ gives
```math
 U'=F_i U,\quad V'=G_i V+U',\quad W'=F_i W+(c_iF_i+e_iG_i)V,\quad S'=G_i S+W'.
```
For example the two options in $`S'`$ are to continue the initial G run or end it just before position $`i`$. Thus the final $`S`$ is $`\mathcal P_N`$. The checker expands these transfers with explicit exponent tuples $`(u\text{-degree},v\text{-degree},x\text{-degree})`$ and implicit remaining $`y`$-degree by homogeneity. Its tuple order is lexicographic. Every coefficient including zero is encoded as a decimal integer followed by a newline for the SHA-256 digest. The checker recomputes signs, counts and digests, so the signs do not rely on hash collision resistance. The optional generator uses a forward transfer with the $`x`$ coefficients packed into integer limbs, and is unnecessary for verification.

The file records one size, positive count and digest per row. A negative entry fails verification. For $`N\ge4`$ the proposed count is $`\binom{N+2}3-(3N-2)`$. This is the maximum possible. Position 1 requires $`x`$ or $`u`$, the last requires $`y`$ or $`v`$, ruling out two disjoint sets of $`N`$ monomials. Of the rest the $`N-2`$ with $`u,v`$ absent vanish by neutrality. For $`N=3`$ the gap polynomial is $`xv+yu`$.

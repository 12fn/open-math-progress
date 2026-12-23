# Proofs

**Status.** AI-generated. Sections 0 to 5 were read by one AI referee. Sections 6 to 8 were written by two AI referees and read by other AI sessions. No human has read any of it. What Lean checks is stated in [lean/faithfulness.md](lean/faithfulness.md).

| Section | Content |
|---|---|
| [0](#0-setting-and-results) | the model, Theorems 1 and 2 |
| [1](#1-general-facts) | general facts |
| [2](#2-proof-of-theorem-1) to [4](#4-why-verifypy-is-sound) | proofs of Theorems 1 and 2: the first clause fails |
| [5](#5-three-remarks) | convexity, Lemma 2.5, trivial ties |
| [6](#6-the-second-clause-fails) | Theorems A+ and A, two certified examples: the second clause fails |
| [7](#7-what-is-true) | Propositions B, C and D: what is true |
| [8](#8-why-unequal-ratios-help) | a limit in which equal ratios give no example |

## 0. Setting and results

The source is [Meaney, Kohandel and Novruzi, J. Math. Biol. 85, 51 (2022)](https://doi.org/10.1007/s00285-022-01819-y). Remark 2.8 ends (journal text, p. 12):

> We conjecture that the case ii) of Theorem 2.7 does not happen and therefore a* is not a critical point of e.

The [preprint](https://doi.org/10.1101/2022.01.26.477741) stops at "happen". Below, "the first clause" is that case (ii) does not happen, and "the second clause" is that a minimizer is not a critical point.

**Model.** Write $`S=n_1+n_2`$, $`K=n_{\max}`$, and $`j=3-i`$. Equations (1)–(4) are

```math
n_i'=\gamma_j n_j + [r_i(1-S/K)-\gamma_i-f_i]n_i,\qquad f_i=\alpha_i a+2\beta_i a^2 s
```

inside a treatment window at elapsed time $`s`$, and $`f_i=0`$ between windows. There are $`N`$ windows of common length $`\ell`$ ($`2\omega`$ in the source). Successive windows start one day apart. A window with amount $`D`$ has rate $`a=D/\ell`$, and its integrated loss is $`L_i(D)=\alpha_iD+\beta_iD^2`$. The constraints are $`0\le D_i\le D_{\max}`$ and $`\sum D_i\le D_{\rm tot}`$, with $`m=D_{\rm tot}/D_{\max}`$ a natural number and $`m<N`$. The objective is $`e=p_1n_1(T)+p_2n_2(T)`$. Derivatives in the amounts and in the rates differ by the common factor $`\ell`$, so orderings and ties are the same for both. The value of the field at window endpoints does not matter.

**Theorem 2.7 of the source** orders the derivatives of $`e`$ at a minimizer. Case (i) is a strict gap between the $`m`$-th and $`(m+1)`$-th smallest derivative. The minimizer is then *on/off*: $`m`$ amounts equal $`D_{\max}`$ and the others are 0. Case (ii) is equality of these two derivatives.

**Theorem 1.** Let

```math
r=(\tfrac1{20},\tfrac1{20}),\ \gamma=(\tfrac{29}{100},\tfrac{29}{100}),\ \alpha=(\tfrac9{10},\tfrac1{1000}),\ \beta=\alpha/3,\ K=1,\ n(0)=(\tfrac12,\tfrac12),\ p=(1,1),\ D_{\max}=3,
```

let the window length be any $`\ell\in(0,\tfrac1{50}]`$ day, and let $`T`$ be any time at or after the end of the last window. Take $`(N,m)=(2,1)`$ or $`(30,20)`$, so $`D_{\rm tot}=3`$ or $`60`$. Then every minimizer uses the whole budget, is not on/off, has at least two amounts strictly between 0 and 3, and falls in case (ii). With $`T`$ one day after the **start** of the last window the values are as follows. At other $`T`$ the comparison holds, but the numbers change.

| $`N,m`$ | $`e`$ for equal amounts $`3m/N`$ | $`e`$ for every feasible on/off schedule |
|---|---|---|
| 2, 1 | < 0.4562476 | ≥ 0.5056340 |
| 30, 20 | < 0.0019640 | ≥ 0.0022683 |

**Theorem 2.** Take two windows $`[0,\frac12]`$, $`[1,\frac32]`$, $`T=\frac32`$, $`D_{\max}=D_{\rm tot}=1`$, and

```math
n(0)=p=(1,1),\quad K=100,\quad r=(.01,.02),\quad \gamma=(.8,.8),\quad \alpha=(.5,3),\quad \beta=(.001,.002).
```

There is a unique minimizer $`(x,1-x)`$, with $`.4998720<x<.4998721`$, and there $`\partial_{D_1}e=\partial_{D_2}e<0`$.

Theorem 1 needs a short exact computation. In Theorem 2 the split, the tie and uniqueness are proved by hand, and only the decimal location uses a computation. Both conclusions persist for all nearby coefficients (section 2.5), so they do not rest on the symmetries of the examples.

In both theorems the gradient at the minimizer is nonzero. The second clause of the remark, that a minimizer is not a critical point of $`e`$, is not contradicted by them. It holds under a condition on the rates (sections 1.4 and 7.1) and fails in general (section 6).

## 1. General facts

On each closed time piece use the smooth field from its interior.

**1.1 Existence and bounds.** Let $`n(0)`$ have positive components. Before a first zero of a component its incoming term is nonnegative, so the integrating factor formula bounds that component below by a positive number. Hence both components stay positive. Exchange cancels in the sum, so $`S'\le(\max r_i)S(1-S/K)`$ while $`S\le K`$, and $`S\le K`$ is preserved. The solution exists on $`[0,T]`$.

**1.2 Smooth dependence.** On each fixed piece the field is a polynomial in the state, time, $`1/K`$ and the other coefficients. The solution is therefore a smooth function of its initial value, the amounts and the coefficients, and composing over the finitely many pieces keeps this. The field makes sense for amounts slightly outside $`[0,D_{\max}]`$, so ordinary derivatives exist at boundary points of the feasible set.

**1.3 Order.** Suppose $`\gamma_j-r_in_i/K>0`$ for all states considered. These are the off-diagonal entries of the state Jacobian. Then the flow preserves the componentwise order. Indeed, the evolution operator $`U(t,s)`$ of the linearized equation is entrywise nonnegative with positive diagonal: add $`cI`$ to make all entries of the coefficient matrix nonnegative, expand in ordered integrals starting with the identity, and multiply by $`e^{-c(t-s)}`$. For two ordered initial states, integrate this derivative along the segment joining them. All states on trajectories from the segment satisfy $`S\le K`$.

**1.4 Sign of the derivatives.** Differentiating in the rate $`a_h`$ of window $`W_h`$ gives

```math
-\partial_{a_h}n(T)=\int_{W_h}U(T,t)\big(n_i(t)(\alpha_i+4\beta_ia_hs)\big)_{i=1,2}\,dt .
```

Under the condition in 1.3 both components are strictly positive. If $`p\ne0`$ has nonnegative components, every partial derivative of $`e`$ is strictly negative at every feasible point. A minimizer exists by compactness, and it uses the whole budget, because $`m<N`$ and unused budget would allow some amount below the cap to increase. In particular, under this condition a minimizer is never a critical point of $`e`$, so the second clause of Remark 2.8 is true there. The paper's proof of Theorem 2.7 already uses this strict inequality, without a condition on the rates. We do not use Lemma 2.5 of the source (see section 5.2).

**1.5 The cutoff.** Under 1.4, a strict gap in the ordered derivatives after the $`m`$-th forces the minimizer to be on/off. This is Theorem 2.7(i). In short: if $`i`$ is among the first $`m`$ and $`D_i<D_{\max}`$, then $`D_j=0`$ for each $`j`$ beyond the cutoff, since otherwise moving a little from $`j`$ to $`i`$ would lower $`e`$. The total would then be below $`mD_{\max}=D_{\rm tot}`$, against 1.4. So the first $`m`$ amounts equal $`D_{\max}`$, and the budget makes the rest 0. Hence, **if some feasible point has a smaller value than every feasible on/off point, every minimizer is in case (ii).** Lean checks this step.

The condition in 1.3 holds in Theorem 1, where the entries are at least $`.29-.05=.24`$. In Theorem 2, $`S'\le.02S`$ gives $`S\le2e^{.03}\le200/97<2.07`$, using $`e^u\le(1-u)^{-1}`$, and the entries are at least $`.8-.02(2.07)/100>.79`$.

## 2. Proof of Theorem 1

Here $`S(0)=1=K`$ and $`\gamma_1n_1=\gamma_2n_2`$, so the start is an equilibrium of the untreated model and time before the first window changes nothing. By 1.5 it is enough to show that the equal schedule beats every feasible on/off schedule. We compare states at the starts of consecutive windows, with the final state taken one day after the start of the last window.

**2.1 Untreated time.** Put $`\Delta=n_1-n_2`$. Since $`r_1=r_2=r`$ and $`\gamma_1=\gamma_2=\gamma`$, without treatment $`S'=rS(1-S)`$ and $`\Delta'=(r(1-S)-2\gamma)\Delta`$. Starting from $`y`$ with $`S=y_1+y_2`$, after time $`h`$

```math
n_i=\frac{e^{rh}}{1+(e^{rh}-1)S}\big((1-c_h)y_i+c_hy_j\big),\qquad c_h=\tfrac12(1-e^{-2\gamma h}). \qquad\text{(1)}
```

For $`0<S\le1`$ the fraction is nondecreasing in $`e^{rh}`$.

**2.2 Lower map.** For a day with amount 3, the window multiplies $`n_i`$ by at least $`e^{-\gamma\ell-L_i(3)}`$: drop the growth term (nonnegative since $`S\le1`$) and the incoming term. By 1.3 the gap may then be started from this lower state. It has length $`h=1-\ell\in[\frac{49}{50},1)`$. Bound the factors in (1) using $`e^{rh}\ge e^{49r/50}`$, $`1-c_h\ge1-c_1`$ and $`c_h\ge c_{49/50}`$. A day with amount 0 is (1) with $`h=1`$.

**2.3 Upper map.** Let the day have amount $`D`$ and put $`x=\gamma/50\ge\gamma\ell`$. In the window expand the solution over the times at which mass changes type. This is iteration of the integral equation with the diagonal terms as integrating factors. Growth contributes a factor at most $`e^{r\ell}\le e^{r/50}`$. Without treatment and growth, the mass that switches an odd number of times is at most $`\frac12(1-e^{-2\gamma\ell})\le x`$. The mass that switches a positive even number of times is $`\frac12(1-e^{-\gamma\ell})^2\le x^2/2`$. Treatment only reduces these. Hence after the window

```math
n_i\le y_i:=e^{r/50}\big((e^{-L_i(D)}+x^2/2)\,n_i(0)+x\,n_j(0)\big).
```

If $`y_1+y_2\le1`$, order preservation lets the gap start from $`y`$. In (1) use $`e^{rh}\le e^{r}`$, $`1-c_h\le1-c_{49/50}`$ and $`c_h\le c_1`$. The checker confirms $`y_1+y_2\le1`$ on every day where this is used.

**2.4 The table.** Replace every exponential by a rational bound in the safe direction. This gives a rational lower map for amounts 0 and 3. The file [`certificate30.json`](checks/certificate30.json) lists, for each day $`d`$ and each number $`k\le m`$ of 3s used so far, at most six states in units of $`10^{-7}`$. The checker [`verify30.py`](checks/verify30.py) confirms in exact arithmetic that

* the start dominates the listed state for $`d=0`$;
* the lower map of each listed state, for either choice of amount with $`k\le m`$, dominates some state listed for the next day.

By induction and order preservation, the true state of **every** on/off schedule with at most $`m`$ threes dominates a listed state on every day. So its final total is at least the smallest listed final total. Iterating the upper map $`N`$ times from $`(\frac12,\frac12)`$ with $`D=3m/N`$ bounds the equal schedule from above. The results are the numbers in Theorem 1.

After the last window $`S`$ follows the scalar equation $`S'=rS(1-S)`$, whose flow is strictly increasing. The strict comparison at one day after the start of the last window therefore holds at every $`T`$ at or after the end of that window. With 1.4 and 1.5 this proves that every minimizer uses the full budget, is not on/off and is in case (ii). The total $`3m`$ is a multiple of 3, so exactly one fractional amount is impossible, and there are at least two. $`\square`$

**2.5 Nearby coefficients.** For fixed $`N`$, $`m`$ and window length there are finitely many on/off points. The strict inequalities and the condition in 1.3 involve finitely many continuous functions and a compact set. For each fixed $`T`$ the conclusion therefore holds on an open set of $`(r,\gamma,\alpha,\beta,K,n(0),p)`$, including unequal $`r_1\ne r_2`$, $`\gamma_1\ne\gamma_2`$ and $`p_1\neq p_2`$, a start that is not an equilibrium, and ratios $`\alpha_i/\beta_i\ne3`$. The same argument applies to Theorem 2.

## 3. Proof of Theorem 2

Put $`E(x,y)=e`$ for the amounts $`(x,y)`$ and $`G(x)=E(x,1-x)`$. By 1.4 every minimizer lies on the edge $`x+y=1`$.

**3.1 A path formula.** Fix the actual trajectory and treat its $`S(t)`$ in the diagonal coefficient as a known function. Start a path in either type, with weight one each. At time $`t`$ sum over $`k\ge0`$ switches, integrating over $`0<t_1<\cdots<t_k<t`$ with density

```math
e^{-.8t}(.8)^k\,dt_1\cdots dt_k.
```

For zero switches use weight $`e^{-.8t}`$. Call this measure $`\mu_t`$. Its mass is 2 by the exponential series. Each switch flips the type, denoted by $`i(u)`$. Define

```math
H=\int_0^t r_{i(u)}(1-S(u)/K)\,du,\qquad
 L=\int_0^t f_{i(u)}(u)\,du.
```

Then $`n_i(t)`$ is the integral of $`e^{H-L}`$ over paths ending in type $`i`$. To verify this, group terms by the last switch. The zero-switch term is the homogeneous diagonal solution, and the rest is the integral of the incoming rate times the other component's series up to that switch, propagated by the final diagonal factor. These are exactly the two scalar variation-of-constants equations with frozen $`S`$, which have a unique solution. Absolute convergence follows from the mass bound and bounded exponent. In particular $`S(t)=\int e^{H-L}\,d\mu_t`$.

At $`T`$ on the edge write $`L=xA+(1-x)B+Q`$, where $`A,B`$ are the time averages of the path's $`\alpha`$ over the first and second windows. Both lie in $`[.5,3]`$. Integrating $`2\beta a^2 s`$ on a window of length $`1/2`$ gives at most $`.002D^2`$, even with switches. Thus

```math
0\le Q\le .002(x^2+(1-x)^2)\le .002,\qquad 0\le H\le .03 .
```

**3.2 The strict gap.** For the objective with growth and quadratic loss removed,

```math
J_0(x)=\int e^{-xA-(1-x)B}\,d\mu_T,\qquad
 .998 J_0(x)\le G(x)\le (100/97)J_0(x).
```

Time reversal preserves the measure (reverse the ordered switch times about $`T`$ and use the final type as initial type), so $`J_0(0)=J_0(1)=C`$. Swapping the two types also preserves the measure and replaces $`A`$ by $`3.5-A`$. By convexity the maximum of $`e^{-a}+e^{-(3.5-a)}`$ on $`[.5,3]`$ is at an endpoint. Pairing paths and using total mass 2 gives

```math
C\le e^{-.5}+e^{-3}< 2/3+1/16<3/4 .
```

Indeed $`e^{.5}>1.5`$ and $`e^{1.5}>4`$ by the cubic Taylor lower bound for the latter.

The saving from splitting in this comparison model is a square,

```math
C-J_0(1/2)=\tfrac12\int (e^{-A/2}-e^{-B/2})^2\,d\mu_T .
```

Keep only paths with exactly one switch, in the gap. Their mass is $`.8 e^{-1.2}`$, and their two averages are $`.5,3`$ in some order. Hence

```math
C-J_0(1/2)\ge .4 e^{-1.2}(e^{-.25}-e^{-1.5})^2>1/40 .
```

For the last inequality use $`e^{1.2}<3/(1-.2)<4`$, $`e^{-.25}\ge .75`$, and $`e^{-1.5}<.25`$. Here $`e<3`$ follows from the exponential series. Finally,

```math
G(1/2)\le(100/97)(C-1/40)<.998 C\le\min(G(0),G(1)),
```

since $`(100/97-.998)(3/4)<(100/97)/40`$.

So every minimizer lies strictly between the ends of the edge, both amounts are positive, and $`0=G'(x)=\partial_{D_1}e-\partial_{D_2}e`$. This is the tie. In the notation of Theorem 2.7 it is the case $`k=1`$, $`l=N=2`$, which the source's proof allows explicitly.

**3.3 Uniqueness.** We show $`G''>0`$ on $`[0,1]`$. Primes are derivatives in $`x`$ along the edge.

Let $`H_t,L_t`$ be the exponents up to time $`t`$, and write $`L_t=xA_t+(1-x)B_t+Q_t`$ with $`A_t,B_t\in[0,3]`$. Here $`Q_t=x^2q_1+(1-x)^2q_2`$ with $`0\le q_1,q_2\le.002`$, so $`|Q_t'|\le.004`$ and $`0\le Q_t''\le.008`$. Let $`M_1,M_2`$ be the maxima of $`|S'|`$ and $`|S''|`$ over $`t`$ and $`x`$. Then $`|H_t'|\le(.02)(1.5)M_1/100=.0003M_1`$ and $`|H_t''|\le.0003M_2`$. Differentiating $`S=\int e^{H-L}d\mu_t`$,

```math
M_1\le2.07(3.004+.0003M_1)\ \Rightarrow\ M_1<6.3,\quad |H_t'|<.002,
```

```math
M_2\le2.07(3.006^2+.008+.0003M_2)\ \Rightarrow\ M_2<19,\quad |H_t''|<.006 .
```

At $`t=T`$,

```math
G''=\int e^{H-L}\big((H'-L')^2+H''-L''\big)d\mu_T\ \ge\ \int e^{H-L}(H'-L')^2d\mu_T-.014\,G .
```

By convexity $`J_0\le C<3/4`$ on $`[0,1]`$, so $`G<.78`$ and the last term is less than $`.011`$. In the integral keep only paths with exactly one switch, in the gap. There $`|A-B|=2.5`$, so $`(H'-L')^2\ge(2.5-.006)^2>6.2`$. The two kinds of path have equal mass $`.4e^{-1.2}`$, and their linear losses add to $`3.5`$, so by the arithmetic–geometric mean inequality their weights $`e^{H-L}`$ add to at least $`2(.998)e^{-1.75}`$. The integral is at least

```math
(.4)(2)(.998)(6.2)\,e^{-2.95}>4.9/27>.18 .
```

So $`G''>.16`$, and the minimizer is unique.

**3.4 Location.** [`checks/verify.py`](checks/verify.py) checks that $`G'(.4998720)<0<G'(.4998721)`$, with the enclosures $`(-210\pm1)10^{-10}`$ and $`(445\pm1)10^{-10}`$. Section 4 explains why the check is sound. $`\square`$

## 4. Why `verify.py` is sound

Let $`z_i=\partial n_i/\partial x`$ along the edge. For each listed $`x`$ the certificate gives polynomials for $`(n_1,n_2,z_1,z_2)`$ on 24 time pieces of length $`1/16`$, eight for each window and eight for the gap. The checker uses exact integers and fractions to confirm the following.

* The initial value is $`(1,1,0,0)`$ and consecutive pieces join exactly.
* On each piece the sums of absolute values of the coefficients are at most 3 for $`n_i`$ and 8 for $`z_i`$. These bound the polynomials on the piece.
* The difference between the polynomials' time derivative and the right-hand side of the differential equation for $`(n,z)`$ has coefficient sum at most $`10^{-26}`$ in each component.

Let $`\delta`$ be the difference from the true solution in the maximum norm. As long as $`\delta\le1`$, both lie in the box $`|n_i|\le4`$, $`|z_i|\le9`$. There the maximum-norm Lipschitz constant of the right-hand side is less than 16. The $`z`$ rows dominate: per-capita terms contribute at most $`6.1+.8`$, incoming exchange $`.8`$, the derivative of the loss in $`x`$ at most $`6.1`$, and the crowding terms less than $`.1`$ because of the factor $`r_i/100`$. Gronwall gives

```math
\delta\le\tfrac32\,e^{24}10^{-26}<\tfrac32\,3^{24}10^{-26}<10^{-14},
```

so $`\delta`$ never reaches 1. The error in $`n_1+n_2`$ or $`z_1+z_2`$ is at most twice this, and the checker adds it to each comparison.

## 5. Three remarks

**5.1 The objective is not convex in general.** The source leaves convexity open in section 2.3. Take $`r=0`$ and two identical populations. Exchange cancels in $`S`$, so $`e=S(0)\exp(-\sum_i(\alpha D_i+\beta D_i^2))`$ for $`p=(1,1)`$. As a function of one amount, with the others 0, its second derivative at 0 is $`S(0)(\alpha^2-2\beta)`$. This is negative when $`2\beta>\alpha^2`$. By 1.2 it stays negative for small $`r_i>0`$.

**5.2 Lemma 2.5 needs a further condition.** The lemma says that all $`\partial_{a_i}n_j(t)\le0`$ at a minimizer. Take $`p=(0,1)`$, $`K=1`$, $`r=(.3,.3)`$, $`\gamma=(.01,.01)`$, $`\alpha=(1,.02)`$, $`\beta=\alpha/3`$, start $`(\frac12,\frac12)`$, windows $`[0,.02]`$ and $`[1,1.02]`$, and $`T=2`$. The untreated solution is constant. Linearizing about it, perturbations of $`S`$ decay like $`e^{-r\tau}`$ and those of $`n_1-n_2`$ like $`e^{-2\gamma\tau}`$. So at zero treatment

```math
\frac{\partial n_2(T)}{\partial D_h}=\frac14\cdot\frac1\ell\int_{W_h}\Big((\alpha_1-\alpha_2)e^{-2\gamma(T-t)}-(\alpha_1+\alpha_2)e^{-r(T-t)}\Big)dt .
```

The integrand is positive once $`T-t>\ln(1.02/.98)/.28\approx.143`$, which holds in both windows. Removing type 1 cells makes room for type 2 cells. By continuity both derivatives are positive on $`[0,\delta]^2`$ for some $`\delta>0`$. With $`D_{\max}=D_{\rm tot}=\delta`$ the unique minimizer of the model's objective is therefore the zero schedule, where $`\partial_{a_i}e>0`$ for both $`i`$. This contradicts Lemma 2.5, and Theorem 2.7 does not apply there because it orders nonpositive derivatives. The condition $`\gamma_j>r_in_i/K`$ in 1.3 is enough to repair the lemma. This statement concerns the model as written and is not a statement about treatment.

**5.3 Trivial ties.** If $`\beta=0`$ and the two populations are identical with $`r=0`$, then $`e`$ depends only on the total amount, and all derivatives are always equal. That already makes case (ii) possible in a degenerate way, although on/off minimizers also exist there. In Theorems 1 and 2 no on/off schedule is optimal and the conclusion survives small changes of every coefficient.

## 6. The second clause fails

Write $`A`$ for the feasible set, $`t_e`$ for the end of the last window, $`\Sigma=\sum_iD_i`$, and $`W_i`$ for the $`i`$-th window.

### 6.1 Theorem A+

**Theorem A+.** Let $`N\ge2`$, $`1\le m<N`$, $`D_{\max}>0`$, $`D_{\rm tot}=mD_{\max}`$, $`K>0`$, a window length $`\ell\in(0,1)`$, a time $`T>t_e`$, and nonnegative weights $`p=(p_1,p_2)`$, not both 0, be given. Then there is a nonempty open set of positive coefficients $`(r,\gamma,\alpha,\beta,n(0))`$, with $`n_1(0)+n_2(0)<K`$, for which every minimizer satisfies

```math
0<D_i<D_{\max}\ \text{ for all } i,\qquad \sum_iD_i<D_{\rm tot}.
```

At such a point every partial derivative of $`e`$ is 0. So case (ii) holds, with $`k=1`$ and $`l=N`$ in the notation of Theorem 2.7, no minimizer is on/off, and every minimizer is a critical point of $`e`$.

*Proof.* Exchanging the names of the two types exchanges their coefficients and weights. So we may assume $`p_2\ge p_1`$, and then $`p_2>0`$. We first set some coefficients to 0:

```math
r_1=\gamma_1=\gamma_2=\alpha_1=\beta_2=0 .
```

Take any $`\beta_1>0`$ and $`n_1(0)=\mu\in(0,K)`$. Put $`M_0=K-\mu`$, $`r_2=5K/(M_0(T-t_e))`$ and $`\alpha_2=\varepsilon\ge0`$. Without treatment $`n_1=\mu`$, and $`n_2`$ solves the logistic equation $`n_2'=(r_2/K)n_2(M_0-n_2)`$. Solve this equation backwards to choose $`n_2(0)\in(0,M_0)`$ such that $`n_2(t_e)=M_0/2`$ without treatment.

*Step 1. For $`\varepsilon=0`$, the zero schedule is the only minimizer.* Now treatment acts on type 1 only, and

```math
n_1'=-f_1n_1,\qquad n_2'=\frac{r_2}{K}\,n_2\,(K-n_1-n_2).
```

So $`n_1`$ never increases, $`n_1\le\mu`$, and $`n_1`$ is constant after $`t_e`$. Let $`D\ne0`$ and $`M=K-n_1(t_e)`$. Since $`n_1(t_e)=\mu\exp(-\beta_1\sum_iD_i^2)`$, we have $`M_0<M<K`$.

* Since $`n_1\le\mu`$, we have $`n_2'\ge(r_2/K)n_2(M_0-n_2)`$. Comparison of scalar equations gives $`n_2(t_e)\ge M_0/2`$.
* The free space $`y=K-n_1-n_2`$ is positive at time 0 and satisfies $`y'=f_1n_1-(r_2/K)n_2y\ge-(r_2/K)n_2y`$. So it stays positive, and $`n_2(t_e)<M`$.
* After $`t_e`$ the logistic equation $`n_2'=(r_2/K)n_2(M-n_2)`$ multiplies $`y/n_2`$ by $`e^{-r_2M(t-t_e)/K}`$. Hence $`y(T)=g(M,n_2(t_e))`$, where

```math
g(M,b)=\frac{Mw}{1+w},\qquad w=\Big(\frac Mb-1\Big)e^{-r_2M(T-t_e)/K}=\Big(\frac Mb-1\Big)e^{-5M/M_0}.
```

For fixed $`M`$, $`g`$ decreases as $`b`$ increases, so $`y(T)\le g(M,M_0/2)`$. For $`b=M_0/2`$ and $`M\ge M_0`$,

```math
\frac{d\ln w}{dM}=\frac1{M-b}-\frac5{M_0}\le\frac2{M_0}-\frac5{M_0}=-\frac3{M_0}.
```

At $`M=M_0`$ we have $`w=e^{-5}`$, so $`w\le e^{-5}`$ for all $`M\ge M_0`$, and

```math
\frac{d\ln g}{dM}=\frac1M+\frac1{1+w}\cdot\frac{d\ln w}{dM}\le\frac1{M_0}-\frac3{M_0(1+e^{-5})}<0 .
```

So $`y(T)\le g(M,M_0/2)<g(M_0,M_0/2)`$, and the last number is the value of $`y(T)`$ for the zero schedule. Finally $`n_1(T)=K-M`$ and $`n_2(T)=M-y(T)`$, so

```math
e=p_1K+(p_2-p_1)M-p_2\,y(T).
```

Compared with the zero schedule, $`M`$ is larger and $`y(T)`$ is strictly smaller. As $`p_2\ge p_1`$ and $`p_2>0`$, $`e`$ is strictly larger.

*Step 2. For small $`\varepsilon>0`$ all minimizers are close to 0.* The objective is jointly continuous in $`\varepsilon`$ and $`D`$, and $`A`$ is compact. If minimizers for some sequence $`\varepsilon\to0`$ stayed away from 0, a limit point would be a second minimizer for $`\varepsilon=0`$, against step 1. So we can fix $`\varepsilon>0`$ such that every minimizer has $`D_i<D_{\max}`$ for all $`i`$ and $`\Sigma<D_{\rm tot}`$.

*Step 3. They have $`D_i>0`$.* Let $`D\in A`$ have $`D_i=0`$ and $`\Sigma<D_{\rm tot}`$. Then $`D_i`$ can be increased a little within $`A`$. The population $`n_1`$ depends on $`D_i`$ only through $`D_i^2`$, so $`\partial_{D_i}n_1=0`$ at $`D_i=0`$. Hence $`v=\partial_{D_i}n_2`$ satisfies $`v(0)=0`$ and a linear equation

```math
v'=q(t)\,v-\frac{\varepsilon}{\ell}\,n_2\,\mathbf 1_{W_i}(t)
```

with a bounded function $`q`$. So $`v(T)<0`$, and $`\partial_{D_i}e=p_2v(T)<0`$. Such a $`D`$ is not a minimizer.

*Step 4. Positive coefficients.* The boundary $`\partial A`$ consists of the points of $`A`$ with some $`D_i=0`$, some $`D_i=D_{\max}`$, or $`\Sigma=D_{\rm tot}`$. It is compact and contains no minimizer. So the minimum of $`e`$ over $`\partial A`$ is strictly larger than the minimum over $`A`$. With $`N,m,D_{\max},\ell,T`$ fixed, $`e`$ is jointly continuous in the coefficients, the weights and $`D`$, including at coefficients equal to 0. By compactness of $`A`$ the strict inequality persists for all coefficients close enough to the ones chosen. Those among them that are all positive form a nonempty open set. For each of them every minimizer lies in the interior of $`A`$, where the gradient of $`e`$ vanishes. $`\square`$

**Remarks.**

* The theorem says that such coefficients exist for every choice of $`N`$, $`m`$, $`D_{\max}`$, $`K`$, $`\ell`$, $`T`$ and $`p`$. It does not say that all coefficients behave this way. Proposition B below excludes many.
* In the construction $`\alpha_1/\beta_1`$ is close to 0 and $`\alpha_2/\beta_2`$ is very large. The start need not be a steady state.
* The conclusion also persists for weights near $`p`$.
* The unused total matters. Because $`\Sigma<D_{\rm tot}`$, no multiplier for the total enters, and the full gradient is 0.
* In particular, for every $`N\ge2`$ and $`1\le m<N`$, and for every such $`p`$, there is an open set of positive coefficients with no on/off minimizer.
* The mechanism of step 1 is known as competitive release: removing type 1 makes room for type 2. See [PRIOR_WORK.md](PRIOR_WORK.md).

### 6.2 A certified example with weights (1,1)

Take $`N=2`$, $`D_{\max}=D_{\rm tot}=3`$, windows $`[0,\tfrac1{50}]`$ and $`[1,\tfrac{51}{50}]`$, $`T=31`$, $`K=1`$, $`p=(1,1)`$, and

```math
r=(.04,.34),\quad \gamma=(.0001,.01),\quad \alpha=(.003,.5),\quad \beta=(.3,.0005),\quad n(0)=\big(\tfrac{100}{101},\tfrac1{101}\big).
```

The start is the steady state of the untreated exchange, $`n_1(0)=1/(1+\gamma_1/\gamma_2)`$, as in the source. Interval arithmetic gives

```math
e(1.05,\,1.41)\le .8228776,\qquad e>.8350\ \text{ on all three edges of } A .
```

So every minimizer lies in the interior of $`A`$, leaves part of the total unused, and is a critical point of $`e`$.

*In floating point only:* the minimum is at about $`(1.03436,1.43355)`$ with $`e\approx.8228435`$, and the least value on the edges is about $`.8415`$, at $`D_1=0`$. We do not prove that the minimizer is unique.

Growth, exchange and $`\alpha`$ lie in the ranges of Table 1 of the source. The ratios $`\alpha_i/\beta_i`$ are $`.01`$ and $`1000`$, not the source's 3. Two windows with $`T=31`$ is not the source's schedule of 30 windows.

### 6.3 Lemma 2.5 at these minimizers

Lemma 2.5 of the source says that $`\partial n_1`$ and $`\partial n_2`$ are both at most 0 at a minimizer. Let both weights be positive. A vanishing gradient means

```math
p_1\,\partial_{D_i}n_1(T)+p_2\,\partial_{D_i}n_2(T)=0 .
```

In the setting of step 3, before the zero coefficients are changed, $`\partial_{D_i}n_1(T)=-2\beta_1D_in_1(T)<0`$ at every minimizer. By compactness this stays negative for nearby coefficients. Then $`\partial_{D_i}n_2(T)>0`$, so the conclusion of the lemma also fails at these minimizers. For the example in 6.2 floating point gives $`\partial n_1(T)=(-.23,-.33)`$ and $`\partial n_2(T)=(.23,.33)`$.

With weights exactly $`(0,1)`$ there is no such conflict. In the example of 6.5 the lemma's conclusion holds in floating point.

### 6.4 Theorem A: when T is the end of the last window

Theorem A+ needs some time after the last window. The next result does not, but it covers only weights near $`(0,1)`$.

**Theorem A.** Let $`N\ge2`$, $`1\le m<N`$, $`D_{\max}>0`$, $`D_{\rm tot}=mD_{\max}`$, $`K>0`$, $`\ell\in(0,1)`$ and $`T\ge t_e`$ be given. There is a nonempty open set of coefficients and weights $`(r,\gamma,\alpha,\beta,n(0),p)`$, all strictly positive, with $`n_1(0)+n_2(0)<K`$ and $`p_1/p_2`$ small, for which every minimizer satisfies $`0<D_i<D_{\max}`$ for all $`i`$ and $`\Sigma<D_{\rm tot}`$. The same holds with weights exactly $`(0,1)`$. In the construction the ratios $`\alpha_1/\beta_1`$ and $`\alpha_2/\beta_2`$ are very different.

*Proof.* Start with $`r_1=\gamma_1=\gamma_2=\alpha_1=\beta_2=0`$, weights $`(0,1)`$, and $`\beta_1`$, $`r_2`$, $`n_1(0)=\mu<K`$ and $`n_2(0)=\nu<K-\mu`$ positive. Put $`\alpha_2=\varepsilon>0`$. Then $`n_1=\mu\exp(-\int f_1)`$ does not depend on $`\nu`$, and

```math
\ln\frac{n_2(T)}{\nu}=r_2T-c\,\Phi(D)-\varepsilon\Sigma-R,\qquad c=\frac{r_2\mu}K,\quad \Phi(D)=\int_0^Te^{-\int_0^tf_1}dt,\quad 0\le R\le\frac{r_2}K\,\nu Te^{r_2T}.
```

Let $`F=-c\,\Phi-\varepsilon\Sigma`$.

* *Minimizers of $`F`$ tend to 0 as $`\varepsilon\to0`$.* The exponent $`\int_0^tf_1`$ is nonnegative, and for $`D\ne0`$ it is positive on a set of times of positive measure, even if only the last window is used and $`T=t_e`$. So $`\Phi`$ has its unique maximum over $`A`$ at 0. At a minimizer $`c(\Phi(0)-\Phi(D))\le\varepsilon\Sigma\le\varepsilon D_{\rm tot}`$, so $`D\to0`$ by compactness. For small $`\varepsilon`$ every minimizer has $`D_i<D_{\max}`$ and $`\Sigma<D_{\rm tot}`$.
* *They have $`D_i>0`$.* $`\Phi`$ depends on $`D_i`$ only through $`D_i^2`$, so $`\partial_{D_i}F=-\varepsilon<0`$ at $`D_i=0`$.

Fix such an $`\varepsilon`$. All minimizers of $`F`$ lie in the interior of $`A`$, so the minimum of $`F`$ over $`\partial A`$ is strictly larger than over $`A`$. As $`\nu\to0`$, $`R\to0`$ uniformly on $`A`$. Fix $`\nu`$ so small that the strict inequality also holds for $`\ln(n_2(T)/\nu)`$, and hence for $`e`$. Now argue as in step 4 above, changing the weights along with the coefficients. $`\square`$

### 6.5 Certified examples with weights at and near (0,1)

Take $`N=2`$, $`D_{\max}=D_{\rm tot}=3`$, windows $`[0,\tfrac1{50}]`$ and $`[1,\tfrac{51}{50}]`$, $`T=2`$, $`K=1`$, and

```math
r=(.04,.34),\quad \gamma=(.001,.1),\quad \alpha=(.003,.05),\quad \beta=(.11,.0003),\quad n(0)=\big(\tfrac{100}{101},\tfrac1{101}\big),
```

again a steady-state start. Interval arithmetic gives

| Weights | Point | $`e`$ at the point | $`e`$ on the edges |
|---|---|---|---|
| (0, 1) | (0.5, 1.154) | ≤ 0.0095861 | > 0.0096790 |
| (0.0001, 1) | (0.5, 1.154) | ≤ 0.0096696 | > 0.0097321 |
| (0.0002, 1) | (0.538, 1.363) | ≤ 0.0097484 | > 0.0097849 |

So in all three cases every minimizer is interior and critical. A separate program of the first referee, with another method, certifies the first row with the weaker bounds $`.0095877`$ and $`.0096679`$.

*In floating point only:* for weights $`(0,1)`$ the minimum is at about $`(.49945,1.15389)`$ with $`e\approx.00958608`$, the computed gradient there is below $`10^{-10}`$, and the Hessian is positive definite. Uniqueness is not proved. In a coarse scan with weights $`(.001,1)`$ the minimum was on the boundary.

The growth, exchange and $`\alpha`$ values lie in Table 1. The cap and the start rule are the source's. The source also uses weights $`(0,1)`$, but there it samples $`.1\le\alpha_1\le1`$ and $`20<\alpha_1/\alpha_2<100`$, while here $`\alpha_1=.003`$ and $`\alpha_1/\alpha_2=.06`$. The ratios $`\alpha_i/\beta_i`$ are about $`.027`$ and $`167`$, not 3. Two windows with $`T=2`$ is not the source's schedule of 30 windows.

**Ratio 3 for both types.** Take $`N=2`$, $`D_{\max}=D_{\rm tot}=3`$, the same windows, $`T=31`$, $`K=1`$, $`p=(0,1)`$, and

```math
r=(.15,.34),\quad \gamma=(.0004,.012),\quad \alpha=(.3,.99),\quad \beta=(.1,.33),\quad n(0)=\big(\tfrac{30}{31},\tfrac1{31}\big).
```

The start is the steady state, and all rates lie in the ranges of Table 1. Interval arithmetic gives $`e(1.274,1.417)\le.0216200`$ and $`e>.0217500`$ on all three edges. So every minimizer is interior and critical. In floating point the minimum is at about $`(1.27393,1.41744)`$ with $`e\approx.02161996`$, and the least value on the edges is about $`.0218492`$. A referee's separate interval program, with another method, gives $`.0216208`$ and $`.0217000`$. Here $`\alpha_1/\alpha_2\approx.30`$, outside the source's range $`20`$ to $`100`$ for these weights.

With weights $`(1,1)`$ that program certifies one more case with ratio 3 for both types: $`r=(.77,.058)`$, $`\gamma=(.00001,.000017)`$, $`\alpha=(4.5,.03)`$, $`T=31`$ and the steady-state start. It gives $`e(1.223,1.154)\le.8958066`$ and $`e>.8990`$ on the edges. These rates are outside Table 1. A floating-point search inside Table 1 found no such case for weights $`(1,1)`$.

### 6.6 How the interval program works

[`edge_enclosure.cpp`](audit-opus-2/edge_enclosure.cpp) uses the variables $`\ln n_1`$ and $`\ln n_2`$. It steps through each window and each gap with a Taylor polynomial of order 10. The remainder is bounded over a box that is first checked to contain the solution. Every operation is rounded outward, and the exponential function is the program's own. Each edge of the triangle $`A`$ is cut into cells. On a cell the program encloses the value at the midpoint and the derivative along the edge over the whole cell. This bounds $`e`$ from below on the cell. The result is rigorous if the program and the compiler are correct. It needs IEEE double precision with rounding to nearest, compiled without fast-math and with `-ffp-contract=off`.

One more AI session read this program line by line and found no error. Another session reproduced the values of the example in 6.2 with its own program, in floating point.

### 6.7 What this does and does not say about Remark 2.8

Both clauses fail, read as statements about the model of section 2 of the source for all coefficients. That section assumes $`0\le D_i\le D_{\max}`$, $`\Sigma\le D_{\rm tot}<ND_{\max}`$ and, in Theorem 2.7, that $`D_{\rm tot}/D_{\max}`$ is a natural number. It has no assumption on $`\alpha_i/\beta_i`$. The value 3 for both types is fixed in section 3 for the simulations. Theorem 1 refutes the first clause with this value. The last examples in section 6.5 refute the second clause with this value too, for two windows. **The second clause for the source's schedule of 30 windows with ratio 3 is not refuted here.** For weights (1, 0) and (0, 1) and some coefficients far outside the source's ranges it is refuted by Theorem 3 of [dose-splitting-criterion](../dose-splitting-criterion/proof.md).

At the minimizers of this section some other statements of the source fail too: Remark 2.6, that a minimizer lies on the boundary of $`A`$, and the strict negativity of the first derivatives used in the proof of Theorem 2.7. The displayed conclusions of Theorem 2.7 remain true there. They can fail at other minimizers. Take $`N=2`$, $`D_{\max}=D_{\rm tot}=3`$, windows of $`\tfrac1{50}`$ day, $`T=31`$, $`K=1`$, $`p=(1,1)`$, $`r=(.06,.26)`$, $`\gamma=(.0001,.006)`$, $`\alpha=(.9,.003)`$, $`\beta=\alpha/3`$ and the steady-state start. In floating point the minimizer is $`(0,.8972)`$, with derivatives $`(.0135,0)`$. The gap after the first derivative is strict, but the minimizer is not on/off.

## 7. What is true

### 7.1 Proposition B: a condition for the second clause

**Proposition B.** Let $`r_i>0`$, $`\gamma_i>0`$, $`\alpha_i>0`$, $`\beta_i\ge0`$, $`r_1`$ and $`r_2\le\gamma_1+\gamma_2`$, $`n_i(0)>0`$ with $`n_1(0)+n_2(0)\le K`$, and $`n_i(0)\le\gamma_jK/r_i`$, where $`j`$ is the other type. Let $`T`$ be at or after the end of the last window. Then $`\partial_{D_h}n_i(T)<0`$ for both types and all $`h`$, at every feasible point. For nonzero nonnegative weights, no minimizer is a critical point.

*Proof.* At $`n_i=c=\gamma_jK/r_i`$ the terms with $`n_j`$ in the equation for $`n_i`$ cancel, and $`n_i'=n_i(r_i-\gamma_i-\gamma_j-f_i)\le0`$. So $`u=n_i-c`$ satisfies $`u'=B(t)u+b(t)`$ with $`B`$ bounded and $`b\le0`$, and $`u\le0`$ persists. Therefore $`n_i\le\gamma_jK/r_i`$ for all time, and the off-diagonal entries $`\gamma_j-r_in_i/K`$ of the linearized equation are nonnegative. Its evolution operator is entrywise nonnegative with positive diagonal, as in 1.3. The integrand $`n_i(t)(\alpha_i+4\beta_ia_hs)`$ in 1.4 is positive because $`\alpha_i>0`$. So the derivatives are strictly negative. $`\square`$

For the source's steady-state start, $`n_i(0)=\gamma_jK/(\gamma_1+\gamma_2)`$. The condition is then just $`r_1,r_2\le\gamma_1+\gamma_2`$. If $`r_i>\gamma_1+\gamma_2`$, the corresponding entry is negative already at time 0.

This is a sufficient condition under which the source's own conclusion holds. Lemma 2.5 states the inequality $`\le0`$, and the proof of Theorem 2.7 uses $`<0`$, in both cases without a condition on the rates. No condition on the ratios $`\alpha_i/\beta_i`$ is needed here.

### 7.2 Proposition C: a split is forced

**Proposition C.** Let $`N=2`$, $`m=1`$, $`\gamma_1=\gamma_2>0`$, $`\alpha_i>0`$, $`\alpha_1\ne\alpha_2`$, $`n(0)=(s,s)`$ with $`0<2s\le K`$, weights $`(1,1)`$, $`T`$ at or after the end of the second window, and $`D_{\max}=D_{\rm tot}=D>0`$. If $`r_1,r_2,\beta_1,\beta_2`$ are positive and small enough, depending on the rest, every minimizer is in case (ii) and is not on/off. Such a minimizer uses the full total and is not a critical point.

*Proof.* Let $`r=\beta=0`$ first. Then the start is stationary without treatment, and after the last window the total is constant. The path formula of 3.1 and time reversal give, with the measure $`\mu`$ of 3.1 for the rate $`\gamma_1`$ and the time between the start of the first and the end of the second window,

```math
e(D,0)=e(0,D),\qquad e(D,0)-e(\tfrac D2,\tfrac D2)=\frac s2\int\big(e^{-DA/2}-e^{-DB/2}\big)^2d\mu>0 .
```

Here $`A`$ and $`B`$ are the averages of the path's $`\alpha`$ over the two windows. They differ on a set of paths of positive mass, for example when the only switch is in the gap. The zero schedule is worse than any other. So the equal split beats all three on/off points. This is a strict inequality between finitely many values, so it persists for small $`r`$ and $`\beta`$. For small $`r`$ the condition of 1.3 holds too, and 1.4 and 1.5 give the claim. $`\square`$

### 7.3 Proposition D: on/off is forced

**Proposition D.** Let $`N>m\ge1`$, $`\alpha_1=\alpha_2=\alpha>0`$ and $`\beta_1=\beta_2=\beta>0`$, let $`\gamma`$ and $`n(0)`$ be positive with $`n_1(0)+n_2(0)\le K`$, and let the weights be nonnegative and not both 0. If $`r_1`$ and $`r_2`$ are positive and small enough, every minimizer is on/off with exactly $`m`$ amounts at the cap. This persists for nearby $`\alpha_i`$ and $`\beta_i`$.

*Proof.* At $`r=0`$ both types are lost at the same rate, so $`e=C\exp(-\alpha\Sigma-\beta\sum_iD_i^2)`$ with $`C>0`$. The function $`\alpha\Sigma+\beta\sum_iD_i^2`$ is strictly convex, so its maximum over $`A`$ is attained only at extreme points of $`A`$. These are the on/off points, because $`D_{\rm tot}/D_{\max}`$ is an integer. Since $`\alpha>0`$, exactly $`m`$ amounts are at the cap. At these points the derivatives are $`-(\alpha+2\beta D_{\max})e`$ at the cap and $`-\alpha e`$ at 0, which is a strict gap. For nearby coefficients every minimizer is close to one of these points, by compactness. The derivatives stay negative and the gap stays strict there, so 1.5 applies. $`\square`$

There is no conflict with Proposition C. Here $`\beta`$ is fixed first, and then $`\alpha_1-\alpha_2`$ is small. There it is the other way round.

## 8. Why unequal ratios help

This is an argument in a limit, not a theorem for the full model. Take $`\gamma=0`$, $`r_1=0`$, weights $`(0,1)`$, very short windows and very few cells of type 2. In one amount $`x=D_i`$, the derivative of $`\ln n_2(T)`$ is then

```math
-(\alpha_2+2\beta_2x)+c'e^{-L_1(x)}(\alpha_1+2\beta_1x),\qquad c'\ge0 .
```

If $`\alpha_1/\beta_1\ge\alpha_2/\beta_2`$, then $`(\alpha_1+2\beta_1x)/(\alpha_2+2\beta_2x)`$ does not increase in $`x`$, and $`e^{-L_1(x)}`$ strictly decreases. So the sign can change only once, from + to −, and an interior minimum in $`x`$ is impossible. In particular, equal ratios give no interior minimum in this limit. Any $`\alpha_1/\beta_1<\alpha_2/\beta_2`$ is allowed by this argument, so the ratios need not be far apart. Outside the limit equal ratios do not exclude an interior minimum: section 6.5 has an example with ratio 3 for both types.

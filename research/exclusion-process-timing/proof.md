# Proofs

> **Checking status (24 December 2026): AI-generated, read by one AI referee, no human review.** Sections 0 to 7 were written by an AI agent (Claude) and read by one fresh AI referee (Claude), who found no wrong step and asked for corrections of wording and of tests. These are in. Sections 8 and 9 were written by that referee and checked by one other AI session. Changes made while this page was built, which no referee has read, are marked "(added on this page)". Nothing here is proved in Lean.

Programs named below are in [checks/](checks/). The question, the results in plain words and the credits are in [README.md](README.md); the sources are in [PRIOR_WORK.md](PRIOR_WORK.md).

**Contents.** [0 Tools](#0-tools) · [1 A gain with three sites](#1-an-explicit-gain-with-three-sites) · [2 Every length from three on](#2-every-length-from-three-on) · [3 One and two sites](#3-no-gain-with-one-or-two-sites) · [4 Entry only or exit only](#4-entry-only-or-exit-only-no-gain-for-any-length) · [5 Upper bounds](#5-how-large-can-the-gain-be) · [6 Fast modulation](#6-fast-modulation) · [7 Small smooth modulation](#7-small-smooth-modulation) · [8 Entry and exit in every line](#8-additions-by-the-referee-entry-and-exit-in-every-line) · [9 Time reversal](#9-additions-by-the-referee-reversing-the-schedule)

**Setting.** Sites $`1..L`$, at most one particle per site. Bond 0 is the entry (rate $`a_0(t)`$, if site 1 is empty), bond $`i`$ is the hop $`i\to i+1`$ (rate $`a_i(t)`$, if $`i`$ is full and $`i+1`$ empty), bond $`L`$ is the exit (rate $`a_L(t)`$). Rates are positive, bounded, measurable and jointly $`T`$-periodic. $`J_{\mathrm{per}}`$ is the long-run mean number of particles passed per unit time; $`J_{\mathrm{av}}`$ is the current when each rate is replaced by its mean. The gain is $`J_{\mathrm{per}}/J_{\mathrm{av}}-1`$. $`M_k`$ is the integral of $`a_k`$ over one period. The law obeys $`x'=A(t)x`$ with $`A=\sum_k a_kQ_k`$. $`J_L(r)`$ is the steady current at constant rates $`r`$. $`N_k(t)`$ counts the hops on bond $`k`$.

| | Statement |
|---|---|
| Theorem 1 | an explicit rational example with a gain at $`L=3`$ (small: 0.04 %) |
| Theorem 2 | one protocol (added rates a constant that does not depend on $`L`$) has a gain above 0.038 % for all $`L\ge3`$; also with smooth rates |
| Theorem 3 | $`L=1,2`$: never a gain |
| Theorem 4 | only the entry rate (or only the exit rate) varies: never a gain, for every $`L`$ |
| Example 4a | entry and exit both vary: a gain at $`L=3`$ (small: 0.013 %) |
| Theorem 5 | $`J_{\mathrm{per}}/J_{\mathrm{av}}\le 4/3`$ at $`L=3`$, and $`\lt 2(2L+1)/(L+2)\lt 4`$ for every $`L`$ |
| Theorem 6 | fast modulation: the first-order term in the period is zero for every $`L`$ |
| Proposition 7 | a small sinusoidal modulation gives a very small gain at $`L=3`$ (exact second-order coefficient) |
| Theorem 8 | bonds 0 and 3 both vary: a gain for every $`L\ge3`$ (for $`L=3`$ these are entry and exit) |
| Theorem 9 | reversing the schedule in time does not change the current |

## 0. Tools

Drive bond $`k`$ by a Poisson clock of rate $`a_k(t)`$; at a ring the hop happens if it is allowed. In counts (chain started empty): bond $`k`$ may hop if and only if $`N_{k-1}-N_k=1`$ (no condition if $`k=0`$) and $`N_k-N_{k+1}=0`$ (no condition if $`k=L`$).

**(T1) Dropping sites.** Take consecutive bonds $`i..j`$ and run them as a chain of their own (reservoir always full on the left, always empty on the right) with the same clocks and the same initial sites. Then $`N'_k\ge N_k`$ for $`i\le k\le j`$. Proof: induct over rings. If $`N'_k=N_k`$ and the big chain hops on $`k`$, then $`N'_{k-1}\ge N_{k-1}`$ and $`N'_{k+1}\ge N_{k+1}`$, so the small chain can hop too. Hence $`J_{\mathrm{per}}(L)`$ is at most $`J_{\mathrm{per}}`$ of any consecutive sub-chain, and likewise for $`J_{\mathrm{av}}`$.

**(T2) Monotone.** The same argument with thinned clocks: raising rates does not lower counts.

**(T3) Lipschitz, uniform in $`L`$.** One extra ring on one bond changes every count by 0 or $`+1`$. Lower bound: T2. Upper bound $`N'\le N+1`$: just after the extra ring it holds. Later, if $`N'_k=N_k+1`$ and $`N'`$ hops on $`k`$, then $`N_{k-1}\ge N'_{k-1}-1`$ and $`N_{k+1}\ge N'_{k+1}-1`$, so $`N`$ hops too. For two rate functions, start from $`\min(a_k,b_k)`$ and add the missing rings of each. Hence for every $`L`$

```math
\lvert J_{\mathrm{per}}(a)-J_{\mathrm{per}}(b)\rvert\le\frac1T\sum_k\int_0^T\lvert a_k-b_k\rvert\,dt .
```

**(T4) Two-site current.** $`J_2(a,b,d)=1/\bigl(1/a+1/b+1/d-1/(a+d)\bigr)`$ (direct solution, checked in `ceil3.py`).

T1 to T3 are the well-known attractive coupling of exclusion processes. We use it as a tool.

## 1. An explicit gain with three sites

**Theorem 1.** $`L=3`$, period $`2/5`$, two phases of length $`1/5`$ with rates $`(a_0,a_1,a_2,a_3)`$

```math
A=(19/20,\ 15,\ 1/20,\ 1),\qquad B=(1/20,\ 15,\ 19/20,\ 1).
```

The averages are $`(1/2,15,1/2,1)`$, $`J_{\mathrm{av}}=645/2278=0.28314310\ldots`$ and $`J_{\mathrm{per}}=0.28325625383722862\ldots`$, so $`J_{\mathrm{per}}-J_{\mathrm{av}}\gt1.13\cdot10^{-4}`$ and the gain is $`\gt3.99\cdot10^{-4}`$.

(Scaled by 20: integer rates $`(19,300,1,20)`$ and $`(1,300,19,20)`$, phases of length $`1/100`$. Only the entry and the hop $`2\to3`$ vary.)

*Proof: two programs, different methods.*

`cert_L3.py`: rational arithmetic with every rounding directed. $`e^{Gt}`$ and its time integral are bounded below entrywise by uniformisation (all terms are $`\ge0`$). A rational vector $`p`$ solves the period map up to a residual; Dobrushin's coefficient turns it into $`\lVert p-\pi\rVert_1\lt10^{-40}`$. With $`P^8`$ having overlap $`\kappa\ge0.568`$, any error is bounded by 14.08 times the source per period. The current is counted at the entry.

`cert2_L3.py`: interval arithmetic, Taylor series with scaling and squaring, current counted at the exit, no fixed point. With $`c_j`$ the expected exits per period from state $`j`$ and $`P`$ the period matrix, any row $`h`$ with $`c_j+(hP)_j-h_j\ge C`$ for all $`j`$ gives current per period $`\ge C`$ (average over the periodic law). It uses a rational $`h`$. It gives $`J_{\mathrm{per}}`$ to 20 digits, and recomputes $`J_{\mathrm{av}}`$. ∎

(Added on this page: `nonneg_bounds.py` encloses $`J_{\mathrm{per}}`$ once more in whole-number arithmetic, and `three_site_example.py` follows the rate equations in floating point and counts the moves on all four bonds.)

## 2. Every length from three on

**Theorem 2.** For $`L\ge4`$ let $`a_0..a_3`$ be as in Theorem 1 and $`a_4=\dots=a_L=10^6`$. Then for every $`L\ge3`$, $`J_{\mathrm{per}}-J_{\mathrm{av}}\gt1.1\cdot10^{-4}`$ and the gain is $`\gt3.8\cdot10^{-4}`$. The rates of bonds 0 to 3 are the same for all $`L`$, and the added rate does not depend on $`L`$.

*Proof.* Put $`\Lambda=10^6`$.

(i) *Site 4 is almost always empty.* Sites $`4..L`$ form an exclusion process with entry rate $`a_3\,1\{\text{site 3 full}\}\le1`$, inner rates $`\Lambda`$ and exit rate $`\Lambda`$. In the standard attractive coupling it stays below the chain with entry rate 1, inner rates $`\Lambda`$ and exit rate $`\Lambda-1`$. That chain has the Bernoulli product law of density $`\rho=1/\Lambda`$ as stationary law (entry $`\Lambda\rho`$, exit $`\Lambda(1-\rho)`$). So $`P(\text{site 4 full})\le1/\Lambda`$ in the periodic regime, for every $`L`$.

(ii) *Sites 1 to 3.* Their law $`y`$ satisfies $`y'=A(t)y+s(t)`$, where $`s`$ only corrects exits blocked by site 4: the entries of $`s`$ sum to 0 and $`\lVert s\rVert_1\le2a_3P(\text{site 4 full})\le2/\Lambda`$. The three-site periodic law $`x`$ solves the same equation with $`s=0`$. For $`e=y-x`$, over $`n=8`$ periods $`\lVert e\rVert_1`$ shrinks by the factor $`1-\kappa`$ and gains at most $`nT\cdot2/\Lambda`$. So $`\lVert e\rVert_1\le nT(2/\Lambda)/\kappa`$ at period starts, and at all times $`\lVert e\rVert_1\le(n/\kappa+1)\,T\cdot2/\Lambda`$.

(iii) The current is the mean of $`a_0P(\text{site 1 empty})`$, so $`J_{\mathrm{per}}(L)\ge J_{\mathrm{per}}(3)-\tfrac12\cdot\tfrac12\sup\lVert e\rVert_1\ge J_{\mathrm{per}}(3)-3.02\cdot10^{-6}`$ (`cert_L3.py`).

(iv) By (T1), $`J_{\mathrm{av}}(L)\le J_{\mathrm{av}}(3)`$. Together: $`J_{\mathrm{per}}(L)-J_{\mathrm{av}}(L)\gt1.131\cdot10^{-4}-3.1\cdot10^{-6}\ge1.1\cdot10^{-4}`$; divide by $`J_{\mathrm{av}}(L)\le645/2278`$. ∎

*Smooth rates.* Take smooth positive periodic $`a_0,a_2`$ with the same means and total $`L^1`$ distance per period at most $`\delta T`$ from the step functions. By (T3), $`J_{\mathrm{per}}`$ moves by at most $`\delta`$ for every $`L`$ at once, and $`J_{\mathrm{av}}`$ does not move. With $`\delta=10^{-5}`$ the difference $`J_{\mathrm{per}}-J_{\mathrm{av}}`$ stays above $`1.0\cdot10^{-4}`$ for all $`L\ge3`$.

## 3. No gain with one or two sites

**Theorem 3.** For $`L=1,2`$ and all periodic rates, $`J_{\mathrm{per}}\le J_{\mathrm{av}}`$.

*One site.* This case is known (see [PRIOR_WORK.md](PRIOR_WORK.md)): it is the one-site ribosome flow model, covered by the theorem of Massas and Margaliot. A short proof: $`x=P(\text{full})`$, $`x'=a(1-x)-dx`$, $`F=\int a(1-x)=\int dx`$ per period. Since $`\int xx'=0`$ and $`\int x'=0`$, $`\int a(1-x)^2+\int d\,x^2=F`$. By Cauchy–Schwarz the left side is $`\ge F^2/M_a+F^2/M_d`$, so $`F\le1/(1/M_a+1/M_d)`$.

*Two sites.* Rates $`a`$ (entry), $`b`$ (middle), $`d`$ (exit).

**Step 1: reduction.** After a middle hop the state is (empty, full). The middle hop is possible again exactly when at least one $`a`$-ring and one $`d`$-ring have occurred since. Let $`f=b\cdot P(\text{site 1 full, site 2 empty})`$ be the flux density, $`F`$ its integral over a period, and $`A(s,t)`$, $`D(s,t)`$ the integrals of $`a`$, $`d`$ over $`(s,t)`$. Then

```math
1-P(\text{full, empty})(t)=g(t)=\int_{s\lt t}f(s)K(s,t)\,ds,\qquad K=1-(1-e^{-A})(1-e^{-D})=e^{-A}+e^{-D}-e^{-A-D}.
```

So $`M_b=\int f/(1-g)\ge F/(1-E/F)`$ with $`E=\int_{\text{period}}f\,g`$, by Jensen with weight $`f/F`$. *Claim:* $`E\ge F^2\tau`$ with $`\tau=1/M_a+1/M_d-1/(M_a+M_d)`$. Then $`1/M_b\le1/F-\tau`$, that is $`F\le1/(1/M_b+\tau)`$, which is $`J_{\mathrm{per}}\le J_{\mathrm{av}}`$ by (T4).

**Step 2: finitely many atoms, and a minimiser.** $`E`$ is half the integral of $`f(s)f(t)K`$ over $`s`$ in one period and all $`t`$, a continuous kernel, so it is enough to treat $`f=N`$ atoms $`\varphi_i\ge0`$, with $`a`$-mass $`u_i`$ and $`d`$-mass $`w_i`$ between atom $`i`$ and atom $`i+1`$ (cyclic), $`\sum u_i=M_a`$, $`\sum w_i=M_d`$; an atom interacts with itself with weight $`\varphi_i^2/2`$. Fix $`N`$, let $`R=E/(F^2\tau)`$, and suppose $`\inf R\lt1`$. Along a minimising sequence:

* *$`\tau`$ is bounded above.* For each pair, summing $`e^{-A}`$ over the lifts gives at least $`1/\sinh(M_a/2)`$ (convexity). So $`E/F^2\ge\frac{1}{2\sinh(M_a/2)}+\frac{1}{2\sinh(M_d/2)}-\frac12\coth\frac{M_a+M_d}{2}\ge\tau-\frac32`$, from $`1/\sinh y\ge1/y-1`$ and $`\coth y\le1/y+1`$. So $`R\ge1-3/(2\tau)`$.
* *$`\tau`$ is bounded below.* $`E\ge\sum\varphi_i^2/2\ge F^2/(2N)`$, so $`R\lt1`$ forces $`\tau\gt1/(2N)`$.
* With $`m=\min(M_a,M_d)`$, $`1/m\le\tau\le3/(2m)`$, so $`m`$ stays in a compact subset of $`(0,\infty)`$.
* *The larger mass stays bounded.* Say $`M_d\to\infty`$. $`K\ge e^{-A}`$, and with $`U(t)=\int_{s\lt t}f e^{-A}`$: $`U'=-aU+f`$, $`\int aU=F`$, so $`E\ge\int fU=\int aU^2\ge F^2/M_a`$, while $`\tau-1/M_a\to0`$. So $`\liminf R\ge1`$, a contradiction. The same for $`M_a`$.

$`R`$ does not change when $`\varphi`$ is scaled, so with $`F=1`$ the sequence stays in a compact set where $`R`$ is continuous. A minimiser exists, with $`R\lt1`$. Delete atoms with $`\varphi_i=0`$ (merge gaps); it is still a minimiser.

**Step 3: conditions at the minimiser.** At a position $`p`$ let $`u,\tilde u`$ be the sums of $`\varphi e^{-A}`$ over all atoms (all lifts) before and after $`p`$; $`v,\tilde v`$ the same with $`e^{-D}`$; $`w,\tilde w`$ with $`e^{-A-D}`$. At an atom, half of its own mass is counted on each side. Since $`R`$ is homogeneous of degree 0 in $`\varphi`$, the only constraints are $`\varphi_i,u_i,w_i\ge0`$. Put

```math
\mu_f=\frac{2E}{F}=2RF\tau,\qquad \mu_a=RF^2\Bigl(\frac1{M_a^2}-\frac1{(M_a+M_d)^2}\Bigr),\qquad \mu_d=RF^2\Bigl(\frac1{M_d^2}-\frac1{(M_a+M_d)^2}\Bigr).
```

Then

* (a) at every atom: $`(u+\tilde u)+(v+\tilde v)-(w+\tilde w)=\mu_f`$;
* (b) in every gap: $`\sigma_A:=u\tilde u-w\tilde w\le\mu_a`$, with equality if $`u_i\gt0`$;
* (c) in every gap: $`\sigma_D:=v\tilde v-w\tilde w\le\mu_d`$, with equality if $`w_i\gt0`$.

($`dE/du_i=-\sigma_A`$, because $`a`$-mass in gap $`i`$ lengthens exactly the pairs that straddle it. $`\sigma_A,\sigma_D`$ are constant inside a gap.)

*$`\sigma_A=\mu_a`$ everywhere.* Let $`X=(\tilde u-u)-(\tilde w-w)`$. It does not change across an atom. Across an atom, $`\sigma_A`$ jumps by $`\varphi X`$. If only $`d`$-mass passes, $`u,\tilde u`$ are fixed and $`X`$ changes at rate $`-(w+\tilde w)\le0`$. Take a gap with $`u_i\gt0`$ and the next such gap (cyclically, possibly the same one). Between them there are only $`d`$-masses and atoms; $`\sigma_A`$ equals its maximum $`\mu_a`$ at both ends and is $`\le\mu_a`$ between. So the first jump is $`\le0`$, thus $`X\le0`$ at the first atom, $`X`$ does not increase, all jumps are $`\le0`$, and they sum to 0. So $`X=0`$ at every atom. Then $`\sigma_A=\mu_a`$ in every gap and also at the atoms (the midpoint value exceeds the value before by $`\varphi X/2=0`$). In the same way $`Y=(\tilde v-v)-(\tilde w-w)=0`$ and $`\sigma_D=\mu_d`$ at every atom.

**Step 4: algebra.** At an atom let $`S=w+\tilde w`$, $`x=u-w=\tilde u-\tilde w\ge0`$, $`y=v-w=\tilde v-\tilde w\ge0`$. Then $`x^2+xS=\mu_a`$, $`y^2+yS=\mu_d`$, $`S+2x+2y=\mu_f`$, so

```math
\mu_f=\sqrt{S^2+4\mu_a}+\sqrt{S^2+4\mu_d}-S .
```

Let $`\theta=M_a/(M_a+M_d)`$, $`\theta'=1-\theta`$, $`c=2\sqrt R\,F/(M_a+M_d)`$. Then $`4\mu_a=c^2(1/\theta^2-1)`$, $`4\mu_d=c^2(1/\theta'^2-1)`$, and $`F\tau=\frac{F}{M_a+M_d}(1/\theta+1/\theta'-1)`$. By Cauchy–Schwarz with the unit vector $`(\theta,\sqrt{1-\theta^2})`$,

```math
\sqrt{S^2+c^2(1/\theta^2-1)}\ \ge\ \theta S+c\,\frac{1-\theta^2}{\theta},
```

and the same for $`\theta'`$. Adding, $`S`$ cancels: $`2RF\tau=\mu_f\ge c(1/\theta+1/\theta'-1)=2\sqrt R\,F\tau`$. So $`R\ge1`$, a contradiction. ∎

(`check_L2.py` tests the claim on random words, the derivatives in (a) to (c) by finite differences, the algebra, and the formula for $`g`$ from a direct run of the four-state chain. These are checks, not part of the proof.)

## 4. Entry only or exit only: no gain, for any length

**Theorem 4.** Let $`a_1..a_L`$ be constant and $`a_0(t)`$ any periodic rate. Then $`J_{\mathrm{per}}\le J_{\mathrm{av}}`$ for every $`L`$. The same holds if only $`a_L`$ varies. More generally, for any fixed periodic $`a_1..a_L`$, $`J_{\mathrm{per}}`$ is a concave functional of $`a_0(\cdot)`$.

*Known parts.* The case $`L=1`$ is known. The step "matroid rank function, so concave expectation in the Poisson rates" is due to Dughmi, Roughgarden and Yan ([arXiv 1103.0040](https://arxiv.org/abs/1103.0040), Claims 4.5 and 4.6). For $`L\ge2`$, we have not found this for lines with blocking.

*Proof.* Fix the rings of bonds $`1..L`$ on $`[0,t]`$, start empty, and let $`F(X)`$ be the number of entries when the entry rings are the finite set $`X`$.

*$`F(X)`$ is a maximum number of edge-disjoint paths.* Draw a time line for each site. Each ring of bond $`k`$ ($`1\le k\lt L`$) is a unit edge from line $`k`$ to line $`k+1`$, each exit ring a unit edge from line $`L`$ to a sink, each line has capacity 1 and ends in the sink at time $`t`$, and each entry ring in $`X`$ is a unit source edge into line 1. The process is such a path system. Conversely, let $`N'_k(s)`$ count the paths of any system that have crossed bond $`k`$ by time $`s`$. Then $`N'_k\le N_k`$ by induction over rings: if $`N'_k=N_k`$ and a path crosses $`k`$, then $`N'_{k-1}\ge N'_k+1`$ and $`N'_{k+1}\ge N'_k`$ before the crossing, so $`N_{k-1}\ge N_k+1`$ and $`N_{k+1}\ge N_k`$, and the process hops too.

*So $`F`$ is a matroid rank function.* The sets of sources that can be linked to sinks by disjoint paths are the independent sets of a matroid (a gammoid; standard, going back to Perfect and Mason), and $`F`$ is its rank. (Added on this page: the usual statement is about vertex-disjoint paths. Edge-disjoint paths become vertex-disjoint ones if each edge is replaced by a vertex, that is, in the line graph.) For a finite set $`Z`$ of rings contract $`Z`$. For $`x,y`$ not in $`Z`$,

```math
D_xD_yF(Z)=F(Z+x+y)-F(Z+x)-F(Z+y)+F(Z)
```

equals $`-1`$ if $`x,y`$ are parallel non-loops of the contraction, and 0 otherwise. Being parallel is an equivalence relation on the non-loops. This is the matroid property, and the next step needs it: submodularity alone, that is $`D_xD_yF\le0`$, would not be enough for a direction $`v`$ of mixed sign. (This is Claim 4.5 of Dughmi, Roughgarden and Yan.)

*Concavity.* Let $`X`$ be Poisson with intensity $`a_0`$ and let $`v`$ be a bounded direction. The second derivative of $`E\,F`$ along $`v`$ is

```math
E\iint v(x)v(y)\,D_xD_yF(X)\,dx\,dy=-E\sum_{\text{classes }C}\Bigl(\int_C v\Bigr)^2\le0 .
```

(For fixed clocks there are finitely many classes, each a finite union of intervals, because $`F`$ depends only on the order of the rings. Claim 4.6 of Dughmi, Roughgarden and Yan is the same step for finitely many independent elements.) Average over the other clocks, divide by $`t`$, let $`t\to\infty`$: $`J_{\mathrm{per}}`$ is concave in $`a_0(\cdot)`$.

With $`a_1..a_L`$ constant, $`J_{\mathrm{per}}`$ is unchanged when $`a_0`$ is shifted in time. The mean over all shifts is the constant mean rate. Concavity and continuity (T3) give $`J_{\mathrm{per}}(a_0)\le J_{\mathrm{per}}(\text{mean})=J_{\mathrm{av}}`$. For the exit, exchange particles and holes and reverse the chain. ∎

*Remarks.* With Theorem 1 this is sharp in one sense: varying only the entry and one inner bond can give a gain, and so can varying only the entry and the exit (Example 4a). For an inner bond $`F`$ is a matroid *intersection* number and the pathwise statement is false (`check_entry.py` finds failures), so this proof does not cover it. The same program tests the equivalence relation, compares the path count with a max-flow solver, and tests concavity from the master equation.

**Example 4a (entry and exit together).** $`L=3`$, two phases of length $`3/50`$, rates

```math
(1/10,\ 10^4,\ 56,\ 5/2),\qquad(19/10,\ 10^4,\ 56,\ 1).
```

Only the entry and the exit vary. The averages are $`(1,10^4,56,7/4)`$, and

```math
J_{\mathrm{av}}=\frac{14924579530000}{16480923046703}=0.905566969\ldots,\qquad J_{\mathrm{per}}=0.905684316963818\ldots
```

The gain is $`1.2958\ldots\cdot10^{-4}`$. The example was found by the referee. The enclosure of $`J_{\mathrm{per}}`$ on this page is a separate one (`certify_entry_exit.py` with `nonneg_bounds.py`). It works like this. All numbers are whole numbers divided by $`2^{224}`$, nonnegative, and rounded down, so every matrix is a true lower bound. Two counters run along: $`a_0`$ times the time with site 1 empty (this is the expected number of entries) and $`a_0`$ times the time with site 1 full. Their sum is the integral of $`a_0`$, which is known exactly, so a lower bound for the second gives an upper bound for the first. With $`c_j`$ the expected entries per period from state $`j`$, $`P`$ the period matrix and $`h`$ any row, the current per period lies between the least and the largest of the numbers $`c_j+(hP)_j-h_j`$, as in section 1. Taking $`h\ge0`$ for the lower and $`h\le0`$ for the upper bound, lower bounds for $`P`$ are enough. The two bounds differ by less than $`10^{-40}`$. The same program certifies a second example: phases $`7/100`$ and $`3/100`$, rates $`(1/1000,10^4,70,5/2)`$ and $`(4,10^4,70,1/100)`$, gain $`2.9269\ldots\cdot10^{-4}`$.

## 5. How large can the gain be

**Theorem 5.**

* (i) For $`L\ge2`$, $`J_{\mathrm{per}}`$ is at most the minimum of $`J_2(\text{means of the triple})`$ over consecutive triples of bonds.
* (ii) $`J_{\mathrm{per}}/J_{\mathrm{av}}\lt2(2L+1)/(L+2)\lt4`$ for every $`L`$. If all means are equal, the ratio is at most $`\tfrac45(2L+1)/(L+2)\lt8/5`$ for $`L\ge2`$.
* (iii) For $`L=3`$, $`J_{\mathrm{per}}/J_{\mathrm{av}}\le4/3`$.

We do not claim that these bounds are sharp.

*Proof.* (i) (T1) and Theorem 3. (ii) Let $`m`$ be the smallest mean, at bond $`k`$. Then $`J_{\mathrm{per}}`$ is the mean of $`a_k`$ times a probability $`\lt1`$, so $`J_{\mathrm{per}}\lt m`$. By (T2) $`J_{\mathrm{av}}`$ is at least the current with all rates $`m`$, which is $`m(L+2)/(2(2L+1))`$ (known, from the solution of Derrida, Evans, Hakim and Pasquier). If all means equal $`m`$, use $`J_{\mathrm{per}}\le J_2(m,m,m)=2m/5`$. (iii) By (i), $`J_{\mathrm{per}}\le\min(J_2(a,b,c),J_2(b,c,d))`$ for means $`a,b,c,d`$. With $`I=1/J_2`$, the exact identity in `ceil3.py` shows

```math
\frac1{J_3}\le\frac43\cdot\frac{d\,I(a,b,c)+a\,I(b,c,d)}{a+d}\le\frac43\max\bigl(I(a,b,c),I(b,c,d)\bigr):
```

the difference has a denominator with positive coefficients and a numerator equal to a polynomial with nonnegative coefficients plus six terms $`m_1+m_2-2\sqrt{m_1m_2}`$. ∎

The $`4/3`$ cannot be improved by comparing with the two-site bounds alone: rates $`(1,B,B,1)`$, $`B\to\infty`$, reach it. The gains actually found are far smaller ([CONJECTURES.md](CONJECTURES.md)).

## 6. Fast modulation

**Theorem 6.** Fix the shape $`a_k(t)=\alpha_k(t/T)`$ and let $`T\to0`$. Then $`J_{\mathrm{per}}=J_{\mathrm{av}}+O(T^2)`$ for every $`L`$; the constant depends on $`L`$, the means and the shape.

Averaging and the Magnus expansion are standard tools. What is shown here is only that the first correction to this current vanishes.

*Proof.* Let $`r`$ be the means, $`A=\sum r_kQ_k`$, $`A\pi=0`$, $`e`$ the row that is 1 where site 1 is empty, and $`h`$ a row with $`hA+r_0e=J\cdot(1,\dots,1)`$. Put $`g_k=hQ_k+1\{k=0\}e`$ and $`G_{ij}=g_iQ_j\pi`$. The first Magnus correction to the period map (state plus counter of entries) is a combination of commutators $`[\tilde Q_i,\tilde Q_j]`$ of the generators with the counter added. Its effect on the current is the same combination of $`B_{ij}=G_{ij}-G_{ji}`$. Now:

* (a) if $`\lvert i-j\rvert\ge2`$, bonds $`i`$ and $`j`$ share no site, $`\tilde Q_i`$ and $`\tilde Q_j`$ commute, so $`B_{ij}=0`$;
* (b) $`\sum_jG_{ij}r_j=g_iA\pi=0`$;
* (c) $`\sum_ir_iG_{ij}=(hA+r_0e)Q_j\pi=J\cdot(1,\dots,1)Q_j\pi=0`$.

So $`B`$ is antisymmetric, tridiagonal, and $`Br=0`$. Row 0 gives $`B_{01}r_1=0`$; row $`k`$ then gives $`B_{k,k+1}r_{k+1}=B_{k-1,k}r_{k-1}=0`$. So $`B=0`$. ∎

$`G`$ was found exactly symmetric in 16 random rational cases, $`L\le4`$ (`cert_small.py`). The proof uses only that the bonds form a path, so it also holds with backward hops on each bond in a fixed ratio to the forward rate (partially asymmetric process). Section 9 gives a second proof.

The $`T^2`$ term can be positive. For $`L=3`$, means $`(1,20,1,2)`$ and $`a_0=1+\varepsilon\cos\omega t`$, $`a_2=1-\varepsilon\cos\omega t`$,

```math
J_{\mathrm{per}}-J_{\mathrm{av}}=\frac{\varepsilon^2}{2\omega^2}\cdot\frac{586400}{767637}+\text{higher order in }1/\omega,\quad\text{at order }\varepsilon^2 .
```

## 7. Small smooth modulation

Katz, Kriecherbauer, Grüne and Margaliot ([arXiv 2307.03568](https://arxiv.org/abs/2307.03568), Corollary 11) proved for periodic master equations that the gain around constant rates vanishes to first order in the size of the modulation. The missing order-$`\varepsilon`$ term below is their result. Zhou ([arXiv 2610.10602](https://arxiv.org/abs/2610.10602)) has positive second-order gains, from three sites on, in a modified mean-field flow model.

**Proposition 7.** $`L=3`$, rates $`(1+\varepsilon\cos50t,\ 20,\ 1-\varepsilon\cos50t,\ 2)`$: $`J_{\mathrm{per}}=1780/3159+c\,\varepsilon^2+O(\varepsilon^3)`$ with

```math
c=\frac{109371647402827073610700}{1040974100520949176109849737}=1.0506\ldots\cdot10^{-4}\gt0 .
```

So there is a gain for all small $`\varepsilon`$, with analytic rates and any small amplitude.

*Proof.* Write $`x=\pi+\varepsilon x_1+\cdots`$. From $`hA+r_0e=J\cdot(1,\dots,1)`$ and the mean of $`x'`$ being 0, $`J_{\mathrm{per}}=J+\varepsilon\,\mathrm{mean}(\cos(\omega t)\,g_vx)`$ with $`g_v=\sum v_kg_k`$. The order-$`\varepsilon`$ term has mean 0, and $`x_1=\mathrm{Re}[(i\omega-A)^{-1}Q_v\pi\,e^{i\omega t}]`$, so

```math
c=\tfrac12\,\mathrm{Re}\,g_v(i\omega-A)^{-1}Q_v\pi=-\tfrac12\,g_vA(\omega^2+A^2)^{-1}Q_v\pi,
```

solved in exact fractions in `cert_small.py`. A direct matrix-exponential run at $`\varepsilon=0.3`$ and $`0.1`$ agrees to four digits (`check_ext.py`). ∎

---

# Additions by the referee

## 8. Additions by the referee: entry and exit in every line

*Status: written by the referee, checked by one other AI session. Not in Lean. A search found no earlier statement.*

**Theorem 8.** Append bonds $`4..L`$ of rate $`10^6`$ to Example 4a. Then for every $`L\ge3`$, varying only bonds 0 and 3 gives $`J_{\mathrm{per}}-J_{\mathrm{av}}\gt1.0\cdot10^{-4}`$. (For $`L=3`$ these bonds are the entry and the exit.)

*Proof.* As Theorem 2, with $`\sup a_3=5/2`$ and $`T=3/25`$. Put $`\Lambda=10^6`$.

* Sites $`4..L`$ stay below the chain with entry rate $`5/2`$, inner rates $`\Lambda`$ and exit rate $`\Lambda-5/2`$. Its stationary law is the product law of density $`(5/2)/\Lambda`$. So $`P(\text{site 4 full})\le2.5/\Lambda`$ and $`\lVert s\rVert_1\le2(5/2)^2/\Lambda=12.5/\Lambda`$.
* For the three-site period map, the overlap over $`n=8`$ periods is $`\kappa\ge0.4613`$ (`certify_entry_exit.py`).
* The mean of $`a_0`$ is 1. So the loss is at most $`\tfrac12(n/\kappa+1)\,T\cdot12.5/\Lambda\le1.38\cdot10^{-5}`$.
* The averaged current does not rise (T1). At $`L=3`$ the difference is $`\gt1.1734\cdot10^{-4}`$, and $`1.1734\cdot10^{-4}-1.38\cdot10^{-5}\gt1.0\cdot10^{-4}`$. ∎

## 9. Additions by the referee: reversing the schedule

*Status: written by the referee, checked by one other AI session. Not in Lean.* The idea is known. For lines with blocking whose service laws do not change in time, Muth (1979) reversed the order of the stations and of the items; see [PRIOR_WORK.md](PRIOR_WORK.md). We did not find the statement for rates that vary in time, and two papers that might contain it were not readable for us. The session that checked this section wrote out the consequences in more detail, and it narrowed the second one.

**Theorem 9.** For every $`L`$ and all jointly $`T`$-periodic rates, the protocols $`a_k(t)`$ and $`a_k(-t)`$ have the same $`J_{\mathrm{per}}`$.

*Proof.*

1. Fix all rings on $`[0,t]`$, with $`t`$ a multiple of $`T`$. By the path argument of section 4 (chain started empty), the number of entries $`N`$ is the maximum number of edge-disjoint paths that start at an entry ring.
2. Let $`M`$ be the maximum number of edge-disjoint paths that start at an entry ring and end at an exit ring. Then $`N-L\le M\le N`$, since at most $`L`$ paths of the process system end on a site line at time $`t`$.
3. Read such paths backwards in time, and rename site $`i`$ as site $`L+1-i`$ and bond $`k`$ as bond $`L-k`$. They become entry-to-exit paths for the reversed ring set, in which a ring $`(k,s)`$ becomes $`(L-k,t-s)`$, and conversely. So $`M`$ is the same for both ring sets. The reversed ring set has the law of the rings for the rates $`a_{L-k}(-s)`$. Dividing by $`t`$ gives $`J[a_k(t)]=J[a_{L-k}(-t)]`$.
4. Exchanging particles and holes gives $`J[b_k(t)]=J[b_{L-k}(t)]`$ for all rates $`b`$. With $`b_k(t)=a_{L-k}(-t)`$, $`J[a_{L-k}(-t)]=J[a_k(-t)]`$. ∎

**Consequence (a): only even powers of the period.** Fix a shape $`\alpha`$ as in section 6, with positive mean rates. Then $`J_{\mathrm{per}}=J_{\mathrm{av}}+c_2T^2+O(T^4)`$, and near $`T=0`$ the current is a power series in $`T^2`$. This gives Theorem 6 again.

*Proof.* Let $`X_T`$ be the period map with the counter of entries: the value at $`s=1`$ of the solution of $`X'=T\tilde A(s)X`$, $`X(0)=I`$, with $`\tilde A(s)=\sum\alpha_k(s)\tilde Q_k`$. It is entire in $`T`$, so it also makes sense for $`T\lt0`$. Let $`P_T`$ be its state part and $`c_T`$ its counter row. $`(P_T-I)/T`$ is entire too, and at $`T=0`$ it is the generator at the mean rates, whose kernel is one-dimensional. So the solution $`p_T`$ of $`P_Tp_T=p_T`$ with entries of sum 1 is analytic near $`T=0`$, and so is $`J_T[\alpha]=c_Tp_T/T`$, with $`J_0=J_{\mathrm{av}}`$. Let $`\alpha^-(s)=\alpha(1-s)`$. Running the equation backwards shows that $`X_{-T}[\alpha^-]`$ is the inverse of $`X_T[\alpha]`$. The inverse has the same fixed vector $`p_T`$, and its counter row is $`-c_TP_T^{-1}`$. So its count is $`-c_Tp_T`$ over the time $`-T`$, that is $`J_{-T}[\alpha^-]=J_T[\alpha]`$. By Theorem 9, $`J_T[\alpha^-]=J_T[\alpha]`$ for $`T\gt0`$, and by analyticity for all small $`T`$. Together, $`J_{-T}[\alpha]=J_T[\alpha]`$. ∎

**Consequence (b): phase shifts at second order.** Let the rates be $`r_k+\varepsilon\,\mathrm{Re}(v_ke^{i\omega t})`$ with complex $`v_k`$. As in section 7, $`J_{\mathrm{per}}=J+\varepsilon^2c(v)+O(\varepsilon^3)`$ with

```math
c(v)=\tfrac12\,\mathrm{Re}\sum_{k,l}\bar v_kv_lH_{kl},\qquad H_{kl}=g_k(i\omega-A)^{-1}Q_l\pi .
```

Then the imaginary part of $`H`$ is a symmetric matrix, and $`c(p+iq)=c(p)+c(q)`$ for real $`p,q`$. *Proof.* Reversing time replaces $`v`$ by $`\bar v`$, so $`c(v)=c(\bar v)`$ by Theorem 9. The difference is $`\sum_{k,l}(q_kp_l-p_kq_l)\,\mathrm{Im}H_{kl}`$, and it vanishes for all $`p,q`$ only if $`\mathrm{Im}H`$ is symmetric. Then the mixed terms in $`c(p+iq)`$ cancel. ∎

In words: to second order, a modulation with phase shifts between the bonds does exactly as much as two modulations without them, added up. So if the size is measured by a weighted sum of $`\lvert v_k\rvert^2`$, the best modulation of a single frequency needs no phase shift other than 0 or half a period. With separate limits $`\lvert v_k\rvert\le r_k`$ for three or more bonds we do not know whether this is still true.

(`time_reversal.py` tests the step $`N-L\le M\le N`$ and the reversal of paths on random ring orders, compares certified currents of 21 random schedules with their reversals, looks for an odd power of $`T`$, and compares $`H`$ with its transpose in exact fractions. These are tests, not part of the proofs.)

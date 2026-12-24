# Proofs

> **Checking status (24 December 2026): AI-generated, read by one AI referee, no human review.** Sections 0 to 7 were written by an AI agent (Claude) and read by one fresh AI referee (Claude), who found no wrong step and asked for corrections of wording and of tests. These are in. Sections 8 and 9 were written by that referee and checked by one other AI session. Changes made while this page was built, which no referee has read, are marked "(added on this page)". Sections 10 to 15 came later and were read by another fresh AI referee; their status is given [there](#which-bonds-can-gain). Nothing here is proved in Lean.

Programs named below are in [checks/](checks/). The question, the results in plain words and the credits are in [README.md](README.md); the sources are in [PRIOR_WORK.md](PRIOR_WORK.md).

**Contents.** [0 Tools](#0-tools) · [1 A gain with three sites](#1-an-explicit-gain-with-three-sites) · [2 Every length from three on](#2-every-length-from-three-on) · [3 One and two sites](#3-no-gain-with-one-or-two-sites) · [4 Entry only or exit only](#4-entry-only-or-exit-only-no-gain-for-any-length) · [5 Upper bounds](#5-how-large-can-the-gain-be) · [6 Fast modulation](#6-fast-modulation) · [7 Small smooth modulation](#7-small-smooth-modulation) · [8 Entry and exit in every line](#8-additions-by-the-referee-entry-and-exit-in-every-line) · [9 Time reversal](#9-additions-by-the-referee-reversing-the-schedule) · [10 Every pair of bonds](#10-every-pair-of-bonds-can-gain) · [11 Three sites, and one inner bond](#11-storage-functions-three-sites-and-one-inner-bond-at-fixed-rates) · [12 Small variations](#12-small-variations-one-inner-bond-and-equal-rates) · [13 One store](#13-one-store-of-any-capacity-and-one-common-rhythm-behind-the-entry) · [14 Larger gains](#14-larger-gains-for-long-lines) · [15 The weakest steps](#15-the-weakest-steps-of-sections-10-to-14)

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
| Theorem 10 | for every $`L\ge3`$ and every pair of bonds: small variations of just these two give a gain, around suitable constant rates, in general unequal |
| Theorem 11 | $`L=3`$, all rates vary: $`J_{\mathrm{per}}\le(2A_0+3A_1+3A_2+2A_3)/28`$, so no gain with equal averages (computer-assisted) |
| Theorem 12 | only one inner bond varies, any amplitude: no gain at nine sets of rates for $`L=3`$ and at equal rates for $`L=4`$ (computer-assisted) |
| Theorem 13 | only one inner bond varies, small variations, all rates, $`2\le L\le4`$: always a loss (computer-assisted) |
| Theorem 14 | small variations around equal rates, $`2\le L\le5`$: always a loss, unless all bonds vary by the same function (computer-assisted) |
| Theorem 15 | one store of any capacity: never a gain; a line of any length in which all rates but the entry (or all but the exit) follow one rhythm: never a gain |
| Proposition 16 | gains above 0.22 % for every $`L\ge4`$, 0.32 % for every $`L\ge5`$, 0.38 % for every $`L\ge6`$ (computer-assisted) |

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

*Remarks.* With Theorem 1 this is sharp in one sense: varying only the entry and one inner bond can give a gain, and so can varying only the entry and the exit (Example 4a). More generally, every pair of bonds can give a gain, for every $`L\ge3`$ ([Theorem 10](#10-every-pair-of-bonds-can-gain)). For an inner bond $`F`$ is a matroid *intersection* number and the pathwise statement is false (`check_entry.py` finds failures), so this proof does not cover it. The same program tests the equivalence relation, compares the path count with a max-flow solver, and tests concavity from the master equation.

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

The $`4/3`$ cannot be improved by comparing with the two-site bounds alone: rates $`(1,B,B,1)`$, $`B\to\infty`$, reach it. The gains actually found are far smaller, below 0.4 % ([CONJECTURES.md](CONJECTURES.md), and [section 14](#14-larger-gains-for-long-lines)).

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

---

# Which bonds can gain

*Status of sections 10 to 15: AI-generated, read by one AI referee, no human review. Sections 10, 11, 12 and 14 were written by an AI agent (Claude), later than sections 0 to 9. One fresh AI referee (Claude) read them, found no mathematical error and asked for corrections of wording and one more assertion in a program; these are in ([report](audit/AUDIT-which-bonds.md)). Section 13 and the larger gains in section 14 were found by that referee. Section 13 was checked by hand by one other AI session only. Not in Lean. The notation is that of the sections above.*

A rate that *varies* is not constant. All rates that are not said to vary are constant and positive. $`A_b`$ is the time average of $`a_b`$.

## 10. Every pair of bonds can gain

**Theorem 10.** For every $`L\ge3`$ and every pair of bonds $`0\le j\lt k\le L`$ there are positive constant rates $`r_0,\dots,r_L`$, in general unequal, and a frequency $`\omega\gt0`$ and numbers $`v_j,v_k\ne0`$, such that the rates

```math
a_i(t)=r_i(1+\varepsilon v_i\cos\omega t)\quad(i=j,k),\qquad a_i(t)=r_i\quad(i\ne j,k)
```

have $`J_{\mathrm{per}}\gt J_{\mathrm{av}}`$ for all small $`\varepsilon\gt0`$. How small is not estimated.

So for every $`L\ge3`$ and every set of at least two bonds, some schedule that varies only bonds of this set has a gain: take two bonds of the set. For $`L\le2`$ no schedule has a gain (Theorem 3). The word *unequal* matters: around equal rates there is no gain at $`L=3`$ (Theorem 11), and small variations give none for $`L\le5`$ (Theorem 14).

The proof has three parts. Distance $`k-j=1,2,3`$ is settled by exact numbers at $`L=3`$. For larger distances we use a limit in which entries and exits are rare. Then other bonds are added on either side.

**Step 1: the formula.** Let $`A=\sum r_iQ_i`$, $`A\pi=0`$, and let $`J`$ be the current at the rates $`r`$. Let $`e_i`$ be the row that is 1 on the states in which bond $`i`$ can move. Count the current at one fixed bond $`b`$. Let $`h`$ be a row with $`hA+r_be_b=J\cdot(1,\dots,1)`$ and put $`g_i=hQ_i+1\{i=b\}e_b`$. In this section let $`V_i=r_iv_i`$, $`g_V=\sum V_ig_i`$ and $`Q_V=\sum V_iQ_i`$. As in [Proposition 7](#7-small-smooth-modulation),

```math
J_{\mathrm{per}}=J+c\,\varepsilon^2+O(\varepsilon^3),\qquad c=\tfrac12\,\mathrm{Re}\,g_V(i\omega-A)^{-1}Q_V\pi .\qquad\text{(1)}
```

$`J_{\mathrm{av}}=J`$, because the cosine has mean 0. So $`c\gt0`$ gives a gain for all small $`\varepsilon\gt0`$.

**Step 2: distances 1, 2 and 3.** At $`L=3`$ the program `two_bonds_exact.py` evaluates (1) in exact fractions. In each case $`c\gt0`$.

| pair | rates $`r`$ | $`v`$ | $`\omega`$ | $`c/J`$ |
|---|---|---|---|---|
| 0, 1 | 1/3, 14, 1/3, 1 | 7, 4, 0, 0 | 12 | $`5.99\cdot10^{-3}`$ |
| 1, 2 | 9/2, 5/4, 75, 1 | 0, 10, 3, 0 | 90 | $`5.96\cdot10^{-3}`$ |
| 0, 2 | 1/4, 10, 1/4, 1 | 3, 0, −4, 0 | 12 | $`5.10\cdot10^{-3}`$ |
| 0, 3 | 3/5, 100000, 32, 1 | 2, 0, 0, −1 | 30 | $`4.91\cdot10^{-4}`$ |

**Step 3: entry and exit, $`L\ge4`$.** *Claim.* Let $`L\ge4`$, $`r_1=r_{L-1}=\Lambda`$ with $`\Lambda\ge L^2`$, $`r_i=1`$ for $`2\le i\le L-2`$, and

```math
a_0=\eta(1+\varepsilon\cos\omega t),\qquad a_L=\eta(1-\varepsilon\cos\omega t).
```

Choose a suitable $`\omega\gt0`$, then $`\eta\gt0`$ small, then $`\varepsilon\gt0`$ small. Then there is a gain.

*Proof.* Count at the exit, $`b=L`$. Let $`A_{\mathrm{in}}=\sum_{1\le i\le L-1}r_iQ_i`$, so $`A=A_{\mathrm{in}}+\eta(Q_0+Q_L)`$. Let $`c(\eta)`$ be the coefficient (1) for $`V=(\eta,0,\dots,0,-\eta)`$. We compute the limit of $`c(\eta)/\eta^2`$ as $`\eta\to0`$ with $`\omega`$ fixed.

*(a) The inner motion.* $`A_{\mathrm{in}}`$ keeps the number $`N`$ of particles, and particles move only to the right. For each $`N=0,\dots,L`$ the only absorbing state is $`s_N`$, in which the $`N`$ particles are packed on the sites $`L-N+1..L`$. It is reached from every state with $`N`$ particles. No closed loop of moves exists, so $`A_{\mathrm{in}}`$ is triangular in a suitable order of the states, and its eigenvalues are real. So $`i\omega-A_{\mathrm{in}}`$ is invertible and $`(i\omega-A)^{-1}\to(i\omega-A_{\mathrm{in}})^{-1}`$.

*(b) The stationary law.* A limit point $`p`$ of $`\pi`$ as $`\eta\to0`$ satisfies $`A_{\mathrm{in}}p=0`$. So $`p=\sum_Np_Ns_N`$, where $`s_N`$ also denotes the point mass. Let $`1_N`$ be the row that is 1 on the states with $`N`$ particles. Since $`1_NA_{\mathrm{in}}=0`$, we have $`1_N(Q_0+Q_L)\pi=0`$ for every $`\eta`$, and in the limit $`1_N(Q_0+Q_L)p=0`$. In $`s_N`$ the entry is possible if and only if $`N\le L-1`$, and the exit if and only if $`N\ge1`$. So $`(p_N)`$ is stationary for the walk on $`0..L`$ with steps $`+1`$ and $`-1`$ at equal rates, that is $`p_N=1/(L+1)`$. Hence $`\pi\to\frac1{L+1}\sum_Ns_N`$ and $`J/\eta\to L/(L+1)`$.

*(c) The row $`h`$.* Normalise $`h(s_0)=0`$. *Claim:* $`h\to H(N(\text{state}))`$ with

```math
D_N:=H(N+1)-H(N)=\frac{L-N}{L+1},\qquad 0\le N\le L-1 .
```

First let $`h^*`$ be any limit point of $`h/\max(1,\lVert h\rVert_\infty)`$. As $`J`$ and $`\eta`$ tend to 0, $`h^*A_{\mathrm{in}}=0`$. So $`h^*`$ does not change along the inner motion to the absorbing state, and $`h^*=H^*(N)`$. Now apply $`hA+\eta e_L=J\cdot(1,\dots,1)`$ to $`s_N`$, where $`A_{\mathrm{in}}s_N=0`$, and divide by $`\eta`$:

```math
h(Q_0+Q_L)s_N+1\{N\ge1\}=J/\eta .\qquad\text{(2)}
```

If $`\lVert h\rVert_\infty`$ were unbounded, division of (2) by it would give, along a subsequence, $`H^*(Q_0+Q_L)s_N=0`$ for all $`N`$. Then $`H^*`$ is harmonic for the walk on $`0..L`$, so it is constant and equal to $`H^*(0)=0`$, against $`\lVert h^*\rVert_\infty=1`$. So $`h`$ stays bounded, every limit point has the form $`H(N)`$ with $`H(0)=0`$, and (2) becomes in the limit

```math
1\{N\lt L\}D_N+1\{N\ge1\}(1-D_{N-1})=\frac L{L+1}.
```

So $`D_0=L/(L+1)`$ and $`D_N=D_{N-1}-1/(L+1)`$. This proves the claim. In the limit, at a state $`x`$ with $`N`$ particles,

```math
g_0(x)=1\{\text{site 1 empty}\}\,D_N,\qquad g_L(x)=1\{\text{site }L\text{ full}\}\,(1-D_{N-1}),\qquad 1-D_{N-1}=\frac N{L+1}.
```

*(d) The four kernels.* Let $`K_{ij}(t)=g_ie^{A_{\mathrm{in}}t}q_j`$ with the limits $`g_i`$ and $`q_j=Q_jp`$. By (a), $`e^{A_{\mathrm{in}}t}`$ converges exponentially fast as $`t\to\infty`$. A constant part $`C`$ of $`K_{ij}`$ contributes $`C/(i\omega)`$ to $`g_i(i\omega-A_{\mathrm{in}})^{-1}q_j`$. Its real part is 0, so only the decaying part counts. Let $`T_1,\dots,T_{L-1}`$ be independent, $`T_i`$ exponential with rate $`r_i`$, let $`\tau=T_1+\dots+T_{L-1}`$ and $`S=1+2+\dots+(L-1)=L(L-1)/2`$.

* $`K_{00}`$: from $`s_N`$ with $`N\le L-1`$ a particle is put on site 1. Now there are $`N+1`$ particles, and $`g_0`$ is $`D_{N+1}`$ once site 1 is empty; for $`N=L-1`$ it is 0. For $`N\le L-2`$ site 2 is empty in $`s_N`$, so site 1 becomes empty after the time $`T_1`$ and stays empty. The decaying part is $`-P(T_1\gt t)\frac1{L+1}\sum_{N=0}^{L-2}D_{N+1}=-P(T_1\gt t)\,S/(L+1)^2`$.
* $`K_{LL}`$: from $`s_N`$ with $`N\ge1`$ the particle on site $`L`$ is removed. For $`N\ge2`$ site $`L-1`$ is full, so site $`L`$ is refilled after $`T_{L-1}`$ and stays full; the weight is $`(N-1)/(L+1)`$. The decaying part is $`-P(T_{L-1}\gt t)\,S/(L+1)^2`$.
* $`K_{L0}`$: a particle is put on site 1, and $`g_L`$ asks for site $`L`$. If $`N\ge1`$, site $`L`$ is full in $`s_N`$ and stays full: a constant. If $`N=0`$, the single particle needs the time $`\tau`$ to reach site $`L`$, and the weight is $`1/(L+1)`$. The decaying part is $`-P(\tau\gt t)/(L+1)^2`$.
* $`K_{0L}`$: a particle leaves from site $`L`$ of $`s_N`$, and $`g_0`$ asks for site 1. If $`N\le L-1`$, site 1 is empty and stays empty: a constant. If $`N=L`$, the hole reaches site 1 after $`T_{L-1}+\dots+T_1`$, which is distributed as $`\tau`$, and the weight is $`D_{L-1}=1/(L+1)`$. The decaying part is $`-P(\tau\gt t)/(L+1)^2`$.

*(e) The limit.* With $`C_X(\omega)=\int_0^\infty P(X\gt t)\cos(\omega t)\,dt`$, and because $`V_0V_L=-\eta^2`$,

```math
\lim_{\eta\to0}\frac{c(\eta)}{\eta^2}=\frac1{(L+1)^2}\Bigl[C_\tau(\omega)-\frac S2\bigl(C_{T_1}(\omega)+C_{T_{L-1}}(\omega)\bigr)\Bigr].\qquad\text{(3)}
```

As $`\omega\to0`$, $`C_X(\omega)\to E\,X`$, and the bracket tends to

```math
E\,\tau-\frac S\Lambda=(L-3)+\frac2\Lambda-\frac{L(L-1)}{2\Lambda}\ \gt\ (L-3)-\frac{L^2}{2\Lambda}\ \ge\ \frac12 .
```

Fix an $`\omega\gt0`$ for which (3) is positive, then $`\eta`$, then $`\varepsilon`$. ∎

*Why it works.* Entries and exits are rare. An extra entry helps a later exit if the line was empty, and an extra exit helps a later entry if it was full, each only after the crossing time $`\tau`$. Two extra entries hinder each other only for the short time $`1/\Lambda`$. So it pays to let entry and exit take turns, with a period comparable with $`\tau`$.

**Step 4: adding bonds outside.**

**Lemma E.** Let a chain with $`m`$ sites have rates $`a_0,\dots,a_m`$ that are continuous, positive and $`T`$-periodic, and a gain. Add bonds $`m+1..L`$ with the constant rate $`R`$. For all large $`R`$ the chain with $`L`$ sites has a gain. The same holds if the new bonds are added in front of bond 0.

*Proof.* This is the argument of [Theorem 2](#2-every-length-from-three-on) without numbers. Let $`u=\max a_m`$ and $`R\gt u`$. The sites $`m+1..L`$ receive particles at rate at most $`u`$. By the attractive coupling they stay below the exclusion process with entry rate $`u`$, inner rates $`R`$ and exit rate $`R-u`$, whose stationary law is the product law of density $`u/R`$. So in the periodic regime $`P(\text{site }m+1\text{ full})\le u/R`$ at all times.

The law $`y`$ of the sites $`1..m`$ satisfies $`y'=A(t)y+s(t)`$. Here $`A(t)`$ is the generator of the chain with $`m`$ sites, and $`s`$ corrects the exits blocked by site $`m+1`$, so $`\lVert s\rVert_1\le2u^2/R`$. The chain with $`m`$ sites contracts vectors of sum 0 by a fixed factor over some number of periods, since it is irreducible with positive rates. So $`y-x\to0`$ uniformly in $`t`$ as $`R\to\infty`$, where $`x`$ is its periodic law. The current is the mean of $`a_0P(\text{site 1 empty})`$, so $`J_{\mathrm{per}}(L)\to J_{\mathrm{per}}(m)`$. By (T1), $`J_{\mathrm{av}}(L)\le J_{\mathrm{av}}(m)`$. So the gain survives. For bonds in front, exchange particles and holes and number the bonds backwards (bond $`k`$ becomes $`m-k`$); this keeps all currents. ∎

**Step 5: all pairs.** Let $`d=k-j`$. Place a chain with a gain from Steps 2 and 3 on consecutive bonds of $`0..L`$. Lemma E, used on the right and then on the left, adds the other bonds.

* $`d\ge4`$: Step 3 with $`d`$ sites, on the bonds $`j..k`$.
* $`d=3`$: the pair 0, 3 at $`L=3`$, on the bonds $`j..k`$.
* $`d=2`$: if $`k\lt L`$, the pair 0, 2 at $`L=3`$, on the bonds $`j..j+3`$. If $`k=L`$, then $`j=L-2\ge1`$; take the mirror image (particles and holes exchanged), which varies the bonds 1 and 3, on the bonds $`j-1..k`$.
* $`d=1`$: if $`L-k\ge2`$, the pair 0, 1 at $`L=3`$, on the bonds $`j..j+3`$. If $`j\ge2`$, its mirror image, which varies the bonds 2 and 3, on $`j-2..k`$. Otherwise $`L\le k+1=j+2\le3`$, so $`L=3`$ and $`j=1`$: the pair 1, 2. ∎

*Tests.* `two_bonds_exact.py` also evaluates (1) exactly for entry and exit at $`L=4,5`$ and approaches the limit (3) as $`\eta\to0`$. `two_bonds_check.py` works from the definition, in floating point: matrix exponentials of a schedule that is constant on many short pieces, exits counted. It reproduces the four coefficients within 3 %, and it finds a gain of at least $`4.9\cdot10^{-5}`$ for each of the 52 pairs with $`3\le L\le6`$, with the rate $`10^6`$ on the added bonds.

## 11. Storage functions: three sites, and one inner bond at fixed rates

**Lemma S.** Let $`K`$ be a set of bonds, $`r`$ a vector of positive rates, $`J=J_{\mathrm{av}}(r)`$, and $`c_0,\dots,c_L`$ numbers with $`\sum_bc_br_b=J`$. Suppose that a polynomial $`V`$ satisfies for all laws $`x`$ (that is $`x\ge0`$ with sum 1)

* (i) $`DV(x)\cdot Q_bx+1\{b=0\}\,e_0x\le c_b`$ for each $`b`$ in $`K`$;
* (ii) the sum over all $`b`$ outside $`K`$ of $`r_b`$ times the left side of (i) is at most $`\sum_{b\notin K}c_br_b`$.

Then for every schedule with bounded measurable rates $`a_b(t)\ge0`$ for $`b`$ in $`K`$ and $`a_b=r_b`$ for the other bonds,

```math
J_{\mathrm{per}}\le J+\sum_{b\in K}c_b\,(A_b-r_b).
```

*Proof.* Multiply (i) by $`a_b(t)`$ and add (ii):

```math
\frac{d}{dt}V(x(t))+a_0(t)\,e_0x(t)\le J+\sum_{b\in K}c_b\,(a_b(t)-r_b).
```

Integrate over one period of the periodic law. $`V`$ returns to its value. ($`V`$ is bounded on the set of laws, so the same bound holds for the long-run average of rates that are not periodic.) ∎

*How it is used.* If the bound is to be sharp, all inequalities must be equalities at $`x=\pi`$, so $`c_b=\partial J_{\mathrm{av}}/\partial a_b(r)`$. Make $`V`$ homogeneous of degree $`d`$ with the help of $`s=\sum x_i`$. Then (i) and (ii) hold if the right side times $`s^d`$ minus the left side is of the form

```math
\sum_\mu x^\mu\,y^{\mathsf T}G_\mu\,y,\qquad y=x-\pi s,
```

where $`x^\mu`$ runs over the monomials of degree $`d-2`$ and every $`G_\mu`$ is positive definite. `storage_certificates.py` proves such identities in exact fractions. The coefficients of $`V`$ and the $`G_\mu`$ are in [checks/certificates/](checks/certificates/); they were found by semidefinite programming and then rounded. Storage functions and polynomial certificates of this kind are known tools; see [PRIOR_WORK.md](PRIOR_WORK.md).

**Theorem 11 (three sites, all rates may vary).** For $`L=3`$ and every schedule, of any amplitude,

```math
J_{\mathrm{per}}\le\frac{2A_0+3A_1+3A_2+2A_3}{28}.
```

So if the four averages are equal, $`J_{\mathrm{per}}\le J_{\mathrm{av}}`$. (Computer-assisted, exact.)

*Proof.* Lemma S with $`K=\{0,1,2,3\}`$, $`r=(1,1,1,1)`$, $`J=5/14`$, $`c=(\frac1{14},\frac3{28},\frac3{28},\frac1{14})`$ and $`V`$ of degree 5: `three_sites_all_bonds.json`. If all $`A_b=m`$, the right side is $`5m/14=J_{\mathrm{av}}`$. ∎

**Theorem 12 (one inner bond, any amplitude, fixed rates).** $`J_{\mathrm{per}}\le J_{\mathrm{av}}`$ whenever only bond $`k`$ varies, with any amplitude and shape, its mean is $`r_k`$, and the other rates are the constants $`r_b`$, in these cases:

* $`L=3`$, $`k=1`$, nine sets of rates: $`(1,1,1,1)`$, $`(1,\frac14,1,1)`$, $`(1,4,1,1)`$, $`(1,1,2,3)`$, $`(2,1,1,\frac12)`$, $`(3,1,2,1)`$, $`(\frac45,1,\frac27,\frac14)`$, $`(\frac14,1,\frac25,\frac1{10})`$, $`(1,1,\frac12,2)`$;
* $`L=4`$, rates $`(1,1,1,1,1)`$, $`k=1`$ and $`k=2`$;
* all multiples of these rates, and the mirror images (rates read backwards, bond $`L-k`$).

*Proof.* Lemma S with $`K=\{k\}`$ and $`V`$ of degree 3 or 4: the files `three_sites_bond_1_a.json` to `three_sites_bond_1_i.json`, `four_sites_bond_1.json` and `four_sites_bond_2.json`. (Computer-assisted, exact.) A multiple is a change of the unit of time. ∎

*Test.* `storage_check.py` tests the inequality of the proof of Lemma S and the bound itself in floating point, for all certificates, from its own copy of the chain.

## 12. Small variations: one inner bond, and equal rates

**Theorem 13 (one inner bond, small variations, all rates, up to four sites).** Let $`2\le L\le4`$ and $`1\le k\le L-1`$. Let the constant rates be any positive numbers, and let $`v(t)`$ be bounded and $`T`$-periodic with mean 0, not almost everywhere 0. If $`a_k=r_k+\varepsilon v(t)`$ and the other rates are constant, then $`J_{\mathrm{per}}\lt J_{\mathrm{av}}`$ for all small $`\varepsilon\ne0`$. (Computer-assisted, exact. The size of "small" depends on $`v`$ and on the rates; it is not estimated.)

*Proof.* Let $`v_n`$ be the Fourier coefficients of $`v`$ and $`\omega=2\pi/T`$. Formula (1) applies to each Fourier mode, and different modes do not interact at order $`\varepsilon^2`$. So

```math
J_{\mathrm{per}}-J_{\mathrm{av}}=2\varepsilon^2\sum_{n\ge1}\lvert v_n\rvert^2\,\mathrm{Re}\,g_k(in\omega-A)^{-1}Q_k\pi+O(\varepsilon^3).
```

Scale time so that $`r_k=1`$. With the other rates and $`W=\omega^2`$ as variables, `one_inner_bond_exact.py` computes

```math
\mathrm{Re}\,g_k(i\omega-A)^{-1}Q_k\pi=\frac{F\,N}{d^2\,\lvert p(i\omega)\rvert^2}
```

exactly. $`F`$ and $`d`$ are polynomials with positive coefficients, and $`p(s)=\det(s-A)/s`$, which is not zero at $`s=i\omega`$. All coefficients of $`N`$ are negative (15 terms at $`L=2`$, 1915 at $`L=3`$, 546299 at $`L=4`$, $`k=2`$), with one exception: at $`L=4`$, $`k=1`$, one of the 511178 coefficients is $`+4`$, and the same happens for the mirror image $`k=3`$. Two negative terms absorb it, by the inequality of the arithmetic and geometric mean: $`c_1x^{m+u}+c_2x^{m-u}\le-2\sqrt{c_1c_2}\,x^m`$ for $`c_1,c_2\lt0`$, and here $`4c_1c_2\ge4^2`$. So $`N\lt0`$ for all positive rates and all $`\omega\ne0`$. ∎

*Test.* `one_inner_bond_check.py` compares the exact polynomials at random rates with the coefficient found from the definition.

**Theorem 14 (small variations around equal rates, up to five sites).** Let $`2\le L\le5`$ and $`a_b=1+\varepsilon v_b(t)`$ for all bonds, with all $`v_b`$ bounded and $`T`$-periodic with mean 0, and not all equal to one function. Then $`J_{\mathrm{per}}\lt J_{\mathrm{av}}`$ for all small $`\varepsilon\ne0`$. (Computer-assisted, exact. The size of "small" depends on $`v`$; it is not estimated.)

If all $`v_b`$ are the same function, the variation is a change of clock, and $`J_{\mathrm{per}}=J_{\mathrm{av}}`$ exactly.

*Proof.* As above, with the Hermitian part $`H(\omega)`$ of the matrix $`\bigl(g_i(i\omega-A)^{-1}Q_j\pi\bigr)_{ij}`$; here $`p(s)=\det(s-A)`$. The vector $`(1,\dots,1)`$ is in the kernel of $`H(\omega)`$: it is the change of clock. `equal_rates_exact.py` shows that the leading minors of $`-\lvert p(i\omega)\rvert^2H(\omega)/\omega^2`$, with the last row and column left out, are non-zero polynomials in $`\omega^2`$ without a negative coefficient. So $`H(\omega)\le0`$, with kernel spanned by $`(1,\dots,1)`$, for every $`\omega\ne0`$. ∎

*Test.* `equal_rates_check.py` finds the largest eigenvalue of $`H(\omega)`$ in floating point with another construction, for one to nine sites.

## 13. One store of any capacity, and one common rhythm behind the entry

*Status: found and written by the referee of sections 10 to 12, checked by hand by one other AI session only. The session that built this page wrote it out in full. The result for one place is known, and the statements below may be known or a short corollary of known work; see [PRIOR_WORK.md](PRIOR_WORK.md). We do not call them new.*

**Theorem 15.**

* (a) *One store of capacity $`C\ge1`$.* It holds $`n`$ particles, $`0\le n\le C`$. If $`n\lt C`$, a particle enters at rate $`a(t)`$; if $`n\gt0`$, one leaves at rate $`d(t)`$. Let $`a`$ and $`d`$ be positive, bounded and jointly $`T`$-periodic, and $`d`$ bounded below by a positive number. Then $`J_{\mathrm{per}}\le J_{\mathrm{av}}`$, the current at the two averages.
* (b) *A line of any length $`L`$.* Let $`a_b(t)=r_bf(t)`$ for all $`b\ge1`$, with constants $`r_b\gt0`$ and $`f`$ positive, bounded, bounded below by a positive number and $`T`$-periodic. Let $`a_0(t)`$ be any positive, bounded, $`T`$-periodic rate. Then $`J_{\mathrm{per}}\le J_{\mathrm{av}}`$. The same holds if the exit is arbitrary and all other rates are proportional to one function.

*Proof.*

*Step 1: change of clock.* Let $`D`$ be the mean of $`d`$ and $`s(t)=\frac1D\int_0^td`$. As $`d`$ is bounded and bounded below, $`s`$ is a strictly increasing map with Lipschitz inverse, and $`s(t+T)=s(t)+T`$. Measure time by $`s`$. The exit rate becomes the constant $`d\,dt/ds=D`$. The entry rate becomes $`a\,D/d`$. It is again $`T`$-periodic and bounded, and its integral over one period is the same, since $`\int a\,\frac Dd\,ds=\int a\,dt`$. The jumps are the same and come in the same order. So the mean number of passages per period does not change, and neither does either average rate. In (a) we may therefore take the exit rate constant.

In (b) use $`f`$ in place of $`d`$. All rates but $`a_0`$ become constant, and all averages stay the same. Now [Theorem 4](#4-entry-only-or-exit-only-no-gain-for-any-length) gives (b). For the exit, exchange particles and holes and reverse the line.

It remains to show (a) when only the entry varies.

*Step 2: the graph.* Start empty and fix the exit rings on $`[0,t]`$. For a finite set $`X`$ of entry rings let $`F(X)`$ be the number of accepted entries. Cut the time axis at all rings. The cuts are vertices, in the order of time. Two neighbouring vertices are joined by $`C`$ parallel unit edges, directed forwards in time. At each entry ring in $`X`$ a unit edge leads from the source to its vertex. At each exit ring a unit edge leads from its vertex to the sink. The last vertex, at time $`t`$, is joined to the sink by $`C`$ parallel unit edges. A path from the source to the sink is a particle that enters, waits in one of the $`C`$ places, and leaves or is still there at time $`t`$.

*$`F(X)`$ is the maximum number of edge-disjoint paths.* The process itself is a system of $`F(X)`$ edge-disjoint paths. Let another system be given. Let $`N'_0`$ and $`N'_1`$ count its paths that have entered and left so far, and let $`N_0`$ and $`N_1`$ be the numbers of entries and exits of the process. We show $`N'_0\le N_0`$ and $`N'_1\le N_1`$ by induction over the rings.

* *At an entry ring used by a path.* Only the case $`N'_0=N_0`$ before the ring matters. The path needs a free place, so $`N'_0-N'_1\lt C`$ before the ring. Since $`N'_1\le N_1`$, $`N_0-N_1\le N'_0-N'_1\lt C`$. So the store of the process has room, and the process accepts too.
* *At an exit ring used by a path.* Only the case $`N'_1=N_1`$ before the ring matters. The path was in the store, so $`N'_0\ge N'_1+1`$. Then $`N_0\ge N'_0\ge N'_1+1=N_1+1`$. So the store of the process is not empty, and a particle leaves there too.

At the end $`N'_0\le N_0=F(X)`$.

*Step 3: concavity.* The sets of source edges that can be linked to the sink by edge-disjoint paths are the independent sets of a gammoid, as in section 4, and $`F`$ is its rank function. The rest of the proof of Theorem 4 applies without a change. Being parallel in a contraction is an equivalence relation, so the second derivative of the mean of $`F`$ in a direction $`v`$ is minus a mean of sums of squares, and the current is concave in $`a(\cdot)`$. As the exit rate is constant, the current does not change if $`a`$ is shifted in time. The mean over all shifts is the constant $`A_0`$, so $`J_{\mathrm{per}}\le J_{\mathrm{av}}`$. ∎

*Tests.* `one_store.py` compares random schedules with two phases in ball arithmetic, for stores of capacity 1, 2, 3 and 5 and for lines of 2 to 4 sites: always a loss, and no difference if both rates follow one function. It compares the process with the maximum flow in the graph of Step 2 and tests the rank property. These are tests, not part of the proof.

## 14. Larger gains for long lines

**Proposition 16.** Some schedule has $`J_{\mathrm{per}}/J_{\mathrm{av}}\gt1.0022`$ for every $`L\ge4`$, some has more than $`1.0032`$ for every $`L\ge5`$, and some has more than $`1.0038`$ for every $`L\ge6`$. (Computer-assisted, exact fractions for the first and rigorous rounding for the other two. The rate of the added bonds depends on $`L`$ and is not estimated.)

*Proof.* The schedules are *pulse protocols*: one bond after the other gets a short, high pulse. A pulse of mass $`m`$ on bond $`k`$ lets this bond ring at least once with probability $`u=1-e^{-m}`$. A second ring in the same pulse changes nothing, because the bond is blocked after the first. So the probability vector is multiplied by $`1+uQ_k`$, and the current per period solves a finite linear system.

* *$`L\ge4`$.* `pulses_exact.py` has a protocol of 36 pulses for four sites, with rational $`u`$. The current is computed exactly. The averaged current is bounded from above: it is monotone in the rates (T2), and the masses are rounded up. The gain is above 0.2233 %. (The same program has a protocol for five sites with a gain above 0.2693 % in exact fractions.)
* *$`L\ge5`$ and $`L\ge6`$.* `pulses_ball.py` encloses the gains of the protocols in [checks/pulses.json](checks/pulses.json) in 400-bit ball arithmetic. The gain is 0.0032630691… for five sites, 0.0038254183… for six and 0.0038840178… for seven. `pulses_ball_check.py`, a separate program, iterates the protocols from the definition with 60 digits and finds the same ten decimals.

Continuous positive rates come arbitrarily close to the pulses, and $`J_{\mathrm{per}}`$ and the averages converge. So continuous positive rates have the same strict bounds. Lemma E carries them to larger $`L`$. ∎

So the largest gain does not tend to 0 as $`L`$ grows. Theorem 5 bounds $`J_{\mathrm{per}}/J_{\mathrm{av}}`$ by 4 for every $`L`$. The protocols were found by search, and nothing shows that they are the best.

## 15. The weakest steps of sections 10 to 14

* **Theorem 10, Step 3 (c)**, the limit of the row $`h`$ as entries and exits become rare, and **Lemma E**, the added fast bonds. Both are short arguments on paper. Exact numbers for $`L=4,5`$ and floating ones for all 52 pairs with $`L\le6`$ agree with them.
* **Theorems 11 and 12** rest on certificates of 10 to 214 kB. One exact program checks them, and a separate program tests the inequality from the definition in floating point. The referee checked them with a second exact program, which is not published.
* **Theorem 13 at $`L=4`$** rests on one symbolic computation with about half a million terms. It was compared with the definition only at a few random rates.
* **Theorem 15** has been read by fewer readers than the rest: the referee who wrote it, one other AI session, and the session that wrote it out here.

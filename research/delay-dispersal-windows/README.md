# Can a longer delay before reproduction end a population, and then save it again?

> **Checking status (24 December 2026): AI-generated, read by two AI referees, no human review.** The proofs were written by an AI agent (Claude). A fresh AI referee (Claude) followed every step on an earlier draft and found no false claim. A second fresh AI session (Claude, on our other machine) read the expanded text line by line, tested the programs with planted errors and also found no false claim. The corrections of both are applied; the few sentences and program lines changed after the second reading have not been read again. **Writer and referees are the same model family, so this is not a vendor-independent check.** Nothing here is in Lean.

**Sebastian Schreiber asked whether a growing delay turns survival into extinction exactly once. With two patches the conjectured single switch holds when mortality is the same in both, and it does not extend to all unequal mortalities: there can be two separate ranges of delays that allow survival, but never three.**

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open points](CONJECTURES.md) · [referee's report](audit/AUDIT.md)

**This is a statement about a mathematical model. It is not advice on managing or conserving real populations.**

## In plain words

A species lives in several patches. Adults die at a constant rate, which may differ from patch to patch. They collect food all the time, but the young are released only after a delay, all at once. At each release a share of the population moves to other patches. Then the next period starts.

A longer delay has two effects. More food has been turned into young, but fewer adults are left alive to release them. If the conditions are good on average, a short delay always lets a small population grow, and a very long delay always makes it die out. What happens in between? Does growth turn into decline just once? Or can the population survive, die out, and *survive again* as the delay gets longer?

Schreiber (2025) conjectured a single switch for two patches, with the words "I conjecture that $`\tau_*=\tau^*`$". The answer:

* **Two patches, one switch.** There is only one switch when mortality is the same in both patches. This is the case illustrated in the paper. More generally there is only one when the patch that alone tolerates the longer delay has mortality at least as high as the other.
* **Two patches, two ranges.** Otherwise there can be two separate ranges of delays that allow survival, never three. Any mortality ratio above 1 is enough, if the other numbers are chosen to suit.
* **Three or more patches.** A second range can occur even at equal mortality. With more patches there can be arbitrarily many ranges.

**Which number decides?** Every result here is about the dominant eigenvalue $`\lambda`$ of matrix (20) in the paper. A small population is multiplied by $`\lambda`$ at each release, so it grows if and only if $`\lambda>1`$. The paper uses the same number in the argument that leads to the conjecture. Formula (19) as printed is a different number when the patches differ. With it, the first example below shows no second range. [See below](#the-eigenvalue-and-formula-19).

## Examples

Here $`m`$ is mortality, $`c`$ the food income (both per unit of time, one number per patch) and $`d`$ the share that moves. The ranges are rounded. The last column gives the size of the effect: the largest $`\ln\lambda`$ in each range of survival, and the lowest value between them. A value of 0.01 means a change of about 1 percent per release.

| Patches | Parameters | Survives for delays | Largest and lowest $`\ln\lambda`$, in order |
|---|---|---|---|
| 2, mortality ratio 1000 | $`m=(10,0.01)`$, $`c=(50,0.1)`$, $`d=0.3`$ | 0 to 0.270 and 5.02 to 311 | 0.568, −0.291, 1.05 |
| 2, ratio 5 | $`m=(5,1)`$, $`c=(0,6.475)`$, $`d=0.6458`$ | 0 to 0.170 and 0.484 to 0.863 | 0.0063, −0.0062, 0.0078 |
| 2, ratio 5, equal $`c`$ | $`m=(5,1)`$, $`c=3.0916`$, $`d=0.38784`$ | 0 to 0.109 and 0.320 to 0.527 | 0.0016, −0.0017, 0.0016 |
| 2, ratio 2, equal $`c`$ | $`m=(2,1)`$, $`c=1.50128`$, $`d=0.105776`$ | 0 to 0.0318 and 0.0779 to 0.117 | $`7.1\cdot10^{-6}`$, $`-7.0\cdot10^{-6}`$, $`8.5\cdot10^{-6}`$ |
| 2, ratio 1.5, equal $`c`$ | $`m=(1.5,1)`$, $`c=1.25012667`$, $`d=0.039275`$ | 0 to 0.0127 and 0.0315 to 0.0451 | $`2.9\cdot10^{-7}`$, $`-3.0\cdot10^{-7}`$, $`3.1\cdot10^{-7}`$ |
| 3, equal mortality | $`m=1`$, $`c=(1.119115,0.94075,0.94075)`$, pool share 0.014836 | 0 to 0.0110 and 0.0275 to 0.0391 | $`4.1\cdot10^{-7}`$, $`-4.6\cdot10^{-7}`$, $`4.6\cdot10^{-7}`$ |
| 10, equal mortality | $`m=1`$, $`c=1.64511`$ once and $`0.94377`$ nine times, pool share 0.1341 | 0 to 0.0926 and 0.209 to 0.315 | 0.00024, −0.00024, 0.00033 |
| 2, equal mortality, dispersal not symmetric | $`m=1`$, $`c=(1.119115,0.94075)`$, pool share 0.014836, weights $`(\frac13,\frac23)`$ | as with 3 patches | as with 3 patches |
| 4, equal mortality, **three ranges** | parameters in [certify.py](checks/certify.py) | 0 to 0.0000759, 0.000237 to 0.00492, 0.0745 to 0.0812 | $`7.1\cdot10^{-10}`$, $`-6.9\cdot10^{-10}`$, $`1.6\cdot10^{-7}`$, $`-6.2\cdot10^{-5}`$, $`1.0\cdot10^{-6}`$ |

("Pool share" is explained [below](#exact-statements).)

**Are these all the ranges?** In the two-patch rows with the paper's $`S`$ there are no more, by Theorem 1. In the rows with a common pool $`c`$ takes only two values, so $`\lambda`$ is also the eigenvalue of a system of two patches. The zero count of Theorem 5 then allows at most four crossings. Their number is odd, so there are at most three, hence two ranges. In the row with four patches we only know that a scan of 3000 delays, made by the second referee, shows no further change of sign.

In the first example the population doubles or halves within a few releases. With a delay of 0.05 it grows by 68 percent per release, with 2 it shrinks by 18 percent, with 50 it more than doubles, and with 2000 it is gone at once.

**How big is the effect? Clear only when the mortalities differ a lot.** It shrinks quickly as they approach each other. At the four delays just named, $`\lvert\ln\lambda\rvert`$ is at least 0.19 for mortality ratio 1000. It is about 0.04 at ratio 10 (the example of [simulate.py](checks/simulate.py)), 0.006 and 0.0016 at ratio 5, and minute at ratio 2 and below. In the examples with equal mortality it is minute as well: 0.00024 for ten patches and $`4\cdot10^{-7}`$ for three. Nobody would see that in a real population. There the point is one of principle: equal mortality alone does not force a single switch.

These second ranges also need finely tuned numbers. Near the limits of our theorems they occupy a very narrow range of $`c`$, so a coarse numerical scan misses them.

## The eigenvalue and formula (19)

Let $`g_1,g_2`$ be the factors by which one adult and its young would grow in patch 1 and in patch 2 during one period. Let $`y`$ be the share of the population in patch 1 at the stable distribution, so $`(y,1-y)`$ is the dominant eigenvector: $`S\,\mathrm{diag}(g_1,g_2)\,(y,1-y)^T=\lambda\,(y,1-y)^T`$. Add the two rows. Moving does not change the total, so

```math
y\,g_1+(1-y)\,g_2=\lambda .
```

This is the growth factor of the whole population. The paper says the same after (20): the dominant eigenvalue "determines whether small consumer populations grow". Formula (19) prints $`y\ln g_1+(1-y)\ln g_2`$, an average of logarithms. It is smaller than $`\ln\lambda`$ whenever $`g_1\ne g_2`$. We always take $`y`$ from the dominant eigenvector of (20), as the text after (20) says. The printed formula (18) for $`y`$ has $`d`$ and $`1-d`$ interchanged ([notes](proof.md#6-notes-on-three-printed-formulas)) and would give other numbers. For the first example:

| Delay | $`\ln\lambda`$ (used here) | Formula (19) as printed |
|---|---|---|
| 0.05 | 0.520 | 0.458 |
| 2 | −0.194 | −4.50 |
| 50 | 0.935 | −146.7 |
| 2000 | −15.05 | −6007 |

So a reader who computes (19) finds no second range here. The same is true for the other two-patch examples in the table with symmetric dispersal. **It is not true for every example.** For $`d=0.015`$, $`m=(20,1)`$, $`c=(22.3,1.35)`$ and the delays 0.006, 0.025, 0.12 and 6, both numbers have the signs +, −, +, −:

| Delay | $`\ln\lambda`$ | Formula (19) as printed |
|---|---|---|
| 0.006 | 0.00392 | 0.00392 |
| 0.025 | −0.00365 | −0.00397 |
| 0.12 | 0.0151 | 0.0053 |
| 6 | −3.81 | −5.46 |

These signs are certified by interval arithmetic in [check_formula19.py](checks/check_formula19.py). With $`y`$ from (18) exactly as printed, the third value is negative, so this example has no second range either. We prove no theorem about (19).

## Exact statements

Proofs are in [proof.md](proof.md).

**Definitions.** $`S`$ is an irreducible matrix with entries $`\ge0`$ and column sums 1: it describes who moves where. For $`m_i>0`$, $`c_i\ge0`$ and the delay $`t`$

```math
g_i(t)=e^{-m_it}(1+c_it),\qquad\lambda(t)=\text{largest eigenvalue of }S\,\mathrm{diag}(g_1(t),\dots,g_n(t)).
```

A *window* is a component of $`\{t>0:\lambda(t)>1\}`$. A *crossing* is a $`t>0`$ with $`\lambda(t)=1`$. *Mean c > mean m* means $`\sum\pi_ic_i>\sum\pi_im_i`$, where $`S\pi=\pi`$. In the paper $`c_i=\theta a_i\alpha_i/\beta_i`$, $`S=\begin{pmatrix}1-d&d\\d&1-d\end{pmatrix}`$, and mean c > mean m is the only hypothesis of the conjecture. The mortalities $`m_i`$ may differ there. The one figure on this question has $`m=(0.1,0.1)`$.

**Two patches, the paper's $`S`$, $`0<d<1`$:**

* **At most two windows (Theorem 1).** If $`c_1+c_2>m_1+m_2`$ there are one or three crossings, counted with multiplicity, so at most two windows. If $`c_1+c_2<m_1+m_2`$ there are none or two, so at most one window. With equality there are at most two crossings. Both bounds are attained. The second and third case lie outside the conjecture and are extra information.
* **Which $`d`$ give two windows.** $`\lambda(t)>1`$ if and only if $`d<\delta(t)`$, with an explicit function $`\delta`$ that does not contain $`d`$. If mean c > mean m, there are two windows if and only if $`\delta(t_1)\le d<\delta(t_2)`$ for some $`t_1<t_2`$.
* **A condition for a single switch (Theorem 2).** Let $`T^*_i`$ be the longest delay at which patch $`i`$ alone would persist. Let $`c_1+c_2\ge m_1+m_2`$. If the patch with the larger $`T^*`$ has mortality at least that of the other, there is at most one crossing, and exactly one if $`c_1+c_2>m_1+m_2`$. This contains the case $`m_1=m_2`$.
* **Every ratio above 1 (Theorem 3).** For every mortality ratio above 1 there are parameters with $`c_1=c_2`$, mean c > mean m and $`d<1/2`$ that have two windows. It does not say that all parameters with unequal mortality have them.
* **One peak (Proposition 1).** If $`m_1=m_2`$, $`\ln\lambda`$ has at most one local maximum. If also mean c > mean m, it first increases and then decreases.

**Equal mortality $`m`$, several patches:**

* **One common pool (Theorem 4).** A share $`1-d`$ stays. A share $`d`$ enters a pool and settles in patch $`i`$ with probability $`\pi_i>0`$. So $`S=(1-d)I+d\,\pi\mathbf 1^T`$, and we call $`d`$ the *pool share*. Let $`p`$ be the smallest $`\pi_i`$. There is a single switch for every $`c`$ with mean c > m if and only if
```math
d\ge1\qquad\text{or}\qquad\frac d{1-d}\ge\frac{9\,(1-2p)^2}{32\,p\,(1-p)} .
```
With equal weights, $`S=(1-d)I+dJ/n`$, the second condition is $`d/(1-d)\ge9(n-2)^2/(32(n-1))`$. That is $`d\ge9/73`$, $`3/11`$ and $`2/3`$ for $`n=3`$, 4 and 10. For two patches the pool share is twice the paper's $`d`$.
* **Least number of patches.** At equal mortality a second window needs at least 3 patches if $`S`$ is symmetric, and at least 2 if it is not. Both numbers are attained.
* **Arbitrarily many windows (Theorem 5).** Let $`W(n)`$ be the largest number of windows for $`n`$ patches with equal mortality, symmetric $`S`$ with positive entries and mean c > m. Then $`n-1\le W(n)\le n(n+3)/4`$.
* **A test for symmetric $`S`$ (Proposition 2).** Two inequalities for one vector guarantee a second window for some $`c`$.

**Remark (Proposition 3).** The bound two in Theorem 1 belongs to the special form of $`g_i`$. For general smooth survival curves with concave logarithm, two patches can have any number of windows.

**What rests on what:**

| Statement | Basis |
|---|---|
| Theorems 1 to 5, Propositions 1 to 3 | Proved by hand in [proof.md](proof.md), read by two AI referees. The identities are also checked symbolically ([check_algebra.py](checks/check_algebra.py)). |
| The signs of $`\lambda-1`$ in the nine examples | Exact arithmetic: [certify.py](checks/certify.py) and [certify2.py](checks/certify2.py), two methods without common code. Both referees certified the nine examples as well, with their own programs that are not published here. |
| The rounded ranges and sizes in the table | High-precision floating point ([check_sizes.py](checks/check_sizes.py)) |
| Random tests of Theorems 1, 2, 4 and Proposition 1; the construction of Theorem 5 for $`n=3,4,5`$; the simulation of the full model | Floating point. No proof uses them. |
| At most $`n-1`$ windows, in particular two for $`n=3`$ | **Not proved.** Numerical evidence for $`n=3`$ only, see [CONJECTURES.md](CONJECTURES.md). |

## Why it works

**The idea to take away: a mixed population listens to different patches at different delays.**

Look at the first example. Patch 1 is rich but deadly: $`c=50`$, $`m=10`$. Patch 2 is poor but safe: $`c=0.1`$, $`m=0.01`$. With a very short delay the rich patch pays. An adult there leaves many young before it dies, and it carries the whole population.

With a delay of 2 nearly all adults in patch 1 are dead at the time of release. Patch 2 is safe, but at $`t=2`$ an adult there has collected only 0.2 young. That does not make up for the 30 percent that leave for patch 1 and are lost. So the population shrinks.

With a delay of 50 an adult in patch 2 has collected 5 young, and about 60 percent of the adults are still alive. Now patch 2 alone carries the population, in spite of the loss. After 2000 units everybody is dead. So there are two different ways to survive, and a gap between them.

**Why equal mortality closes the gap for two patches.** The gap needs a patch that comes into its own late. It must lose adults slowly, or the late gain never arrives. If mortality is equal, the patch with more food is better at every delay. The other one is only a drain, and the drain gets worse with time in a way that can be computed: a certain quantity $`Z(t)`$ is always increasing, and $`\lambda>1`$ means $`dZ<1`$. An increasing quantity passes a level only once. The same computation works whenever the patch that tolerates the longer delay has at least the mortality of the other.

**Why never three ranges for two patches.** The condition $`\lambda=1`$ can be turned into the zeros of one function $`f(t)`$. Its second derivative changes sign at most twice, so $`f`$ has at most four zeros. One of them is at $`t=0`$ or is excluded by parity. That leaves three crossings, hence two ranges.

**Why more patches allow more ranges.** With weak dispersal, short delays matter most. Then only one question remains: how much does a population gain by gathering in its better patches, at each time scale? Different groups of patches can have their best moment on different time scales. Adding one more patch, linked very weakly, adds one more scale. Each new scale brings one more peak and one more gap. That gives $`n-1`$ ranges for $`n`$ patches.

## Credit

* **The model and the conjecture** are from Sebastian J. Schreiber, *Coexistence and extinction in flow-kick systems: An invasion growth rate approach*, [Journal of Mathematical Biology 91 (2025), article 50](https://doi.org/10.1007/s00285-025-02283-0), [arXiv:2507.02157](https://arxiv.org/abs/2507.02157), Section 5.3. The paper presents a general theory; this question is one example in it. The author marked the statement as a conjecture, and the paper's Discussion names a closely related question as open.
* **The model without patches** goes back to [Pachepsky, Nisbet and Murdoch 2008](https://doi.org/10.1890/07-0641.1).
* **Known tools:** that growth decreases with $`d`$ is the reduction principle ([Kirkland, Li and Schreiber 2006](https://doi.org/10.1137/050628933); [Altenberg 2012](https://doi.org/10.1073/pnas.1113833109)). The count of zeros in the upper bound of Theorem 5 is classical. So are the perturbation of a simple eigenvalue and the kind of moment bound used for Theorem 4.
* **Who did what here.** An AI agent (Claude) wrote the proofs. Two fresh AI referees (Claude) read them. A separate AI audit looked for prior work. An AI session built this page, wrote certify2.py, check_sizes.py and check_formula19.py, and extended the other programs. No human has read any of it.

**We have not found an earlier answer to the question.** The search was limited. Details are in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* Everything concerns a small population, where $`\lambda`$ decides. For the paper's two-patch model Schreiber proves that this also settles the long run: persistence if $`\lambda>1`$, extinction if $`\lambda<1`$. For more patches we claim only the statement about $`\lambda`$.
* The model has constant mortality and a constant supply of food. All patches release at the same time. In the paper's formulas the share $`d`$ applies to adults and young alike.
* Theorem 4 needs a common pool. Ring and lattice dispersal are open.
* The two-patch bound needs the paper's symmetric $`S`$. For two patches with other dispersal and unequal mortality we have no bound of two.

## Running the checks

From this folder, run `bash verify.sh`. It takes about one minute, one job at a time, within 3 GB of memory and without network. It needs Python 3 with numpy, sympy and mpmath. `bash verify.sh full` adds the simulation and one run of the search behind CONJECTURES.md, about three minutes in all.

| Command | What it checks |
|---|---|
| `python3 checks/certify.py` | The nine examples, exact fractions, a pivot test. Standard library only. |
| `python3 checks/certify2.py` | The same nine, another method: bounds from a positive test vector. Standard library only. |
| `python3 checks/check_sizes.py` | The rounded ranges and sizes in the table |
| `python3 checks/check_formula19.py` | Both tables on formula (19), and the comparison in 6000 random cases |
| `python3 checks/check_algebra.py` | The identities of the proofs and of the notes on printed formulas |
| `python3 checks/check_theorems.py` | Random tests of Theorems 1, 2, 4 and Proposition 1 from the definition; structured tests just below and above the threshold of Theorem 4 |
| `python3 checks/check_hierarchy.py` | The construction of Theorem 5 for $`n=3,4,5`$ |
| `python3 checks/simulate.py` | The full model with food and consumers, started from low density |
| `python3 checks/limit_climb.py 3 1 20` | The search for three windows with $`n=3`$ (finds none; also for 4 and 5, where it finds them) |

`verify.sh` also feeds in altered statements that must be rejected. Among them are a wrong dispersal value, a matrix that is not irreducible, the bound 2 instead of 3 in Theorem 1, the reversed condition in Theorem 2, and the constants 8 and 10 instead of 9 in Theorem 4. The outputs are in the `.log` files next to the programs.

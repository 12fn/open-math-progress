# For which heating does a steady state beat every chaotic motion in the Lorenz system?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** Written by one AI agent, then attacked by a separate AI referee (Anthropic Claude). The first referee read everything, rebuilt the Lean files, and used its own programs for the ten certificates and for the periodic orbit. It found no error in a proof. It asked for three corrections, and a separate check of earlier work asked for several credits. All are applied. The first referee has not read the corrected text. **Re-checked on our other machine by a separate AI session** (also Claude): it read the corrected text, checked the ten certificates and the periodic orbit with programs of its own, and found no wrong statement and no gap. It asked for two small corrections, now applied. It also rebuilt the Lean files. It opened none of the sources. **Lean checks only part of this:** the bound and its sharpness for $`1<r\le71/2`$.

**At the classical parameters $`\sigma=10`$, $`\beta=8/3`$, no motion of the Lorenz system has a larger long-time average of $`x^2z`$ than the two steady states, for every $`r`$ with $`1<r\le35.5`$. For every $`r\ge35.8645`$ this is false: a periodic motion does better.** In between it is open. David Goluskin conjectured the bound at the standard value $`r=28`$ (2018). **That case was claimed first by Yue Ma** (problem [PC-90417](https://openrsi.foundation/openrsi-physics/commons/p/PC-090417/), 19 December 2026), and we claim nothing new there. New here, as far as we found, are the other values of $`r`$ above 12 and the explicit threshold for failure.

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

In 1963 Edward Lorenz studied three equations, a very simplified model of a fluid that is heated from below:

```math
x'=\sigma(y-x),\qquad y'=rx-y-xz,\qquad z'=xy-\beta z .
```

The number $`r`$ says how strongly the fluid is heated. At $`r=28`$ the motion is chaotic. Two runs that start almost alike soon look completely different, so nobody can predict $`x`$, $`y`$ and $`z`$ far ahead.

**Averages are different.** Follow one motion for a very long time and average some quantity along the way. The result usually settles down, and most runs give the same value. Such a *time average* is what one would measure in practice. But some special motions have other averages, for example steady states and periodic motions that are too unstable to be seen. So one asks for a bound that holds for every motion.

**Why a steady state can give the best bound.** For $`r>1`$ the system has two steady states with $`z>0`$. There nothing changes, so the time average is just the value at that point. For the quantity $`x^2z`$ this value is $`\beta(r-1)^2`$. No upper bound can be smaller than that. If we can prove that $`\beta(r-1)^2`$ is an upper bound for every motion, it is therefore the best possible one. It is called *sharp*, and the steady states attain it.

**An example.** At $`r=28`$ the steady states are at $`x=y=\pm\sqrt{72}`$, $`z=27`$. So $`x^2z=72\cdot27=1944`$ there. An ordinary chaotic run gives an average of about 1880, which is less. The bound says that no motion whatever averages more than 1944.

**What happens for stronger heating.** One periodic motion, a loop that visits both sides in turn, has an average that comes closer to the steady value as $`r`$ grows, and then overtakes it:

| $`r`$ | steady states | this periodic motion | ratio |
|---|---|---|---|
| 28 | 1944 | 1881.3 | 0.96777 |
| 32 | 2562.7 | 2529.5 | 0.98705 |
| 35 | 3082.7 | 3074.8 | 0.99746 |
| 36 | 3266.7 | 3267.9 | 1.00038 |
| 40 | 4056 | 4096.9 | 1.01008 |
| 100 | 26136 | 27422 | 1.04921 |

The entries are averages of $`x^2z`$, rounded, in floating point. The table is an illustration. The statements below are proved.

## Exact statements

For a trajectory let $`\mathrm{mean}(x^2z)=\limsup_{T\to\infty}\frac1T\int_0^Tx(t)^2z(t)\,dt`$. "The bound" is

```math
\mathrm{mean}(x^2z)\le\beta(r-1)^2\quad\text{for every trajectory.}
```

**Main result ($`\sigma=10`$, $`\beta=8/3`$; Theorems 2 and 4).**

| $`r`$ | the bound | how it is shown |
|---|---|---|
| $`1<r\le35.5`$ | true, and sharp | exact certificates in rational numbers, and a Lean proof |
| $`35.5<r<35.8645`$ | **open** | numerically it changes near 35.86448 |
| $`r\ge35.8645`$ | **false for every such $`r`$** | one periodic orbit, followed with safe rounding up to $`r=\infty`$ |

The exact threshold in the last row is $`1028682470881/28682470881=35.86449979\ldots`$ The author had proved failure from 35.8683 on. The referee found the better threshold with a separate program. The author's program, given one more box of data, confirms it. A third program, written for the check on our other machine, confirms it too.

**When is the maximum attained (Theorem 3)?** Let $`1<r\le35.5`$. The averages of $`x^2z`$ over times $`T_n\to\infty`$ tend to $`\beta(r-1)^2`$ exactly when the fraction of time that the trajectory spends away from the two steady states tends to 0. No nonconstant periodic orbit attains the maximum.

**Two consequences of earlier work.**

* **Small $`\sigma`$ (Remark 1).** If $`\sigma\le1`$, the bound holds for all $`\beta>0`$ and $`r>1`$. This is a short corollary of an identity of Goluskin and a bound of Malkus.
* **Strong heating, other parameters (Corollary 5).** For every $`\beta>0`$ let $`\sigma^*(\beta)`$ be the unique root $`\sigma>(2\beta+1)/3`$ of the equation $`c\bar Z=1`$ in [Section 6 of the proof](proof.md#6-corollary-5-large-r-for-general-parameters). Then $`\sigma^*(\beta)>\beta+1`$, and for every $`\sigma>\sigma^*(\beta)`$ the bound fails for all sufficiently large $`r`$, on an open set of initial conditions. For $`\sigma\le\beta+1`$ the bound holds for every $`r>1`$, see [our page on general $`\sigma`$ and $`\beta`$](../lorenz-mean-stability-range/README.md). For $`\beta+1<\sigma\le\sigma^*(\beta)`$ we do not prove it for every $`r>1`$ (Conjecture 3). Numerically $`\sigma^*(8/3)\approx4.076`$. This follows from the periodic orbits and averages of Ovsyannikov, Rademacher, Welter and Lu (2023) with Goluskin's identity. Only the worked-out threshold is ours.

## Why it works

**The bound.** Take any smooth function $`V(x,y,z)`$. Along a bounded motion the average of its rate of change is 0. So one may add $`dV/dt`$ to $`\beta(r-1)^2-x^2z`$ without changing the average. If $`V`$ can be chosen so that the sum is never negative, the bound follows. We give such $`V`$ for ten intervals of $`r`$ that cover the whole range. In each case the sum is written as a sum of squares, with rational numbers only. A computer checks this exactly, without rounding.

**The failure.** The periodic orbit is found numerically. A contraction argument with safe rounding then proves that a true periodic orbit lies very close by, for all $`r`$ in a whole interval at once. In suitable units the equations stay regular as $`r\to\infty`$, so eleven such intervals reach from 35.8645 to infinity. On all of them the average of $`x^2z`$ is above $`\beta(r-1)^2`$.

At $`r=470/19\approx24.74`$ the steady states lose their stability. There every proof of the first kind becomes degenerate ([Section 4](proof.md#4-proposition-every-certificate-is-degenerate-at-the-hopf-value)), so that interval needs special care.

## What Lean proves and what it does not

The theorem `LorenzMean.isGreatest_mean_x2z_full` says: for $`\sigma=10`$, $`\beta=8/3`$ and every real $`r`$ with $`1<r\le71/2`$, the number $`\beta(r-1)^2`$ is the greatest long-time average of $`x^2z`$ over all solutions, and it is attained. Boundedness and averaging are proved too. It uses no `sorry` and no `native_decide`, only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

**Not in Lean:** the equality cases, the failure for $`r\ge35.8645`$, the case $`\sigma\le1`$ and Corollary 5. The failure rests on the Arb library for safe rounding, two programs, and a proof on paper.

## Credit

* **The conjecture, the method and the identity:** David Goluskin, [*Bounding averages rigorously using semidefinite programming: mean moments of the Lorenz system*](https://doi.org/10.1007/s00332-017-9421-2), *Journal of Nonlinear Science* 28(2) (2018), 621–651, [arXiv:1610.05335](https://arxiv.org/abs/1610.05335). The paper calls the bound on $`x^2z`$ "conjectured", and proves it up to a factor of 1.0000003 at $`r=28`$. It also reports that "at some different values of β and σ" simple functions $`V`$ gave sharp bounds. The identity that expresses the average of $`x^2z`$ through those of $`z`$ and $`z^2`$ is in its Appendix B.
* **$`r=28`$:** Yue Ma, [PC-90417](https://openrsi.foundation/openrsi-physics/commons/p/PC-090417/), 19 December 2026. The page says that an exact certificate proves the bound. We have not read the certificate.
* **$`r\le12`$** follows from J. P. Parker, [*The Lorenz system as a gradient-like system*](https://doi.org/10.1088/1361-6544/ad68bb), *Nonlinearity* 37(9) (2024), 095022: every trajectory then tends to a steady state.
* **Failure for all large $`r`$** follows from I. Ovsyannikov, J. D. M. Rademacher, R. Welter and B. Lu, [*Time averages and periodic attractors at high Rayleigh number for Lorenz-like models*](https://doi.org/10.1007/s00332-023-09933-x), *Journal of Nonlinear Science* 33(5) (2023), article 73. They build on Sparrow and Swinnerton-Dyer.
* **The average of $`z`$** is at most $`r-1`$: Malkus (1972), see also Souza and Doering (2015).
* **The threshold 35.8645** is the referee's.

The search was limited, and we do not claim to be first. Details are in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* The interval $`35.5<r<35.8645`$ at $`\sigma=10`$, $`\beta=8/3`$ is open.
* For $`\sigma>1`$ and other parameter pairs, this page shows only the failure for large $`r`$ and a weaker bound, larger by the factor $`(1+\sigma)^2/(4\sigma)`$. [Another page](../lorenz-mean-stability-range/README.md) proves the bound itself for $`\sigma\le\beta+1`$ and every $`r>1`$, and in some ranges with $`\sigma>\beta+1`$ for $`r\le r_H`$.
* Theorem 4 does not say which trajectories maximise the average once the bound fails. Numerically the orbit of Theorem 4 is unstable for $`r`$ below about 313, so near $`r=36`$ typical trajectories do not show the violation. Theorem 4 needs only that the orbit exists.
* The Lorenz equations are a very rough model. Nothing here is a statement about a real fluid.

## Running the checks

From this folder, run `bash verify.sh`. It takes about a minute. The exact check of the bound needs only Python 3. The rest needs numpy, scipy, sympy and python-flint, and is skipped with a message if they are missing. To use another Python, set `PYTHON`.

| Command | What it checks |
|---|---|
| `python3 checks/check_sos.py checks/cert/[A-J].json` | Theorem 2 and the algebra for Theorem 3, in exact rational arithmetic. Standard library only. |
| `python3 checks/check_orbit.py checks/cert/orbit.json 0.169359` | Theorem 4, with safe rounding in python-flint. |
| `python3 checks/check_hopf.py` | The symbolic algebra of Sections 4 and 6, with sympy. |
| `python3 checks/altered.py` | Damaged certificates, for example one number changed by $`10^{-30}`$, must be rejected. |
| `python3 checks/shoot.py` | The table above and the crossing near 35.86448, in floating point. An illustration, written by the session that built this page. |

Three longer checks are not part of `verify.sh`:

* `bash lean/run.sh` compiles the Lean proof, in about 15 minutes. It needs Lean 4.33.1 and a project with Mathlib. Set `FC` to its folder.
* `python3 checks/mutation_test.py checks/cert` damages the certificates in 135 ways. All must be rejected. It takes a few minutes.
* The files in `audit-opus/programs/` are the referee's. `sos.py ../../checks/cert` checks the ten certificates again. `val.py` proves Theorem 4 again, and takes about five minutes on many cores. Run them inside that folder.

The referee report uses the numbering of the earlier draft: its Theorem 1 is now Remark 1, and its Theorem 5 is now Corollary 5. The programs in `checks/numerics/` (they need cvxpy) are floating-point evidence for the [open questions](CONJECTURES.md) only.

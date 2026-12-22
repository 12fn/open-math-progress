# The best quadratic heat-transport bound for an eight-mode convection model

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** The proof was found and written by an AI agent (Anthropic Claude) and attacked by a separate AI referee session from the same vendor. The referee found the main theorem correct and asked for seven corrections: wrong equation numbers, three wrong descriptions of the paper, one gap in a side claim, and two small omissions. All are applied. **Re-checked on our other machine by a separate AI session** (also Claude): it read the corrected text, derived the model itself, compared the theorem with its own solver, and found no error in the mathematics. It asked for small corrections, which are applied. That session had no network, so it did not check the source paper, the quotations or the prior work. One further AI session also read the whole proof and compared the theorem with its own solver. **Lean checks the core of the main theorem, not everything**, see below.

**For HK8, a system of eight equations that imitates a fluid layer heated from below, we give the best upper bound on heat transport that a quadratic auxiliary function can prove, in the one parameter regime where no formula for it was known.** Olson, Goluskin, Schultz and Doering (2020) had reduced this problem to two unknowns and saw numerically that nothing seemed to be lost. We prove that nothing is lost, and solve the reduced problem in terms of one root of a quartic.

**This is not the true maximum of HK8, and it says nothing about a real fluid.** It is the exact limit of one method of proof.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Heat a layer of fluid from below. If the heating is weak, heat only seeps through. If it is strong, the fluid starts to move and carries more heat. The ratio of the total heat flow to the flow by seeping alone is the *heat transport* $`N`$. It is 1 without motion.

The full equations are hard, so one also studies small models that keep only a few patterns of motion. HK8 keeps eight. Its parameters are

* $`R`$, the strength of the heating (Rayleigh number),
* $`k`$, which sets the width of the rolls (wavenumber),
* $`\sigma`$, a property of the fluid (Prandtl number).

**What is bounded.** Solutions of HK8 can be steady, periodic or chaotic. We want a number $`U`$ such that the long-time average of the heat transport is at most $`U`$ for *every* solution.

**How such a bound is proved.** Choose a function $`V`$ of the eight variables. Along a solution, the average rate of change of $`V`$ is zero, because $`V`$ stays bounded. So one can add that rate to the heat transport without changing its average. If the sum is at most $`U`$ at every point of space, the average is at most $`U`$, and no equation had to be solved. $`V`$ is called an *auxiliary function*.

**Why quadratic ones matter.** A better $`V`$ gives a better bound. For $`V`$ of high degree the search is a large computation for one choice of $`k,\sigma,R`$ at a time. For quadratic $`V`$ one can hope for a formula that holds for all of them. The older "background method" of fluid dynamics corresponds to special quadratic $`V`$. So it is useful to know exactly how far quadratic ones reach.

## The theorem

Write $`L_1=(k^2+1)^3/k^2`$ and $`L_2=(k^2+4)^3/k^2`$. Convection starts at $`R=L_1`$. The paper defines a wavenumber $`k'\approx1.00319`$ and a threshold $`R'(k)`$ in its Eq. (39). The open regime is $`k>k'`$, $`R>R'(k)`$. Appendix D of the paper says about it (p. 34):

> Numerical solutions of (D.5)–(D.7), obtained using the Mathematica function NMinimize, agree with numerical solutions to the full SOS optimization problem for various parameter values in this regime, suggesting the assumptions (D.2)–(D.3) leading to this simpler minimization problem are not overly restrictive. However, we have not been able to derive an analytical solution to (D.5)–(D.7) that is simple enough to be useful.

Equation numbers are those of arXiv v2. Let

```math
r=\sqrt{\frac{5k^2-4}{5k^2+11}},\qquad \rho=\sqrt{\frac{L_2}{L_1}},\qquad
u=\frac{r(r+m\rho)}{r^2+m},\qquad v=\frac{r+m\rho}{\rho(r^2+m)} .
```

**Theorem.** For every $`k>k'`$, $`R>R'(k)`$ and $`\sigma>0`$, the smallest upper bound on the mean heat transport that a polynomial $`V`$ of degree at most 2 can prove is

```math
U_2^*=1+\frac{2(1+m)^2\bigl[1-(L_1/R)\,u(2-u)\bigr]}{1+2m-m^2},
```

where $`m`$ is the unique number in $`(0,1)`$ with

```math
R=L_1\,\frac{(1+2m-m^2)\,\rho^2v(2-v)-(m^2+2m-1)\,u(2-u)}{2(1-m^2)} .
```

* **The reduction loses nothing.** $`U_2^*`$ is also the minimum of the paper's reduced problem (D.5)–(D.7).
* It does not depend on $`\sigma`$. It is the same whether the method asks for a sum of squares or only for a nonnegative polynomial.
* As $`m`$ runs from 0 to 1, $`R`$ increases strictly from $`R'`$ to infinity. So the whole curve can be drawn from two explicit expressions in $`m`$. For given $`R`$, $`m`$ is the only root in $`(0,1)`$ of an [explicit quartic](proof.md#1-statement).

**Example: $`k=2`$, $`R=147`$.** Here $`L_1=31.25`$, $`L_2=128`$ and $`R'\approx73.39`$. The theorem gives $`m\approx0.527666`$ and

```math
U_2^*\approx3.0977782940 .
```

The paper's explicit bound (D.1) gives about 3.2326. More values for $`k=2`$:

| R | m | best quadratic bound | explicit bound (D.1) |
|---:|---:|---:|---:|
| 100 | 0.242358 | 2.502510 | 2.622577 |
| 147 | 0.527666 | 3.097778 | 3.232598 |
| 500 | 0.891090 | 4.391293 | 4.439201 |
| 5000 | 0.990088 | 4.938097 | 4.942947 |

## The complete picture

With this, the best quadratic bound is known for all $`k`$, $`R`$ and $`\sigma`$. It never depends on $`\sigma`$.

| Regime | Best quadratic bound | Who proved what |
|---|---|---|
| $`R\le L_1`$ | 1 | The paper: the bound, because the state without motion attracts everything below $`L_1`$, which also shows that it is sharp. We: an explicit quadratic $`V`$ for $`R<L_1`$. At $`R=L_1`$ the value 1 is approached but not attained. |
| $`L_1<R\le R'`$ | $`3-2L_1/R`$ | The paper: everything. Souza and Doering (2015) had proved the bound for $`R\le\sqrt{L_1L_2}`$. It is sharp, attained by steady states. |
| $`R>R'`$ and $`k\le k'`$ | formula (49) of the paper | The paper: the bound, and numerical evidence that it is the best. We: that no quadratic $`V`$ does better. |
| $`R>R'`$ and $`k>k'`$ | the theorem above | The paper: the weaker bound (D.1), due to Souza and Doering, the reduction to two unknowns, and numerical evidence that it is exact. We: that it is exact, and its solution. |

In the first two regimes the bound equals the true maximum of HK8. In the last two the paper reports numerically that $`V`$ of higher degree gives lower bounds.

Three further results for the last regime, all in [section 8](proof.md#8-consequences) of the proof:

* (D.1) is beaten at *every* point of it. The paper saw this numerically at many points.
* For large $`R`$ the bound tends to 5, as the paper already states. We add the next term, of order $`1/R`$.
* No formula using only the four operations and square roots of $`k`$, $`R`$ and rational constants gives the bound throughout. The formulas in the other three regimes are of that kind.

A [remark](proof.md#9-remark-what-symmetry-does-and-does-not-remove) at the end of the proof looks at a side question about symmetry. It was proposed by the referee, corrected by one more AI session, and then read and recomputed by a second AI referee session.

## Why it works

*No $`V`$ can do better.* Every admissible $`V`$ makes a certain polynomial nonnegative everywhere. We evaluate that polynomial at a suitable point, averaged over the symmetries of the model. The point is chosen so that all unknown coefficients of $`V`$ cancel. What is left is a lower bound for $`U`$ alone, one for each value of $`m`$.

*Some $`V`$ does as well.* At the best $`m`$, which is a root of the quartic, we write down $`V`$, and the polynomial becomes a sum of five squares.

## What Lean proves and what it does not

Lean 4 with Mathlib checks [lean/HK8.lean](lean/HK8.lean). Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

* **Last regime:** starting from the eight equations and an arbitrary quadratic $`V`$, the quartic has a root in $`(0,1)`$. At any such root the stated value is the least bound that a quadratic $`V`$ can prove, with sums of squares or with nonnegativity, and also the least value of the reduced problem.
* **The wavenumber condition** $`k>k'`$ as a polynomial inequality.
* **Third regime:** no quadratic $`V`$ gives less than (49).

**Not in Lean:** that the root is unique, the formula for $`R`$ in terms of $`m`$, the comparison with (D.1), the behaviour for large $`R`$, that (49) is attained, the first two regimes, the statement about square roots, the remark on symmetry, and the step from $`U`$ to time averages of solutions. See [lean/faithfulness.md](lean/faithfulness.md).

## Who checked what

* **The author agent:** the proof, the Lean file, exact certificates at 201 points of the last regime, and 375 deliberately damaged certificates, which are all rejected.
* **The referee:** compared the model and the formulas with the paper, re-derived every section, and minimized over all 44 coefficients of $`V`$ with its own solver, without using symmetry. At 14 points of the last regime the results agree with the theorem to $`10^{-9}`$. It also compared 6 points of the third regime and 7 points with $`R\le R'`$.
* **A further AI session:** read the whole proof and built its own solver from the printed equations. It matches the theorem to about $`10^{-10}`$ at five points $`(k,\sigma,R)`$: (2, 10, 147), (1.5, 3, 60), (1.1, 10, 90), (3, 2, 500), (1.25, 0.5, 200). A sixth run, at (2, 1, 300), did not converge. That was a numerical failure of the solver and tests nothing.
* **The second referee, on our other machine:** derived the eight equations itself, minimized over all 44 coefficients of $`V`$ with a solver of its own (agreement to about $`1.5\times10^{-11}`$), and built the Lean file again.
* **The AI session that built this page:** compared the equation numbers and quotations with arXiv v2, checked the corrections, wrote `other_regimes.py` and `cubic_sectors.py`, and ran the Lean file and the referee's programs again.

All of them are AI systems of the same vendor, so they may share blind spots. No specialist has read any of this.

## Credit

* **The model, the method, the four regimes with their thresholds, the block structure, and the reduced problem** are due to Matthew Olson, David Goluskin, William Schultz and Charles Doering, [*Physica D* 415 (2020) 132748](https://doi.org/10.1016/j.physd.2020.132748), [arXiv:2004.07204](https://arxiv.org/abs/2004.07204).
* **The bound (D.1)** was first proved by Andre Souza and Charles Doering, [*Physica D* 308 (2015), 26–33](https://doi.org/10.1016/j.physd.2015.05.009).
* **What we add**, as far as a limited search shows: the proof that the reduction is exact, its solution, the optimality of (49), and the smaller points named above.

We found no earlier answer, but we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* The result concerns the best bound *from quadratic $`V`$*. It is not the maximal heat transport of HK8 when $`R>R'`$.
* HK8 is a truncated model. Nothing here bounds the heat transport of the full equations or of a real fluid.
* We read the arXiv version of the paper, not the journal version, whose numbering may differ.

## Running the checks

From this folder, run `bash verify.sh`. It takes under a minute. The first part needs only Python 3, and two checks need `sympy`. The Lean step needs `lake` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1. What is missing is skipped, and the script says so.

| Command | What it checks |
|---|---|
| `python3 checks/check_certificates.py` | At 201 points of the last regime, in exact arithmetic: a $`V`$ that proves the upper value, and a certificate that no quadratic $`V`$ beats the lower one. They differ by less than $`10^{-12}`$. |
| `python3 checks/mutation_test.py` | 375 damaged certificates are rejected. |
| `python3 checks/check_no_radical_formula.py` | The finite computation behind the statement on square roots. |
| `python3 checks/other_regimes.py` | The auxiliary functions for the other three regimes, in exact arithmetic: 44 points with $`R\lt L_1`$, 11 values of $`k`$ at $`R=L_1`$, 33 points of the second regime and 15 of the third. |
| `python3 checks/check_identities.py` | The identities in the proof, starting from the eight equations. Needs `sympy`. |
| `python3 checks/cubic_sectors.py` | The remark on symmetry, for every $`k>0`$. Needs `sympy`. |
| `sh lean/check.sh` | Compiles the Lean file and prints the axioms. |

`checks/make_certificates.py` writes the two certificate files again and needs `mpmath`. The checker does not use it.

The programs in `audit-opus/programs/` are the referee's own and are not part of `verify.sh`. They need `numpy`, `scipy`, `sympy` and `mpmath`. `cubic_kernel.py` solves for a generic $`k`$ and three special values, so it does not see the one exceptional $`k`$ of the remark, and item 2 of the referee report does not mention it.

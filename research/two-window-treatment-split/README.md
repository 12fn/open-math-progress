# How should a limited dose be split over many days?

> **Checking status (22 December 2026): AI-generated, read by AI referees only, no human review.** An AI agent wrote the first part (Theorems 1 and 2). A first AI referee (Anthropic Claude) checked it and added Theorem A and Propositions B to D. A second AI referee checked those, and found Theorem A+ and the example with equal weights. Another AI session then read the proof of Theorem A+ line by line, found it correct, and reproduced the example with its own program. It also checked the numbers of Theorem 1 with a separate simulation. **Re-checked on our other machine by a further AI session** (also Claude): it derived every step again and confirmed all theorems and certified numbers with its own interval program. It also found that this page had been wrong about its scope: the second statement fails for equal ratios $`\alpha/\beta`$ too, which we had called open. The page now has its example, whose values we repeated with one more program. That session had no network, so it did not check the source paper or the prior work. All corrections have been applied. **Lean checks only a small part**, see below.

**In a 2022 model of radiation treatment, Meaney, Kohandel and Novruzi conjectured that the best schedule is always "on/off": each day gets the full daily dose or nothing. They also conjectured that the best schedule is never a critical point of the objective. Both statements fail for some values of the model's parameters.** The first fails inside the setup of the paper's own simulations. For the second, there are such values for every choice of weights and every number of days. It also fails for two days with the paper's ratio 3 for both cell types and rates in the paper's ranges, with weights (0, 1).

This is a statement about a mathematical model. It is **not** advice about treating patients.

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [first referee report](audit-opus/AUDIT.md) · [second referee report](audit-opus-2/AUDIT.md)

## In plain words

A tumour contains two types of cells. They compete for the same space, they grow, and cells can change from one type to the other. Radiation kills both types, but not equally well. There is one treatment window per day, a maximum dose per day, and a maximum dose in total. How should the total be divided over the days, so that few cells are left at the end?

Theorem 2.7 of the paper says that one of two things holds for a best schedule:

* **(i)** it is on/off: some days get the daily maximum, the others get nothing; or
* **(ii)** a certain tie occurs between the effects of a little more dose on different days.

In all the paper's numerical experiments the best schedule was of type (i). The authors conjectured that (ii) never happens. That would be useful: one would only have to choose the days.

**Why a split can win.** Suppose one type is sensitive to radiation and the other is nearly immune. A large dose today kills almost all sensitive cells, and the rest of that dose is wasted. By tomorrow some immune cells have become sensitive, and a second dose can reach them. So two medium doses can beat one large dose.

**A small example.** Two days, at most 3 units per day and 3 in total. The parameters are in the ranges used in the paper. The numbers are the total population one day after the start of the second window, as a fraction of the available space.

| Schedule | Population at the end |
|---|---|
| 1.5 and 1.5 | below 0.4562476 |
| 3 and 0, or 0 and 3, or nothing | at least 0.5056340 |

**Why using less can win.** Now suppose that killing the first type mainly makes room for the second, which then grows faster. In that case a large dose does harm in the model. This effect is well known as *competitive release*, and it is not our discovery. What we add is a case where the best dose is small but positive on **every** day, and part of the total stays unused. There the effect of a little more or less dose is zero on every day. Such a point is called a *critical point*.

## Limits, first

* **The counterexamples to the second statement are not the paper's own runs.** Each type has a ratio $`\alpha/\beta`$ that says how strongly it reacts to dose size. The paper's simulations use 3 for both types. With this ratio and rates in the paper's ranges we have a certified example only for two windows and weights (0, 1). For weights (1, 1) our examples need either unequal ratios or rates outside those ranges. For 30 windows with total 60 we have no certified example. A later page proves that suitable coefficients exist there for weights (1, 0) and (0, 1), far outside the paper's ranges: see [When is an on/off schedule optimal?](../dose-splitting-criterion/README.md)
* When both weights are positive, Lemma 2.5 of the paper also fails at these minimizers.
* All certified examples against the second statement have 2 windows. This is not the paper's schedule of 30 windows.
* The authors' reported runs are not disputed. For one set of parameters read from their figures, our own search also ended at an on/off schedule.
* We do not know the exact best schedule for 30 windows in Theorem 1, only that it is not on/off.

## Exact statements

**The model.** The two populations satisfy, with $`j=3-i`$ the other type,

```math
n_i'=\gamma_jn_j+\Big[r_i\Big(1-\frac{n_1+n_2}{K}\Big)-\gamma_i-f_i\Big]n_i .
```

Here $`r_i`$ are growth rates, $`\gamma_i`$ switching rates, and $`K`$ the available space. The loss $`f_i`$ acts only during the windows. A dose $`D`$ has total effect $`\alpha_iD+\beta_iD^2`$ on type $`i`$. There are $`N`$ daily windows, with $`0\le D_i\le D_{\max}`$ and $`\sum D_i\le D_{\mathrm{tot}}=mD_{\max}`$, where $`m<N`$ is a whole number. The objective is $`e=p_1n_1(T)+p_2n_2(T)`$ with weights $`p_i\ge0`$.

**The conjecture.** Remark 2.8 of the paper reads:

> We conjecture that the case ii) of Theorem 2.7 does not happen and therefore a* is not a critical point of e.

### 1. The first clause is false in the paper's own setup

**Theorem 1.** Take growth rates 1/20 for both types, switching rates 29/100 for both, $`\alpha=(9/10,\,1/1000)`$, $`\beta=\alpha/3`$, $`K=1`$, the steady-state start (1/2, 1/2), weights (1, 1), a cap of 3, and any window length up to 1/50 day.

* **30 windows, total 60, as in the paper.** Dose 2 in every window ends below 0.0019640. **Every** on/off schedule ends at or above 0.0022683.
* **2 windows, total 3.** Dose 1.5 in both ends below 0.4562476, and every on/off schedule at or above 0.5056340.

So no best schedule is on/off, and every best schedule is in case (ii). These numbers are for the final time $`T`$ one day after the start of the last window. The conclusion holds for every $`T`$ at or after the end of the last window, which includes the paper's choice, the end of day 31.

This matches section 3 of the paper: $`\alpha/\beta=3`$, the start, the cap, the total, the weights and the ranges of Table 1. The paper does not state its window length, so we cannot say that ours is the same.

**A side example, outside the paper's setup.** Theorem 2 in [proof.md](proof.md) gives two windows of half a day where the split can be proved by hand. The best split there is unique: $`x`$ and $`1-x`$ with $`0.4998720<x<0.4998721`$. Its ratios $`\alpha/\beta`$ are 500 and 1500, and it does not start in a steady state.

In both theorems the conclusion survives small changes of all parameters. In both, the best schedule is not a critical point, so they say nothing against the second clause.

### 2. The second clause is false in general

**Theorem A+.** Let $`N\ge2`$, $`1\le m<N`$, a cap, a window length below one day, $`K>0`$, a time $`T`$ after the end of the last window, and nonnegative weights, not both 0, be given. Then there is a nonempty open set of positive parameters $`(r,\gamma,\alpha,\beta,n(0))`$ for which every best schedule satisfies

```math
0<D_i<D_{\max}\ \text{ for all } i,\qquad \sum_iD_i<D_{\mathrm{tot}} .
```

There all derivatives of $`e`$ are 0, so every best schedule is a critical point.

"There are parameters" is not "for all parameters". In the proof the two ratios $`\alpha/\beta`$ are far apart.

**A certified example with weights (1, 1).** Two windows of 1/50 day, cap and total 3, $`T=31`$, $`K=1`$,

```math
r=(0.04,\,0.34),\quad \gamma=(0.0001,\,0.01),\quad \alpha=(0.003,\,0.5),\quad \beta=(0.3,\,0.0005),
```

and the steady-state start (100/101, 1/101). At the doses (1.05, 1.41) the objective is at most **0.8228776**. On the whole boundary of the feasible set it is above **0.8350**. So every best schedule uses less than the total, on both days. In floating point it is close to (1.034, 1.434).

**A certified example with the paper's ratio 3 for both types.** Weights (0, 1), two windows of 1/50 day, cap and total 3, $`T=31`$, $`K=1`$,

```math
r=(0.15,\,0.34),\quad \gamma=(0.0004,\,0.012),\quad \alpha=(0.3,\,0.99),\quad \beta=\alpha/3,
```

and the steady-state start (30/31, 1/31). All rates lie in the ranges of Table 1. At the doses (1.274, 1.417) the objective is at most **0.0216200**, and on the whole boundary it is above **0.0217500**. So the second clause fails there too. The difference is small, about 1% in floating point.

**When $`T`$ is the end of the last window**, Theorem A+ does not apply. Theorem A in [proof.md](proof.md#64-theorem-a-when-t-is-the-end-of-the-last-window) covers this case, but only for weights near (0, 1).

### 3. What is true

* **Proposition B.** Let all $`r_i,\gamma_i,\alpha_i>0`$, $`\beta_i\ge0`$, $`r_1`$ and $`r_2`$ at most $`\gamma_1+\gamma_2`$, $`n_i(0)>0`$ with $`n_1(0)+n_2(0)\le K`$, and $`n_i(0)\le\gamma_jK/r_i`$. Let $`T`$ be at or after the end of the last window. Then every derivative is strictly negative, for every schedule, and for nonnegative weights, not both 0, the second clause holds. With the paper's steady-state start the last condition on $`n(0)`$ follows from the one on the rates. The paper already asserts the strict inequality, but states no condition on the rates. This is a sufficient condition under which it is correct.
* **Proposition C (a split is forced).** Let $`N=2`$, $`m=1`$, $`\gamma_1=\gamma_2>0`$, $`\alpha_i>0`$, $`\alpha_1\ne\alpha_2`$, a start $`(s,s)`$ with $`0<2s\le K`$, weights (1, 1), and $`T`$ at or after the end of the second window. If $`r_i`$ and $`\beta_i`$ are positive and small enough, no best schedule is on/off. It uses the full total and is not a critical point.
* **Proposition D (on/off is forced).** Let both types have the same $`\alpha>0`$ and the same $`\beta>0`$, with positive switching rates, a positive start with $`n_1(0)+n_2(0)\le K`$, and nonnegative weights, not both 0. If $`r_1`$ and $`r_2`$ are positive and small enough, every best schedule is on/off with exactly $`m`$ full doses. This persists for nearby $`\alpha_i`$ and $`\beta_i`$.

Theorem 2.7 of the paper needs a condition too, such as the one in Proposition B. Its proof uses that a little more dose always lowers the objective. Without this a best schedule can be in neither case: see [section 6.7](proof.md#67-what-this-does-and-does-not-say-about-remark-28) for an example in floating point.

Two side results are in [section 5](proof.md#5-three-remarks) of the proofs. The objective is not convex in general, a point the paper leaves open. Lemma 2.5 of the paper needs an extra condition: with weights (0, 1) there are parameters for which the zero schedule minimizes the model's objective and both derivatives are positive.

## Why it works

*Theorem 1.* If a best schedule is not in case (ii), it is on/off. So it is enough to find one schedule that beats all on/off schedules. There are many of these, but the state after each day can be bounded from below by a short table, using exact fractions.

*Theorem A+.* Let only type 1 react to the square of the dose, and only type 2 to the dose itself, very weakly. Killing type 1 only makes room for type 2, so the best doses are close to zero. But a tiny dose $`D`$ costs an amount of order $`D^2`$ and gains an amount of order $`D`$. So the best dose is not zero on any day.

## Who checked what

* **Theorems 1 and 2:** an AI agent, then the first AI referee, who rederived the one-day bounds, compared them with a separate program and found no error.
* **Theorem A, Propositions B, C, D and the example with weights (0, 1):** the first referee, then the second referee.
* **Theorem A+ and the example with weights (1, 1):** found by the second referee. A third AI session read the proof line by line, found it correct, and reproduced the example with its own program: 0.82287755 at (1.05, 1.41), and the minimum 0.82284352 at (1.03436, 1.43355), in floating point. The AI session that wrote this page read the proof again and wrote one more program, with the same result.
* **The examples with ratio 3 for both types** were found by a further AI referee. Two interval programs certify the one with weights (0, 1), and one program the one with weights (1, 1).
* **The interval program** behind the certified numbers was written by the second referee. Its source was read by two more AI sessions. The last one confirmed all certified examples with its own interval program, with slightly weaker bounds.
* **No human has read any of this.** A reader with little time should start with the one-day bounds in [proof.md](proof.md#2-proof-of-theorem-1), sections 1.3 and 2.1 to 2.3, and with the proof of Theorem A+ in section 6.1.

## What Lean proves and what it does not

Lean 4 with Mathlib checks two parts of the argument for Theorem 1. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

* **The cutoff argument**, for any differentiable objective whose partial derivatives are negative at the minimizer: if some feasible schedule beats every on/off schedule, then every minimizer has the tie of case (ii) and is not on/off.
* **The table for 30 days:** given stated properties of the one-day maps, dose 2 every day beats every on/off schedule.

**Not in Lean:** the differential equation, the step from it to the properties of the one-day maps, the case of 2 windows, Theorem 2, Theorems A and A+, the interval computations, and Propositions B to D. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The model, Theorem 2.7 and the conjecture** are due to Cameron Meaney, Mohammad Kohandel and Arian Novruzi, [*Journal of Mathematical Biology* 85, 51 (2022)](https://doi.org/10.1007/s00285-022-01819-y).
* **The mechanism behind section 2 is known.** It is competitive release, familiar from adaptive therapy ([Gatenby et al. 2009](https://doi.org/10.1158/0008-5472.can-08-3658), [Viossat and Noble 2021](https://doi.org/10.1038/s41559-021-01428-w), [Alvarez and Viossat 2022](https://arxiv.org/abs/2211.17041)). In models of stem cells it appears as the tumour growth paradox ([Hillen, Enderling and Hahnfeldt 2013](https://doi.org/10.1007/s11538-012-9798-x)), and [Bachman and Hillen (2013)](https://doi.org/10.3389/fonc.2013.00052) added radiation to that model. [Carrère (2017)](https://doi.org/10.1016/j.jtbi.2016.11.009) shows that withholding treatment can minimize a weighted final population.
* **What we add**, as far as a limited search shows: the examples against the first clause, the statement that every best schedule can be strictly inside the feasible set in this model, for every $`N`$, $`m`$ and choice of weights, and the conditions in section 3.

We found no earlier answer to Remark 2.8, but we do not claim to be first. On GitHub we ran only a few code searches, and the general web was not searched. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Running the checks

From this folder, run `bash verify.sh`. It needs no network and takes about four minutes. The exact checks for Theorems 1 and 2 need only Python 3. The interval program needs a C++17 compiler. Two floating-point or interval checks need the Python packages `numpy`, `scipy` and `mpmath`. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1. The script says what it skips. `PYTHON` and `CXX` choose another Python or compiler.

| Command | What it checks |
|---|---|
| `python3 checks/verify30.py` | Theorem 1, in exact fractions. |
| `python3 checks/verify.py` | The place of the split in Theorem 2, in exact arithmetic. |
| `python3 checks/mutate.py` | That 32 damaged certificates or altered checkers are rejected. |
| `python3 checks/enclosure.py` | The certified examples of section 2, with the second referee's interval program. Then 8 altered problems and 8 altered programs, which must fail. |
| `python3 audit-opus/critical_interval_check.py 500 1154 1000` | The example with weights (0, 1), with the first referee's interval program. |
| `python3 checks/critical_points.py` | A separate floating-point check of section 2 and of Propositions B, C and D. |
| `python3 lean/run.py` | Compiles the Lean files, checks the axioms, and that 5 altered tables are rejected. |
| `bash verify.sh` | All of the above. |

Not part of `verify.sh`: `checks/integrate.py` integrates Theorems 1 and 2 by another method (about three minutes). `checks/generate.py` and `checks/generate30.py` made the certificates and need not be trusted. `checks/explore.c` and `checks/explore30.c` are random searches, used only in [CONJECTURES.md](CONJECTURES.md). The other programs in `audit-opus/` and `audit-opus-2/` are the referees' own.

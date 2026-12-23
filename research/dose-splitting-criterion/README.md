# When is an on/off schedule optimal in a two-type treatment model?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** One AI agent (Anthropic Claude) wrote the results. A first AI referee (also Claude, in a separate session) read every step of the proofs, found no error in them, and certified the five numerical examples with its own program. This referee asked for seven changes, one of them a wrong constant in a remark. All are applied. **Re-checked on our other machine by a separate AI session** (also Claude): it derived every theorem again and certified the five examples with one more program of its own. It found one sentence about the scope of (C) that was wrong, some imprecise wording and gaps in the tests, all now corrected. It also added the remark on one fixed exchange rate in section 1.2 of the proofs, which one more AI session has read. It opened none of the sources and made no search for earlier work. **One file has a weaker status:** the [one-variable form](one-variable-form.md) was written by the referee and checked by one more AI session. Nothing on this page is in Lean.

This is mathematics about a published model. It is **not** advice about treating people, and nothing here should be read that way.

**In the model of Meaney, Kohandel and Novruzi (2022), without growth and with very short treatment windows, we give an exact condition on the coefficients for some on/off schedule to be optimal for every number of windows, every start and all exchange rates between the two cell types. If the quadratic coefficient $`\beta`$ is the same for both types, the condition is one inequality.** A special case of it follows from a formula known since the 1990s, and the condition may be known in another form. See [Credit](#credit).

**Links:** [proof](proof.md) · [one-variable form](one-variable-form.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md) · earlier page: [How should a limited dose be split over many days?](../two-window-treatment-split/README.md)

## In plain words

The model has two types of cells. One is more sensitive to the treatment than the other, and cells can turn from one type into the other. There are $`N`$ short treatment windows, one per day. There is a largest amount per window, and a limit on the total. The limit is a whole number $`m`$ of full amounts, with $`m<N`$. The model asks for the schedule that leaves the fewest cells at the end.

A schedule is *on/off* if every window gets the largest amount or nothing. The authors saw only on/off schedules in their numerical runs, and conjectured that this is always so. Our [earlier page](../two-window-treatment-split/README.md) has examples where it fails. Here we ask for the border: for which coefficients is on/off optimal, and for which is it not?

Two effects pull in opposite directions.

* **For large amounts:** in this model the effect of an amount $`D`$ grows faster than $`D`$. It is $`\alpha D+\beta D^2`$. A larger $`\beta`$ favours a few full amounts.
* **For smaller amounts:** a large amount removes mostly the sensitive cells. If some of the others have become sensitive by the next window, two medium amounts can do more than one large one. A larger difference between the two values of $`\alpha`$ favours splitting.

The condition says exactly when the first effect always wins.

## The criterion

Let $`L_i(D)=\alpha_iD+\beta_iD^2`$. An amount $`D`$ leaves the fraction $`e^{-L_i(D)}`$ of type $`i`$. In a mixture with share $`w`$ of type 1 it leaves

```math
\varphi_w(D)=w\,e^{-L_1(D)}+(1-w)\,e^{-L_2(D)} .
```

Take no growth and the limit of short windows, in which each window acts as an instantaneous map. Then the statement "for every $`N>m\ge1`$ and all exchange rates, starts and weights, some on/off schedule is optimal" holds **if and only if** for all $`w\in[0,1]`$ and $`0\le x\le D_{\max}`$

```math
\varphi_w(x)\ \ge\ \varphi_w(D_{\max})^{x/D_{\max}} .\qquad\text{(C)}
```

In words: for no mixture is there an amount below the largest one that has more effect per unit, where effect means $`-\ln\varphi_w`$.

This is a condition on the coefficients for **all** exchange rates at once. For one given exchange rate, number of windows and start, (C) is sufficient but not necessary. If only the exchange rate is given, and the number of windows, the start and the weights may be anything, (C) can be necessary too. For equal $`\beta`$ this is so whenever the two exchange rates are equal, at any speed ([remark in section 1.2 of the proofs](proof.md#12-if-c-fails)). An AI referee found this.

## The closed form for equal $`\beta`$

If $`\beta_1=\beta_2=\beta`$, then (C) is the same as

```math
\boxed{\ \beta\ \ge\ \beta^*=\frac{4}{D_{\max}^2}\,\ln\cosh\frac{\lvert\alpha_1-\alpha_2\rvert\,D_{\max}}{4}\ }
```

* **Below the threshold,** for every single pair $`(N,m)`$ there are exchange rates for which no minimizer is on/off, without growth in the short-window limit, and also for small enough growth and window length.
* **At or above the threshold and without growth,** some on/off schedule is optimal for every window length.
* **For all caps at once** the condition becomes $`(\alpha_1-\alpha_2)^2\le8\beta`$. **This part is not new in substance.** It is what the known linear-quadratic-resensitization formula gives, with the same constant 8.

**A worked example.** Let $`\alpha=(2.2,\,0.2)`$, the same $`\beta`$ for both types, two windows, a cap of 2 and a total of 2. Then $`\lvert\alpha_1-\alpha_2\rvert D_{\max}/4=1`$, and the threshold is $`\beta^*=\ln\cosh1=0.4338`$. We take the mixture where the border is reached, $`w=e^2/(e^2+1)=0.8808`$, with total 1, and very fast exchange, so that the mixture is restored between the windows. The entries are the cells left, as a fraction of the start.

| $`\beta`$ | amounts 1 and 1 | amounts 2 and 0 | lower value |
|---|---|---|---|
| 0.3, below the threshold | 0.0209 | 0.0273 | 1 and 1 |
| 0.5, above the threshold | 0.0140 | 0.0123 | 2 and 0 |

With exchange at a finite speed (total rate 5 per day) the first column of numbers becomes 0.0211 and 0.0141, and the order is the same. The numbers are chosen to be easy to follow. They describe no tumour. [worked_example.py](checks/worked_example.py) computes them.

## Exact statements

**The model.** With $`j=3-i`$ the other type,

```math
n_i'=\gamma_jn_j+\Big[r_i\Big(1-\frac{n_1+n_2}{K}\Big)-\gamma_i-f_i\Big]n_i .
```

Here $`r_i`$ are growth rates, $`\gamma_i`$ exchange rates and $`K`$ is the available space. The loss $`f_i`$ acts only in the windows. An amount $`D`$ has total effect $`L_i(D)`$. The $`N`$ windows have length $`\ell`$ and start one day apart. The constraints are $`0\le D_h\le D_{\max}`$ and $`\sum D_h\le D_{\rm tot}=mD_{\max}`$. The objective is $`e=p_1n_1(T)+p_2n_2(T)`$ with weights $`p_i\ge0`$, not both 0. The *steady-state start* is the steady state of the exchange alone.

**Theorem 1.** The criterion above. If (C) fails, there are $`N`$, $`m`$ and exchange rates for which no minimizer is on/off, and this persists for small growth and short windows.

**Corollary 1.** The closed form above, with its three consequences.

**Corollary 2 (unequal $`\beta`$).** Let $`\Lambda=\sqrt2\,(\sqrt{\beta_1}+\sqrt{\beta_2})`$. If $`\lvert\alpha_1-\alpha_2+2(\beta_1-\beta_2)x\rvert\le\Lambda`$ at $`x=0`$ and at $`x=D_{\max}`$, then (C) holds. If $`\lvert\alpha_1-\alpha_2\rvert>\Lambda`$, then (C) fails for all small enough caps.

**Corollary 3 (slow growth).** If (C) holds with a definite margin (for equal $`\beta`$ this means $`\beta>\beta^*`$), then for small enough growth rates and window length every minimizer is on/off with $`m`$ full amounts. How small depends on the other data.

**Theorem 2.** For every $`N>m\ge1`$ there are coefficients ($`\alpha_1`$ large, then $`\alpha_2`$ small) with weights (1,1), ratio $`\alpha_i/\beta_i=3`$ for both types and the steady-state start for which no minimizer is on/off. This answers [a question on the earlier page](../two-window-treatment-split/CONJECTURES.md#4-splits-for-ratio-3-and-every-number-of-windows).

**Theorem 3.** Let $`N\ge2`$ and $`1\le m<N`$. If the end time $`T`$ is later than the end of the last window, then for every common ratio $`\alpha_i/\beta_i`$ there are coefficients, with the steady-state start and weights (1,0) or (0,1), for which the minimizer is unique, all its amounts lie strictly between 0 and $`D_{\max}`$, part of the total is unused, and all derivatives of $`e`$ are 0.

This includes 30 windows with total 60 and ratio 3, the source's schedule. But the coefficients there are far outside the source's Table 1.

**The criterion in one variable.** The share $`w`$ can be eliminated from (C). This is the referee's result. See [one-variable-form.md](one-variable-form.md).

## Five certified examples

For two windows, ratio 3 for both types and the steady-state start, five examples are certified by computation. In each, every minimizer has both amounts strictly between the limits, leaves part of the total unused, and is a critical point. The coefficients are in [section 4 of the proofs](proof.md#4-certified-examples-with-ratio-3-for-both-types).

| Example | Weights | Rates in the ranges of Table 1 | Independent programs |
|---|---|---|---|
| E1 | (1,1) | no | two |
| E2 | (0,1) | yes | three |
| E3 | (1,1) | no | two |
| R1 | (0,1) | yes | three |
| R2 | (1,1) | no | two |

The source uses Table 1 for weights (1,1) and 30 windows, not for this case. R1 and R2 were found by an AI referee of the earlier page.

## Why it works

If (C) holds, look at one window and keep the others fixed. The logarithm of the objective lies above the straight line between "nothing" and "full amount". Do this for all windows. The result is a function that is linear in each amount. Cells that are of one type at one window are more likely to be of the same type at another, and this gives the function mixed differences of one sign. So shifting an amount between two windows, in one of the two directions, does not raise it. After finitely many shifts the schedule is on/off.

If (C) fails for a share $`w`$ and an amount $`x`$, take exchange so fast that the mixture $`w`$ is restored before every window. We may take $`x=D_{\max}m/N`$, since (C) also fails for nearby $`x`$. Then $`N`$ equal amounts $`x`$ leave fewer cells than any on/off schedule with the same total.

For equal $`\beta`$ the worst case is half the largest amount, in a mixture where this amount leaves equally many cells of both types. That gives the closed form.

## What this does not say

* **The criterion is uniform over exchange rates.** For one given exchange rate, number of windows and start, on/off can be optimal although (C) fails.
* **It is for no growth and instantaneous windows.** For windows of finite length we have it only for equal $`\beta`$, and only in the direction that (C) is enough. With growth there is only Corollary 3, without a bound on how slow is slow enough.
* **Growth can change the picture.** The minimizers of Theorem 3 and of the five examples are critical points. In this model, with the steady-state start, that needs a growth rate above $`\gamma_1+\gamma_2`$ ([Proposition B](../two-window-treatment-split/proof.md#71-proposition-b-a-condition-for-the-second-clause)). (C) fails in all five examples, in floating point. That is consistent, but it does not explain why the minimizers of the model leave part of the total unused there.
* **Theorems 2 and 3 say that such coefficients exist.** They do not say that they are typical. Those in the proofs are extreme. We have no certified example for 30 windows.
* **Weights (1,1) with equal ratios:** minimizers strictly inside the limits are certified for two windows only.
* We do not dispute the authors' reported runs.

## Credit

* **The model and the question** are due to Cameron Meaney, Mohammad Kohandel and Arian Novruzi, [*Temporal optimization of radiation therapy to heterogeneous tumour populations and cancer stem cells*](https://doi.org/10.1007/s00285-022-01819-y), *Journal of Mathematical Biology* 85, 51 (2022).
* **The form for all caps recovers a known condition.** The linear-quadratic-resensitization formula of [Hlatky, Hahnfeldt and Sachs (1994)](https://doi.org/10.1016/0025-5564%2894%2990058-2) and [Brenner and coauthors (1995)](https://doi.org/10.1016/0360-3016%2895%2900544-9) lowers $`\beta`$ by half the variance of $`\alpha`$. For two types the variance is at most $`(\alpha_1-\alpha_2)^2/4`$, and this gives $`(\alpha_1-\alpha_2)^2\le8\beta`$.
* **The closest neighbour.** [Kuperman (2019)](https://doi.org/10.1002/mp.13689) derives a necessary and sufficient condition for a related question in a tumour with mixed sensitivity: when do fewer, larger amounts have more effect? As far as the abstract says, that paper compares different numbers of fractions at a fixed effect on normal tissue, with no cap on the total amount. [Kuperman and Lubich (2020)](https://doi.org/10.1002/mp.14343) use nearly the same model of two types with exchange. **We read only the abstracts of these papers. So the criterion may be known in another form.**
* **That splitting can beat a few large amounts in a mixed population is known.** See for example [Hahnfeldt and Hlatky (1998)](https://doi.org/10.2307/3579891).
* **R1, R2 and the one-variable form** are due to AI referees, as said above.
* **The tools are standard:** the FKG inequality, pipage rounding, rearrangement and the constant in Hoeffding's lemma.

More is in [PRIOR_WORK.md](PRIOR_WORK.md), with what we did not check. We do not claim to be first.

## Running the checks

From this folder, run `bash verify.sh`. It takes about two minutes. It needs Python 3 with `python-flint`, `numpy` and `scipy`, and a C++ compiler. If one is missing, it runs the rest and lists what it skipped. It rechecks the five examples, and it gives the programs altered examples, which must be rejected.

| Program | What it does | Kind |
|---|---|---|
| [second_check.py](checks/second_check.py), [test_second_check.py](checks/test_second_check.py) | Certifies all five examples. The tests plant 12 errors in the problems and 18 in the program. | rigorous (ball arithmetic) |
| [tm_check.cpp](audit-opus/tm_check.cpp) | The referee's program. Certifies all five. | rigorous (rounded outward) |
| [edge_enclosure.cpp](checks/edge_enclosure.cpp) | The program of the earlier page. Certifies E2 and R1. | rigorous (intervals) |
| [check_criterion.py](checks/check_criterion.py) | Theorem 1 and Corollaries 1 and 2 on random cases. | floating point |
| [one_variable.py](checks/one_variable.py) | Everything in [one-variable-form.md](one-variable-form.md). | floating point |
| [worked_example.py](checks/worked_example.py) | The table above. | decimal arithmetic |

Not part of `verify.sh`: [check_theorems_ac.py](checks/check_theorems_ac.py), [check_limit.py](checks/check_limit.py) and [float_examples.py](checks/float_examples.py) test Theorems 2 and 3 and the examples in floating point. The other programs in `audit-opus/` are the referee's. [plant_rigor_errors.py](audit-opus/plant_rigor_errors.py) needs `checks/` on the Python path. It calls only the original tests, so it still prints `NOT NOTICED` for the losses of rigour that the referee reported. The tests added since are in `test_second_check.py`, and they notice them.

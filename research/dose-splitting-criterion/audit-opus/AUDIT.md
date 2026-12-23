SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`EXTENSION.md` is now [one-variable-form.md](../one-variable-form.md), and "the base page" is the page [two-window-treatment-split](../../two-window-treatment-split/README.md). The three planted errors that the tests missed are now part of the tests and are noticed.*

# Referee report: dose-splitting criterion

AI-generated (Claude, a separate session acting as hostile referee), 22 December 2026. No human has read it. This is about a published model and is not advice about treatment.

**Result.** I found no error in any proof, and all five examples hold under a third program. One statement outside the proofs is false (Fix 1). The other fixes concern wording and scope, mostly in RESULT.md.

## What I checked

**Source.** I compared the model with a local copy of the bioRxiv preprint, not the journal version. Growth law, exchange, linear-quadratic loss with its time-dependent rate, window centres one day apart, the constraints, m = D_tot/D_max and the 30-window schedule all match. The preprint's Remark 2.8 lacks the second clause that the pages discuss; that clause is quoted from the base page and I did not see it.

**Proofs, by hand, every step.**

* Theorem 1: correct. The path sum, FKG step, multilinear extension, rounding, unused total and the limit for weights with a zero component all hold. (C) is automatic at w = 0 and w = 1. With equality in (C) some on/off schedule is still optimal, and the theorem claims no more. Failure of (C) moves to an interior w and rational x/D_max by continuity.
* Corollary 1: correct. "Every single pair (N,m)" is right: with w chosen so that the worst point is D/2, the schedule of m-1 full amounts, two halves and zeros has a strictly smaller value than on/off. "Every window length" is right because, for equal beta and r = 0, the quadratic loss is the same for both types.
* Corollaries 2 and 3, Theorem 2: correct as stated in proof.md.
* Theorem 3: correct, including existence, uniqueness and distance from the boundary. Lemmas 1 and 2 use only the bound 4 l r2; nothing is left of the false ln r2 plan.

**Reading.** The criterion is uniform: it concerns all exchange rates, starts and weights at once, with no growth and instantaneous windows. For one given exchange rate (C) is sufficient, not necessary. For finite windows only equal beta is proved.

**Certified examples.** My program [tm_check.cpp](tm_check.cpp) (Taylor model in the edge parameter, order 12 in time, explicit remainder, outward rounding) shares no code with the author's two. It certifies all five:

| | value at the point | lower bound on all three edges |
|---|---|---|
| E1 | 0.874998447 | 0.878074 |
| E2 | 0.002841993 | 0.002870 |
| E3 | 0.898738258 | 0.903236 |
| R1 | 0.021619960 | 0.021829 |
| R2 | 0.895786464 | 0.902645 |

In a scratch copy, the author's test file passes, second_check.py certifies all five, and edge_enclosure.cpp certifies E2 and R1.

**Planted errors.** My program refused two bounds above the true edge minimum, a bound below the value at the point, a wrong loss ratio and changed exchange rates. A slightly longer window was still certified, as expected, since it is a nearby true example. For the author's second_check.py I planted five losses of rigour ([plant_rigor_errors.py](plant_rigor_errors.py)). The test file noticed two and missed three: no a priori enclosure, a shortened time interval in it, and a dropped centring error. The program itself does these steps correctly, so this is a gap in the tests, not in the certificates.

**Floating-point tests (not proofs).** [ref_tests.py](ref_tests.py), [limit_test.py](limit_test.py), [window_search.py](window_search.py):

* no disagreement with the closed form or with Corollary 2(a),(b) in 1500 random cases;
* no split better than on/off in 300 cases just above the threshold, with random gaps and a local optimiser;
* (C) fails for all five examples, as RESULT.md says;
* no counterexample to sufficiency of (C) for finite windows with unequal beta (N = 2, m = 1, four searches). A first run showed two, which were instabilities of my integrator and vanished once the rates were capped.
* In the limit problem the early amounts are numerically undetermined for large r2, so floating point tests Lemma 1 only weakly. The lemma rests on its proof.

## Required fixes

Each "replace" text occurs exactly once in the author's file.

### Fix 1. Wrong constant for the size of the amounts (false statement, used in no proof)

In the limit problem the amounts do not approach l r2/q. Balancing the two boundary layers at the end of a window gives u/(l r2) -> v with v(1-(1-q)e^{-qv}) = 1. For q = 0.5 this is 1.3431, not 2; for q = 0.3 it is 1.7183, not 3.33. My floating-point minimiser gives 1.3431 and 1.7183 at r2 = 1e5 ([dose_size.py](dose_size.py)). The author's runs use q = 0.9 or 0.97 at large r2, where v and 1/q are close (1.04 and 1.11 at 0.9), so they could not tell. My balance is not a proof. The order l r2, and so the reason the ln r2 plan failed, stands.

In `proof.md` replace

~~~text
The minimizers grow like $`\ell r_2/q`$ ([check_limit.py](../checks/check_limit.py)).
~~~

with

~~~text
In floating point the minimizers grow like a constant times $`\ell r_2`$ ([check_limit.py](../checks/check_limit.py)).
~~~

In `CONJECTURES.md` replace

~~~text
seem to approach $`\ell r_2/q`$ as $`r_2\to\infty`$. Evidence: floating point (check_limit.py), and a heuristic balance.
~~~

with

~~~text
seem to be asymptotic to $`v\,\ell r_2`$ as $`r_2\to\infty`$ with $`q`$ fixed, where $`v`$ solves $`v\,(1-(1-q)e^{-qv})=1`$. Evidence: floating point for the last window and a heuristic balance (audit-opus/dose_size.py). An earlier version said $`\ell r_2/q`$, which is wrong.
~~~

### Fix 2. Theorem 2 is quoted without "there are coefficients"

As written, item 4 and the table row read as a claim for all coefficients. That is false: at r = 0 with (C), on/off is optimal.

In `RESULT.md` replace

~~~text
4. **No on/off minimizer for every $`N>m\ge1`$** (Theorem 2), with weights (1,1), ratio 3 for both types and the steady-state start.
~~~

with

~~~text
4. **Coefficients without an on/off minimizer exist for every $`N>m\ge1`$** (Theorem 2). For each such pair there are coefficients ($`\alpha_1`$ large, then $`\alpha_2`$ small) with weights (1,1), ratio 3 for both types and the steady-state start for which no minimizer is on/off.
~~~

In `proof.md` replace

~~~text
| Theorem 2 | no on/off minimizer for every $`N>m\ge1`$, ratio 3 allowed, weights (1,1) | 1(c) |
~~~

with

~~~text
| Theorem 2 | for every $`N>m\ge1`$ there are coefficients for which no minimizer is on/off, ratio 3 allowed, weights (1,1) | 1(c) |
~~~

### Fix 3. Scope and quantifiers of the criterion

"Short windows" means the limit l -> 0, where a window is an instantaneous map. For finite windows with unequal beta, that (C) suffices is neither claimed nor proved. The on/off schedule depends on the data, so the data must be quantified first.

In `RESULT.md` replace

~~~text
Without growth and with short windows, some on/off schedule is optimal for every $`N>m\ge1`$, all exchange rates, starts and weights **if and only if** for all $`w\in[0,1]`$ and $`0\le x\le D_{\max}`$
~~~

with

~~~text
Take no growth and the limit of short windows, in which each window acts as an instantaneous map. Then the statement "for every $`N>m\ge1`$ and all exchange rates, starts and weights, some on/off schedule is optimal" holds **if and only if** for all $`w\in[0,1]`$ and $`0\le x\le D_{\max}`$
~~~

In `proof.md` replace

~~~text
2. In the short-window model without growth, some on/off schedule is optimal for all $`N>m\ge1`$, all exchange rates, gaps, starts and weights.
~~~

with

~~~text
2. In the short-window model without growth, for all $`N>m\ge1`$, all exchange rates, gaps, starts and weights, some on/off schedule is optimal (which one may depend on these data).
~~~

### Fix 4. Corollary 1 in RESULT.md: threshold case, growth and "wins"

"Above it" omits that growth must be 0, and that the threshold itself is included. "Splitting wins" omits the regime and reads like a treatment comparison.

In `RESULT.md` replace

~~~text
Below the threshold, splitting wins for every single pair $`(N,m)`$ at suitable exchange rates. Above it, on/off is optimal for every window length.
~~~

with

~~~text
Below the threshold, for every single pair $`(N,m)`$ there are exchange rates for which no minimizer is on/off, without growth in the short-window limit, and also for small enough growth and window length. At or above the threshold and without growth, some on/off schedule is optimal for every window length.
~~~

### Fix 5. Theorem 3 in RESULT.md needs T > t_e

The theorem assumes time after the last window; the summary drops it.

In `RESULT.md` replace

~~~text
For every common ratio there are coefficients, with the steady-state start and weights (1,0) or (0,1), for which
~~~

with

~~~text
If the end time $`T`$ is later than the end of the last window, then for every common ratio there are coefficients, with the steady-state start and weights (1,0) or (0,1), for which
~~~

### Fix 6. E2 and R1 against Table 1

In the preprint, Table 1 is labelled for the minimisation of total cells, that is weights (1,1). E2 and R1 use weights (0,1). For those weights the source samples 0.1 <= alpha_1 <= 1 and 20 < alpha_1/alpha_2 < 100; here alpha_1/alpha_2 is 0.27 and 0.30. The source's schedule also has 30 windows, not 2.

In `RESULT.md` replace

~~~text
E2 (weights (0,1), rates in the ranges of Table 1) by two programs
~~~

with

~~~text
E2 (weights (0,1), rates in the ranges of Table 1, which the source uses for weights (1,1) and 30 windows) by two programs
~~~

In `proof.md` replace

~~~text
E2 and R1 have all rates in the ranges of the source's Table 1, as quoted in the base.
~~~

with

~~~text
E2 and R1 have all rates in the ranges of the source's Table 1, as quoted in the base. The source uses that table for weights (1,1) and 30 windows. For weights (0,1) it samples $`20<\alpha_1/\alpha_2<100`$, which E2 and R1 do not satisfy.
~~~

### Fix 7. Wording that can read like advice

Nothing is addressed to patients and the disclaimers are clear, but these lines speak about treatment and not about the equations.

In `RESULT.md` replace

~~~text
# When does splitting a dose beat on/off dosing? Result
~~~

with

~~~text
# When is an on/off schedule optimal in a two-type treatment model? Result
~~~

In `RESULT.md` replace

~~~text
it does not explain why unused total is best there.
~~~

with

~~~text
it does not explain why the minimizers of the model leave part of the total unused there.
~~~

In `proof.md` replace

~~~text
* Mechanism: a dose also removes type 2, which holds type 1 in check. So too much dose helps type 1, as in competitive release. Each window still gets some dose because type 1 is replenished by switching.
~~~

with

~~~text
* Mechanism in the limit equations (1): the loss $`f`$ also raises $`w`$, which raises the growth rate of $`x`$, so $`x(T)`$ increases again for large $`u`$. Every $`u_h`$ is positive because the source term $`g`$ keeps feeding $`x`$. This describes the equations and says nothing about patients.
~~~

## Suggested, not required

* Add the three missed errors above to test_second_check.py.
* The table in section 4 may add that a referee's third program certified all five examples, so E1, E3 and R2 no longer rest on one program.
* The status lines may be updated: a second AI session has now read the proofs, and no human has.

## Can the criterion be simpler, and does anything read like advice?

Yes: w can be eliminated, leaving a test in x alone. See [EXTENSION.md](../one-variable-form.md). For equal beta the boxed formula is already as simple as I can make it.

No statement addresses patients or gives advice. Fix 7 changes three lines that a hurried reader could take as a claim about treatment.

## What I did not check

* The journal version of the source. The publisher's site returned only the abstract page. bioRxiv's robots.txt returned 403, so I stopped there and used the local copy.
* Novelty and prior work, including whether the criterion is known in another form. I ran only one arXiv query on the source's authors, which returned nothing. No GitHub or Stack Exchange.
* The Lean files and proofs of the base page, beyond the facts used here (1.1 to 1.5, 2.5, 3.1, Proposition B). Nothing under review has a Lean proof.
* One planted error in my own program (dropping the coupling in its error bound) was prepared but not run.
* The compilers, Arb, and the processor's floating-point arithmetic, which I trusted.

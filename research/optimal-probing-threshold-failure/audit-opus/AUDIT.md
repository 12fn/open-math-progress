# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *The report's `proof.md` is now [five-state.md](../five-state.md). The results of [EXTENSION.md](EXTENSION.md) are now in [proof.md](../proof.md). The programs `check.py`, `unroll.py` and `certificate.json` are in [checks](../checks). Passages in square brackets shorten the original.*

The counterexample is correct, and it refutes Conjecture 5 as written for the discounted problem in equation (7). I found no error in proof.md, stability.md, the checkers or the Lean files. The fixes concern scope, one misleading reachability sentence, credit and wording. The work also undersells itself. Three channel states suffice with the paper's own parameters, and two can fail. See EXTENSION.md.

## What I confirmed

**The paper.** I read arXiv:2201.02787v2, including p. 7 as an image.

* The quoted decision rule is accurate. It is the second sentence of Conjecture 5. The first says that after a probe "the optimal sampling policy is a threshold policy on p(C)".
* The model in proof.md matches (7): charging before arrival, age 1 after success, lag 1 after any probe, no age cap.
* The paper puts no condition on the channel beyond a finite Markov chain, and no ordering of its rows. Section VI-C says of "any finite m-state channel model" that "similar results can be obtained there too". So a five-state channel is inside the authors' intended scope. This is a refutation of the conjecture as written, not of a broader reading.
* Conjecture 5 does not say "discounted", although Conjecture 4 does. Section IV sets up only the discounted problem. Average cost remains open, and the author says so.

**The proof, line by line.** The tail 2^{-n}[2(T+n)+2] is right, and equals 13/512 at n=10, T=2. The policy-infimum argument, the savings transform, all seven rows of the slack table, the three strict comparisons and the uniqueness argument are right. In stability.md the Lipschitz constants and the coefficient (1−α)²/[2α(2−α)] are right.

**My own computation.** `vi.py` is written from the paper, and `enclose.py` gives rigorous infinite-horizon enclosures.

| Infinite horizon | wait−probe | skip−send at 1/4 | skip−send at 1/3 |
|---|---:|---:|---:|
| Submitted example | +0.47337 | +0.95833 | −1.58900 |
| p_s=3/10 variant (float) | +0.47238 | +0.95952 | −1.58782 |
| Strictly ordered variant (float) | +0.47758 | +0.96846 | −1.60085 |

These agree with the ten-slot values plus the tail. In exact arithmetic, the strictly ordered variant's rows are stochastic, stochastically increasing, strictly TP2 and reversible.

**Lean and verify.sh.** On a scratch copy the full `verify.sh` passes. All four theorems use only `propext`, `Classical.choice` and `Quot.sound`. For the submitted instance, Lean proves that J solves (7), that J is the limit of value iteration from zero, that the three inequalities are strict, and that no real threshold works at that state. It does not cover the infimum over policies, the ordered variants or stability.md. The prose says this correctly.

**Rejection tests.** Ten of my eleven sabotages were caught (altered data, disabled checks, wrong rows or lag, changed Lean statements, `sorry`). The miss was deleting the "gap exceeds tail" clause from check.py. The shipped mutations never reach that clause, because the equality test fires first.

## Required fixes

**1. RESULT.md, "Statement settled", last paragraph.** The final two sentences leave the wrong impression about scope, and "two-state special case … untouched" is now out of date. Replace from "The two-state model in Section VI-C" to the end of the paragraph with:

[The replacement text is now in README.md, under "Limits".]

**2. proof.md, "Claim and scope", last sentence.** Replace with:

[The replacement text is now in five-state.md. It names the authors' exact two-state parameters.]

Also replace "The two-state Gilbert–Elliott example in §VI-C is a numerical choice." [The new text says that the section claims similar results for any finite m-state channel.]

**3. proof.md, "Data and timing", reachability.** With B=3, a success leaves at most two units, so a full battery at age 1 happens only as an initial condition. The present sentence hides that. Replace "It can even be reached one step from an age-one, full, harvesting state by probing, observing $`s`$, skipping and flipping to dry. No optimality of that prefix is needed." with:

[The replacement text is now in five-state.md, under "Data and timing".]

The last clause is numerical (`extra.py`). Keep the words "value iteration finds".

**4. RESULT.md, add after the Witness table.** The same state refutes part of another conjecture, and the package misses it:

[The new text is now in README.md, item 4, and in proof.md, Section 5.]

This holds for the submitted p_s=1/2, not for the two variants with p_s=3/10.

**5. RESULT.md, "Attribution and limits", first three sentences.** The origin of the example is described in words that mean nothing to an outside reader. [The replacement text is now in README.md, under "Credit".]

**6. PRIOR_WORK.md, first paragraph of "Credit and target".** [New wording for the origin of the example, now in PRIOR_WORK.md under "How this work came about".]

**7. Other leftover wording.** [Four small changes of wording in proof.md and in the first lines of check.py.]

**8.** [This item said which working files should not be published. It also asked that, if the open question on the sharp constant is kept, the bound $`L_*(1/2)\le 8`$ from EXTENSION.md, Section 2, be stated in place of the weaker bound $`297/25`$ from the original example.]

**9. CONJECTURES.md.** "None" is no longer accurate. Replace the file's text.

[The replacement text is now in CONJECTURES.md, item 1.]

## Optional

* Lead with the three-state example. It has three rows instead of five, a half-page hand proof, and the paper's own remaining parameters. Keep the five-state example as the Lean-checked one.
* Add a mutation that reaches the sign and tail tests, for example an i.i.d. channel with a freshly generated certificate that must be rejected for "no reversal".
* The final sentence of the RESULT.md verdict, "No tie convention or choice among optimal policies restores the proposed threshold", is correct and worth keeping.

## What I did not check

* The IEEE journal text. I read only arXiv v2. The published version may word or number the conjecture differently.
* The prior-work searches. I did not re-run them, and my one attempt at a new web search was refused because the session had used its search quota. Whether the two- and three-state examples are new is also unsearched.
* Average cost, beyond uncertified numerics.
* The authors' exact two-state channel, beyond random search and one certified non-reversal at a single state.
* Conjecture 4, beyond a small floating-point scan of four models that found no violation (`extra.py`).
* The Lean kernel, Mathlib, and the claims in PRIOR_WORK.md about third-party pages.

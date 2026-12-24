# Open points and conjectures

> AI-generated, no human review. Nothing on this page is proved unless it says so. The evidence is ordinary floating-point computation. The notation is that of [proof.md](proof.md).

## Open points

**A. Can the paper's own problem with an age limit need four switches?** With births $`=n(0)-n(A)`$ we prove at most four, and at most three if $`pB\le x(A)^3`$ at the best rule. The only possible order for four is leave, fish, leave, fish, leave.

* The AI referee looked at about 17,000 linear programmes and found none with four. This is weak evidence, because in many of them the fished bands were thinner than one grid cell.
* About 3,740 cases with a more exact solver gave none either. The ratio $`pB/x(A)^3`$ never passed 1 there; the largest value was 0.99996.
* The values close to 1 suggest that $`pB\le x(A)^3`$ may hold always. We have no proof.

**B. The tests for one minimum size with the paper's balance.** Theorems 3 to 5 were neither proved nor tested for births $`=n(0)-n(A)`$.

**C. The general growth laws.** We could read only the abstract of Dacorogna, Weissbaum and Arditi (1994). Whether its general problem contains the results of [Section 5](proof.md#5-other-growth-laws) is open to us.

## Conjectures

**1. Fixed food level and fixed lifetime output: once one minimum size fails as the maturity size grows, it stays failed.**

* Evidence: 30,000 random cases, each with a range of maturity sizes. In 9,345 of them there was nothing to compare. In the other 20,655 the property never failed and then held again. In 18,895 it changed exactly once.
* With the birth constant $`r`$ fixed instead, the statement is false: 36 of 5,000 random cases fail and hold again. For the model as a whole a certified example is in [Section 8](proof.md#8-maturity-size-is-not-a-monotone-influence).
* This is the only conjecture here that was tested on purpose with a search for counterexamples.

**2. For birth size 0 the best yield has at most two local maxima over the food level.**

* Evidence: weak. Two maxima were seen, and certified, with birth size 0.01 ([Section 9](proof.md#9-the-food-level)). More than two never appeared in the scans made, but there was no systematic search.

**3. In the setting of Theorem 9 the gain times $`K/M`$ tends to a positive limit as $`K/M\to0`$.** The gain is the best yield divided by the best yield of a single size at any constant rate.

* Proved: the gain is at least $`C/k`$. A matching upper bound is not proved.
* Evidence: one family only ($`\varphi=5`$, $`m=0.5`$, $`h=0.25`$, lifetime output 10).

| $`k=K/M`$ | 1 | 0.5 | 0.25 | 0.125 | 0.0625 | 0.04 |
|---|---|---|---|---|---|---|
| gain times $`k`$ | 1.02 | 0.613 | 0.416 | 0.311 | 0.257 | 0.237 |

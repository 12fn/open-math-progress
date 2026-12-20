# Referee audit: prophet-three-choice (k = 3, realized prophet)

**Verdict: SOUND WITH GAPS.** The finite ceiling claim is SOUND and was independently reproduced. The "exact infimum" claim is a plausible, internally consistent paper proof that survives every numerical attack I tried. It is not formalized and I did not verify it line by line (sections 4 to 6 in particular).

## 1. Model check
The scout (SHORTLIST/NOVELTY item 7) specifies independent (weighted Bernoulli) values, a fixed adversarial order known to the gambler, irrevocable selection of at most 3, and OFF = E[sum of the top 3 realizations]. RESULT.md, proof.md section 1 and Prophet.lean all use exactly this model. proof.md generalizes it to arbitrary nonnegative integrable laws. Sure offers (probability 1) are allowed, and the proof notes they are limits of probabilities below 1.

## 2. Independent recomputation (audit-opus/my_dp.py)
- I used my own exact `Fraction` code. V comes from a generic Bellman DP over all 5,118 offers with state = slots left (0..3), using max(reject, accept). The code does not use the tie-price closed form.
- P comes from a forward DP over the exact distribution of the realized top-3 multiset (16 states), not from capped-count histograms.
- Result: V = 2.27245623983..., P = 3.31624962639..., **V/P = 0.68524884910483928731...**, which lies inside (0.6852488491048, 0.6852488491049). V equals 1 + A + B exactly, as the paper's marginal calculation says. Runtime is 78 s under the 6G cap.

## 3. The exact-infimum claim, what it states
- It is over **all instances**, not just the parametrized family. The claim is that inf V/P over all finite ordered lists of independent nonnegative integrable rewards equals rho = 1/c_*, where c_* is the unique zero of M(c) in eq (1). The same value is claimed for weighted Bernoullis alone, and for weighted Bernoullis under a hidden order with a non-anticipating adaptive adversary. The infimum is approached by a family of instances and is not attained.
- **Upper side (inf <= rho).** This is the limit (4) of the two-block family. It is rigorous: there are explicit binomial-to-Poisson limits, and compactness of the rectangle gives the maximizer. I re-derived (3) and (4) by hand. The mpmath zero of (1) gives rho = 0.6852353730873732553416326..., inside the claimed 1e-23 bracket. A grid over the whole region 0 <= x <= l <= 10 gives the same maximum, so restricting to the rectangle loses nothing.
- **Lower side (P <= c_* V for every instance).** This needs a chain of steps: sorting into increasing order is worst (section 3), piecewise-linear cells and a vertex argument reduce to 4 price levels (section 3), the top block is removed by conditioning on the first success (section 4), concentration inequalities (8) and (9) (section 5), a three-range analytic proof of (7) (section 6), and a reduction from general laws to Bernoullis (section 9).
  - I checked by hand the cell/vertex logic (P linear, V linear per cell, maximum at a cell vertex, at most one tie per block, positive marginals separated). I also checked the section 9 marginal bookkeeping (the clamp update and the rare-offer correction). Both look right.
  - I did not referee the sections 4 to 6 inequalities line by line. I tested them numerically instead (below).

## 4. Their checkers (all run under MemoryMax=6G)
| check | result |
|---|---|
| check_finite.py | Verified, 5118 offers |
| check_roots.py | All auxiliary inequalities; extremum < 0 and > 0 at the two endpoints |
| tangent.py | passed |
| mutate.py | all PASS (originals accepted, corruptions rejected) |
| lean/check.sh | compiles in 8 s, no errors. `ceiling`, `policy_ceiling`, `finite_interval` depend only on propext, Classical.choice, Quot.sound; no sorry or native_decide |
| mutate.py --lean | PASS; the false ceiling 0.68520 is rejected |

## 5. Adversarial numerics against the lower bound (audit-opus/search_lb.py, test_steps.py, test_B2.py)
- 24,000 random small general discrete instances: minimum ratio 0.8527.
- Hill climbs over 3 to 6 Poisson-block instances with free prices and intensities, plus a jackpot: best 0.68575 at N = 150. None is below rho.
- Inequality (7), sup T_c - (3c-4), over arbitrary Bernoulli sums with up to 12+12 trials and large probabilities allowed: max -0.0135. The Poisson-limit grid gives a max of -1.4e-5, which is tight, as expected.
- Sorting claim (increasing weight order minimizes V): 0 violations in 1,600 brute-force permutation tests with n <= 6.
- Searches over the 4-level structure with arbitrary per-offer probabilities and a non-rare jackpot block all drift toward a rare jackpot. Best is 0.6890. None is below rho.

## Issues
| # | location | severity | issue |
|---|---|---|---|
| 1 | proof.md sections 4-6 | **Major (gap, not error)** | The lower bound for the exact infimum is an unrefereed, unformalized paper proof. The jackpot-conditioning step (6) and the concentration step (9) are the most delicate parts. They are numerically corroborated, not verified. RESULT already states this trust level honestly. External review is needed before calling ORdős 59 settled for k = 3. |
| 2 | RESULT "Stronger result", hidden-order clause | Moderate | The hidden-order, adaptive-adversary extension for weighted Bernoullis (section 3, one paragraph) is a short induction sketch. I did not test it. Treat it as a claim, not a result. |
| 3 | Benchmark / ORdős definition | Moderate (scope) | The result is against the realized prophet. If the ORdős OFF means the ex-ante LP benchmark, the ceiling still transfers (LP >= E top-3, so V/LP <= V/P < 0.6853). The exact-infimum statement does **not** transfer. I could not check the ORdős page offline, so confirm the definition before claiming "tight value". |
| 4 | check_finite.py | Minor | It computes online as the closed form 1 + A + B instead of a DP, so on its own it does not check the online optimum. This is covered by the Lean `online` recursion with `optimal`/`attainable`, and by my DP. |
| 5 | proof.md section 2 vs RESULT and faithfulness.md | Minor (doc) | proof.md says Lean proves "the slightly weaker strict ceiling 0.68525". The Lean file also proves `finite_interval` (both 1e-13 endpoints). Update the sentence. |
| 6 | lean/check.sh | Cosmetic | It fails with `lean: not found` unless ~/.elan/bin is on PATH. Document this or use an absolute elan path. |
| 7 | Novelty | Process | An exact k = 3 tight value is far stronger than the scout's target. Per the novelty gate, re-audit before publishing, especially JMZ journal version and follow-ups on k-unit adversarial order against the realized prophet. |

## Bottom line
The finite counterexample is airtight: it is exact rational, reproduced by an independent DP, and kernel-checked in Lean. The claimed exact infimum rho ≈ 0.685235373087373 is correctly specified and its numerical value is confirmed. The upper half is rigorous. The lower half is plausible and survives targeted attacks, but it remains an unreviewed, unformalized argument.

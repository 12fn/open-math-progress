# Conjectures and open questions

*Nothing on this page is proved. AI-generated, no human review.*

Speeds are $`v_1,\dots,v_n`$ from the start of the line. "Stable" means: passes the root test, so the line recovers from small disturbances. The evidence comes from floating-point search programs that are not published here, unless it says otherwise. The two counts marked † are repeated by [check_page.py](checks/check_page.py), the root test only. All items were tested again on 24 December 2026 on lines chosen to be awkward: equal speeds, small whole speeds, and lines close to the edge of the root test.

## Conjectures

1. **Four workers, $`v_1\le v_3\lt v_2\le v_4`$, except $`v_1=v_3`$ together with $`v_2=v_4`$: the line balances from every start.** In the excepted case two roots lie on the unit circle and balance fails (Lemma 2), for example (1, 2, 1, 2). Proved for $`v_1\le\frac89v_3`$ (Theorem 11). Evidence for the rest: all 6,613† such lines with whole speeds up to 20 and no common factor pass the root test and settle. Another 154,120 lines near the excepted corner, or with $`v_1=v_3`$ or $`v_2=v_4`$ exactly, all settle (largest root below 0.99999). Lines still closer to the corner settle so slowly that a run decides nothing.

2. **Four workers, stable and $`v_2\le v_3\le v_4`$: the line balances from every start.** Theorem 14 proves part of this. Evidence: 13,480† lines with whole speeds up to 20 and no common factor, and 255,001 lines near the edge, ties included, without a failure. The same statement for five workers is false, see below.

3. **Largest loss, $`n\ge4`$.** For stable lines, the long-run output of every orbit is above $`(n-1)/2^{n-2}`$ of the best. Evidence: the lowest values found by hill climbing are 0.7502 for $`n=4`$ (bound 0.75), 0.525 for $`n=5`$ (0.5) and 0.366 for $`n=6`$ (0.3125). The family of Theorem 13 stays above the bound in the cases of part (c). The word "long-run" is needed: single short stretches go lower and then recover. Proved only: above $`1/2^{n-1}`$.

## Open questions

* What is the exact set of speeds for which four workers balance from every start?
* Does $`n=4`$ have infinitely many kinds of cycles close to the edge where two complex roots reach size 1? We guessed yes at an earlier stage. The tests give no support: 200,000 lines near that edge gave 10,016 lines with extra cycles, all of period 4 or 5, and 5,559 lines aimed at 15 other oscillation frequencies gave only periods 4 and 5 again.
* For $`n\ge4`$: can a line with a root larger than 1 in size still reach balance from every start?

## Our own guesses that turned out false

* "Any $`n`$, $`v_2\le v_3\le\dots\le v_n`$, stable: balance from every start." False for $`n=5`$: (8, 1, 38, 38, 40) passes the root test and has an exact attracting 3-cycle (Theorem 12). Earlier random lines had all roots below 0.98 in size and missed it.
* "$`n=4`$: balance from every start exactly when stable and $`\min(v_2,v_3)\lt v_1+v_4`$." About 435,000 random lines supported it, all with roots below 0.98 in size. False: (16, 32, 18, 31) has $`18\lt47`$ and an exact 4-cycle. True when $`v_3\ge v_4`$ and $`v_2\ge v_1`$ (Theorem 10).
* "Four workers whose speeds fall at first and end with the largest: stable is enough." False: (33, 28, 4, 48).
* "Stable and last worker fastest is enough." False: (33, 28, 4, 48) and (4, 1, 9, 8, 10).

The lesson: random searches that stay away from the edge of the root test miss these cycles.

# Summary of the second reading

> **This is a summary, written by the AI session that built this page.** The second referee was another AI session (Claude, the same model family) on another machine, on 23 December 2026. It was not given the first referee's report. No human has read it.

**Verdict: [proof.md](../proof.md) sound, [crossing-time.md](../crossing-time.md) sound.** No severe and no medium finding. Conjecture 3.3, as quoted, is proved by Theorems 1 to 3 alone.

## Its own programs

They were written there and are not published here.

* **26 thresholds** for $`\beta`$ from 1.001 to 15, in quadruple precision. They are strictly increasing and agree with every digit of the eight values on this page.
* **Separate rigorous brackets for 21 values** of $`\beta`$ from 1.02 to 5, by convexity (midpoint and trapezoid sums). They are pairwise disjoint.
* **The bound on $`[1,2]`$ certified again** by the same convexity method, all 900 cells. Two bounds with too small a constant were rejected.
* **The order in the gain** at about 20 million points, 15 million of them after the crossing, for 7 feedback functions and 3 histories. No violation.
* **The spiked history** in exact fractions, and the two values of $`P`$ for $`\beta=6`$ (without rigorous error bounds). Same results.
* **The constant $`c(\beta)`$ of Theorem X** for $`\beta=1.5,2,3,4`$: 0.76770, 0.939951, 0.994766, 0.999600.

## Its ten small points, and what we did

| Point | Done here |
|---|---|
| 1. Theorem 1, case (a): the case $`l_2=0`$ was not named | text replaced |
| 2. Lemma 3 and Theorem 3 use $`q(0)`$ at a kink | the value $`q(0)=w`$ is now defined |
| 3. Lemma 4: the induction uses slightly more than was stated | hypothesis completed |
| 4. Lemma 4: say why the limit is the threshold solution | sentence added |
| 5. Theorem 8(b): Euler's number not declared there | text replaced |
| 6. The remark on Proposition 5.3 was not compared with the paper | compared with arXiv version 2 by the session that built this page, and kept |
| 7. An explicit formula for the crossing time | added as the Remark in crossing-time.md, after the same session had re-derived it |
| 8. Status lines out of date | updated |
| 9. $`b_0`$ lies between 1.4 and 1.45, not only below 1.5 | updated in CONJECTURES.md |
| 10. The 900 cells alone do not notice a wrong sign in the integrator | an exact test (the value $`5/24`$) was added to certify_bound.py. The planted error is now rejected, see verify.sh |

It also noted the shorter route to $`g<1`$, which is now in Section 2 of the proof.

The code was right before point 10. The new test guards against later errors. In the original program the planted error was caught only by a separate comparison near the end.

## What it did not cover

* **The paper itself.** The conjecture was taken as quoted to it.
* **Prior work.** Nothing was searched.
* **The programs that need python-flint.** The package was missing there. `certify_bound.py` and `check_history.py` ran with a small stand-in for it, at lower degree and precision. The main part of `certify_dde.py`, `check_threshold.py` and `explore_fixedpoint.py` were read but not run.
* The open points 1 and 3 in CONJECTURES.md.
* The wording changed after its report, the details of the Remark as printed, and `exact.py`.

# Checkpoint, 2026-12-21

**DONE under TARGET.md.** No prior checkpoint was present here. The [paper proof](proof.md) gives $r_k=\rho_k$ for every capacity with the specified realized benchmark and fixed order. [README.md](README.md) states the scalar root, checks and scope. No remaining mathematical reduction to a finite horizon is needed.

## What worked

1. Normalize, move excess to a terminal prize, and round to marginal rows. A uniform threshold's rank goes up on the lower-price part of each rank interval. The exact increment retains the floor label.
2. At each threshold compress the offline count into its mean and a correction proportional to the sum of squared success probabilities. The Poisson Stein calculation in §4 gives a sufficiently small coefficient by bounding the largest drop of the solution of its difference equation.
3. Credit the correction at a positive stop. The promotion cost increases in both variables, so actual promotions cost at least as much as randomized ones. The new statewise finite-trial comparison follows from the reversed-time slope inequality in §6. After crossing a deadline it suffices to control the derivative where the mixture would exceed the original value. The small-slope case in (8)(ii) uses the integrated square-root estimate, including when the preceding state has a very small positive continuation premium.
4. The finite range of scalar constants was certified by exact arithmetic. An explicit two-time Poisson stopping strategy handles every $k\ge100000$. This is a uniform result in the number and laws of the offers. The limiting Bernoulli examples give the other inequality.

## Attempts and limits

* Independent price splitting can change the fourth marginal. The example in [CONJECTURES.md](CONJECTURES.md) explains why it does not prove the result.
* Trying to use the unmodified continuation in each state runs into the positive derivative example of the supplied proof. The supplied diagonal averaging needs a common count law, whereas different thresholds see different past trials. Sorting gives an inequality without solving this by itself.
* Pure mean replacement loses a deficit term. The sum-of-squares correction and its derivative cost have to be controlled together.
* The greedy conditional selection formulation of §3 provides an equivalent test. I did not derive the sharp bound from that test. Exploration of Poisson deadlines and simple stopping schedules guided the estimates. No two-mixed-row optimization was needed after the all-capacity argument succeeded.

## Verification and next steps

All four commands in [README.md](README.md) passed. The required checker [verify.py](verify.py) covers 4 through 99999 using 174 stopping grids. [crosscheck.py](crosscheck.py) gave 108 exact row comparisons and positive numerical margins on every extended grid by separate direct summation. The minimum of those floating-point margins was about $5.33\cdot10^{-6}$. The 15 supplied sharp intervals also rechecked. Lean 4.33.1 with the supplied Mathlib build checked all five printed theorems, with [documented hypotheses](lean/README.md).

I judge the general comparison complete as a paper proof with certified computation. This is a new argument with no outside referee report, and only portions have been formalized. For a fresh audit, concentrate on (4)'s coefficient difference, the deadline crossing in §7, the directed rounding and interval extension in §9, and the independence of the two counts in §5. Further formalization could begin with the Stein recurrence and the first-arrival derivative identities. The limited prior-work screen (unpublished note) left bibliographic uncertainty, including the OpenAlex rate limit and a removed anonymous record. No priority claim.

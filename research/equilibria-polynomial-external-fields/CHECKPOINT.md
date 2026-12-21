# Checkpoint · 21 December 2026

**DONE.** No earlier checkpoint was present in this project. The first session established the full success rule. See [README.md](README.md) for the theorem and verification command. The initial [prior-work check](PRIOR_WORK.md) found the Newtonian generic-tilt overlap and no settlement of the full target. OpenAlex rate-limited the direct citing filters. The individual reference links recovered from the supplied review match the three citation totals. This is a limited search.

## Current state

1. [proof.md](proof.md) gives the direct computation for arbitrary $n,d,p_i,q_i$. Both rows are sections with pole allowance $dL$ at each coordinate infinity, $L=\operatorname{lcm}_i q_i$. At a finite crossing the length is $(p_i-q_i)(p_j-q_j)$. At a single infinity opposite site $i$, the length is $L(d+e_i-1)(p_i-q_i)+(d-h_i)Lp_i$ or the same with $l_i$. At two infinities it is $d^2L^2$. Every boundary intersection is isolated. The covering rank is $Q$, and the residual length divided by $Q$ gives exactly the proposed expression. Varying the two constants proves generic simplicity with the remaining parameters fixed.
2. [continuation.md](continuation.md) gives an independent proof downstairs. Valuative extension makes the affine family finite. The local complete-intersection argument makes it locally free, enabling specialization. For generic constant shifts the small-mass charts exhaust the solutions, including the restriction-root paths.
3. [Lean verification](lean/README.md) checks the module finiteness argument from polynomial identities, both one-infinity charts, the finite crossings, rank and arithmetic, with the base modules read in place. [Rational certificates](checks/README.md) give 13 matching target fibers plus one excluded case. The singular example has a double point at $(z,w,r_0,r_1)=(3,9,4,7)$ with total length 58. The test elimination indexes its two sites from zero.
4. The clean command below passed on the installed Lean 4.33.1 and Mathlib with all 27 declaration dependency checks and 14 exact certificate checks. It needs no network. The driver uses a user scope with 8 GB memory limit and CPUs 0–3. New files are confined to the project outside the supplied base.

~~~bash
FC="$HOME/lean/formal-conjectures" ./verify.sh
~~~

## What failed or needs qualification

* Counting just the reduced one-infinity equations would lose the factor $t^L$ in a row where the restricted degree drops. Its intersection with the opposite row adds $Lp_i$ per point. The multiplication exact sequence accounts for it.
* A common leading zero can change the length. The exact excluded test gives 36 instead of 38. The complete-curve argument still proves finiteness with the other hypotheses. With zero restrictions allowed even finiteness can fail.
* Extending the base claim about varying only masses to every admissible field fails. The Jordan example has a repeated eigenvalue and every point stays double. The generic-shift proof and the three conditions in the scaling proof give the correct qualifications.
* The two-site resultant before saturation includes two spurious projected contributions at $t=0$. Localizing removes both, with total order $q_0 q_1(d+2)$ proved separately for these tests. The independent verifier reconstructs the entire polynomial, including the removed coefficients.

## Next steps and assessment

The general target is proved, including specialization and generic simplicity. No further case computations or proof steps are needed for the success rule. The proofs have been checked here without external refereeing. For a further formalization project the first missing local lemma is the colength of two plane power series with coprime homogeneous initial forms in [§2.3](proof.md). The geometric partition of the intersection, the translation to polynomial certificates and the flatness and simplicity arguments are also on paper. If continuing with a different research question, separate claims outside the hypotheses from the completed theorem. See [CONJECTURES.md](CONJECTURES.md) for the inventory.

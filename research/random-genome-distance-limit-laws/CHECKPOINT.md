# Checkpoint, 21 December 2026

**DONE.** This was the first session here. [TARGET.md](TARGET.md)'s success condition is fully met on paper for every fixed break size, all fixed positive chromosome counts including one, and unrestricted sampling. [README.md](README.md) summarizes the claims, [proof.md](proof.md) contains the arguments and [ESCALATION.md](ESCALATION.md) records the status. No unproved pattern in [CONJECTURES.md](CONJECTURES.md) is needed.

## What worked

1. The time-limited [prior-work check](PRIOR_WORK.md) found no general solution. OpenAlex returned the record but rate-limited the citing list. A separate citation service and indexed searches supplied a partial cross-check.
2. Average the within-gene matching over the reference stabilizer. The resulting two-step kernel gives the desired type. The swap argument in §2 supplies the multiplicity bound by producing a separate difference functional for each pair of swap indices. This gives (5).
3. Truncate half-lengths at $`n\exp(-(\log n)^{1/3})`$, rounded down. The short-cycle factorial moment errors beat any power of $`\log n`$. The omitted count is negligible in every fixed moment on the fluctuation scale. This proves the joint Gaussian limit despite the exact congruence.
4. Use the supplied distance argument and LP duality. Every valid price dominates an element of $`Y_q`$ by list replacement and lowering a price in a slack pair. Thus the fractional value is the same minimum at every supply. Integer and ceiling losses are bounded in (14). For $`q\ge4`$ two Gaussian upper bounds have different variances, and the exponential moments at the two signs exclude normality.
5. The exact tables suggested a faster type comparison. Two disjoint switches give a fourth-order dimension bound off the edge-indicator space. The appendix proves the sharp equivalents in (16) for every fixed $`h`$, independently of the distance proof.

## Attempts, limitations and checks

* Directly comparing the original conditional matching to a uniform one fails. Its total variation is $`1-p_h`$, tending to one. Only the breakpoint type is used after symmetrization.
* The quadratic dimension bound alone gives an upper bound of order $`n^{-1/2}`$ at $`h=1`$. The appendix isolates the shared-edge term to obtain the actual $`1/n`$ scale. Total variation alone would also be insufficient to transfer unbounded moments. The stronger testing inequality (5) does so.
* The suggested root-of-unity analysis, representation-theoretic dimension estimates and local directional derivative were unnecessary. No failure of those approaches is asserted.
* [check.sh](check.sh) passed in the specified resource scope after the appendix changes. It reproduces the vertex file, verifies it by clipping, replays 209 exact histogram comparisons including the residual checks, and compiles all Lean sources. The [Lean scope](lean/README.md) is four general declarations with only the standard axioms. The end-to-end convergence argument is a paper proof. The [certificate notes](certificates/README.md) explain all finite checks. The supplied base was read only.

## Next steps and estimate

No mathematical step remains for the target. If another session is assigned, the useful next action would be independent review of the paper, especially the mixed differences in the appendix and the tail estimate following (8), with replay via the command in [README.md](README.md). The appendix is optional for the stated theorem. The result is complete subject to normal independent mathematical review. No claim of external refereeing or priority is made.

# Centre the common treatment in saturated blocks with nonnegative AR(1) correlation

> **Checking status (22 December 2026):** paper proof; Lean checks optimality, but not the list of all optima or the link to the linear model. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the scope, one credit sentence and the title, all applied. Re-checked on our other machine by a separate AI session with its own code: it rederived the proof, enumerated every layout in small cases and rebuilt the Lean files, and found no error. It did not open the source papers. **No human expert has reviewed it.**

**Result.** Jin and Morgan's conjecture on E-optimal saturated block designs holds for AR(1) correlation, for every block size and every $`0\le r<1`$. Their full conjecture, for all nonincreasing nonnegative correlations, is proved on a [later page](../saturated-blocks-central-treatment/README.md). This page keeps the AR(1) proof, which also gives the complete list of optima. For $`0<r<1`$ these layouts are the only optima, which Jin and Morgan did not conjecture. When $`r`$ is small and the blocks are long, positions near the centre are almost as good.

## The question and the case settled

An experiment has $`b\ge2`$ blocks, each with $`k`$ plots in a row, and must compare $`v=b(k-1)+1`$ treatments. That is the largest number the blocks can connect, so the design is called saturated. Neighbouring plots in a block give correlated measurements. In the AR(1) model the covariance at distance $`h`$ is $`\sigma^2r^h`$; different blocks are uncorrelated, and block and treatment effects are fixed.

A design is E-optimal if it minimizes the largest variance of the best linear unbiased estimator over all treatment contrasts whose coefficient vector has length one.

Bo Jin and J. P. Morgan ([preprint of 15 June 2006](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/library/preprints/saturatedblockdesigns.pdf#page=16), §6, pp. 16–17; [published 2008](https://doi.org/10.1016/j.jspi.2006.06.048)) write “We conjecture that the same strategy is E-optimal”, and for AR(1) “we have done no better than proving optimality of d∗ for k ≤ 4.” The strategy is their design (6). They conjecture this for every positive definite within-block correlation with $`1>\rho_1\ge\dots\ge\rho_{k-1}\ge0`$. This page settles AR(1) and a wider subclass.

**Theorem.** Place one common treatment at the centre of every block and use every other treatment exactly once. This layout is E-optimal among all connected layouts. When $`k`$ is even, either of the two middle positions may be used, chosen separately in each block. For $`0<r<1`$ there are no other optima. For $`r=0`$ the common treatment can sit anywhere.

The same layout is optimal for every positive definite, nonincreasing, nonnegative correlation $`\rho_h`$ for which $`1-\rho_h`$ is subadditive. The proof recovers the uncorrelated case and the known AR(1) cases $`k\le4`$. It does not recover Jin and Morgan's $`k=3`$ theorem in full, which covers every correlation in their class.

The sign restriction matters. For $`k=3`$ and $`r=-1/2`$, placing the common treatment at an end is strictly better than at the centre.

## Why it works

In a saturated design every contrast has only one unbiased linear estimator. Take any competitor. Some treatment links two of its blocks, at positions $`s`$ and $`t`$. Start from the worst contrast of a single block with its anchor at the centre. Because the covariances of differences are nonnegative, its free coefficients can be taken nonnegative, and reflecting and sorting them moves the anchor to position $`s`$ or $`t`$ without lowering the variance. Do this in both blocks and subtract. The shared treatment cancels, and what is left is a contrast on which the competitor does at least as badly as the central layout. Full details are in [proof.md](proof.md).

## Checking it

The paper proof is complete on its own. [Lean 4.33.1 with Mathlib](lean/faithfulness.md) checks AR(1) optimality, the existence of the layouts and the subadditive extension, using only `propext`, `Classical.choice` and `Quot.sound`. Three things are on paper only: the translation into the linear model, the list of all optima, and the formula for a general block covariance.

Set `FC` to a formal-conjectures checkout built for Lean 4.33.1, then run

```sh
bash verify.sh
```

This also checks 3,663 comparisons for $`k\in\{5,6,9,12,20,31\}`$ and $`r=0.01,\dots,0.99`$ in exact integer arithmetic ([CERTIFICATES.md](CERTIFICATES.md)). The proof does not use them. The referee enumerated all layouts for small cases (up to $`b=2,k=9`$; $`b=3,k=7`$; $`b=4,k=5`$) and found exactly the optima claimed here.

## Credit

Jin and Morgan supply the structure theory, the benchmark layout and the method of two linked blocks. [Jin's 2004 dissertation](https://hdl.handle.net/10919/29730), Corollary 2.6, already covers equal positive correlations for every $`k`$. See [PRIOR_WORK.md](PRIOR_WORK.md) and the question this page left open, now answered, in [CONJECTURES.md](CONJECTURES.md).

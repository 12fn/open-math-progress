# The Jin–Morgan conjecture: in a saturated block design the common treatment goes in the middle

> **Checking status (22 December 2026):** paper proof; Lean checks the optimality theorem, but not its translation from the linear model or the strict ordering in §4. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error and asked for changes to scope, credit and wording, all applied. Re-checked on our other machine by a separate AI session: it rederived the proof, enumerated all layouts in small cases by a different method and rebuilt the Lean files, and found no error. It did not open the source papers. **No human expert has reviewed it.**

**Result.** Jin and Morgan's 2008 conjecture on E-optimal saturated block designs is true. For every number of blocks $`b\ge2`$, every block size $`k\ge2`$ and every positive definite within-block correlation with $`1>\rho_1\ge\dots\ge\rho_{k-1}\ge0`$, putting one common treatment at the centre of every block minimizes the largest variance over treatment contrasts of unit length, among all connected designs with $`v=b(k-1)+1`$ treatments. For even $`k`$, either middle plot may be used, chosen separately in each block.

## The question

An experiment has $`b`$ blocks, each with $`k`$ plots in a row, and must compare as many treatments as the blocks can connect, which is $`v=b(k-1)+1`$. Plots in the same block give correlated measurements, and the correlation $`\rho_h`$ does not increase with the distance $`h`$. Blocks are uncorrelated, and block and treatment effects are fixed. A design is E-optimal if it minimizes the largest variance of an estimated treatment contrast whose coefficient vector has length one.

Bo Jin and J. P. Morgan (*Optimal saturated block designs when observations are correlated*, [2008](https://doi.org/10.1016/j.jspi.2006.06.048); [expanded preprint of 2006](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/library/preprints/saturatedblockdesigns.pdf#page=16), §6, pp. 16–17) write “We conjecture that the same strategy is E-optimal”. The strategy repeats one treatment at the centre of every block and uses every other treatment once. They proved it for $`k=3`$, and for AR(1) correlation with $`k=4`$.

## Key step

Number the plots from 0. For plots at distances $`a,b`$ from the linking treatment, let $`A`$ and $`B`$ be the covariances of the two differences when the plots are on the same side and on opposite sides. Our [earlier AR(1) proof](../saturated-blocks-ar1-correlation/README.md) needed $`B\ge0`$, which can fail for other correlations. What always holds is $`A\ge|B|`$:

* $`A-B\ge0`$ because the correlation does not increase with distance;
* $`2(A+B)`$ is the variance of the contrast with coefficients $`+1,-1,-1,+1`$ at positions $`0,a,b,a+b`$, so it cannot be negative.

Replacing the half-sums and half-differences of mirrored pairs by their absolute values then makes the right half of the worst contrast nonnegative without lowering its variance. That is enough for a reflected sorting argument, which moves the linking position from the centre to any other plot and never lowers the variance. The full argument is in [proof.md](proof.md).

## What is not claimed

* We do not claim that these are the only optimal designs. They are not in general: with equal correlations every star is optimal, wherever its common treatment sits.
* For strictly decreasing correlations we prove only that a star using one fixed non-central position throughout is strictly worse. We have not classified all optima, and mixed positions are not covered by that argument.
* Blocks of unequal size are not covered.
* We compared the statement with the 2006 preprint, not with the 2008 journal text.

The [AR(1) page](../saturated-blocks-ar1-correlation/README.md) came first. It contains a list of all optima for AR(1) correlation, which this page does not extend.

## Checking it

The main Lean theorem is `Centre.jin_morgan_max` in [Maximum.lean](lean/Maximum.lean). It says that the maximum over unit contrasts is attained for every connected design and is smallest for the central one. It uses only `propext`, `Classical.choice` and `Quot.sound`. [What the formal proof checks](lean/faithfulness.md) lists every definition. With `lean` on `PATH` (Elan) and a built formal-conjectures checkout for Lean 4.33.1, run

```sh
FC=/path/to/formal-conjectures lean/verify
```

The [referee](audit-opus/AUDIT.md) rebuilt the Lean files, restated the theorem in the preprint's own terms, and compared 3.7 million pairs of design and correlation over all connected layouts in small cases, up to relabelling blocks and treatments (up to $`b=2,k=10`$; $`b=3,k=6`$; $`b=4,k=4`$; $`b=5,k=3`$) without finding a counterexample.

## Credit

Jin and Morgan supply the model, the design, the structure of saturated designs, the value at the centre and the method of two linked blocks. See [PRIOR_WORK.md](PRIOR_WORK.md). Claims beyond the conjecture, and an approach that failed, are in [CONJECTURES.md](CONJECTURES.md).

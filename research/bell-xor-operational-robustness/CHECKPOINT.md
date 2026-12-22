# Checkpoint — 21 December 2026

**DONE.** This directory had no previous top-level checkpoint. The [success rule](TARGET.md) is met. [README.md](README.md) gives the conclusions, [proof.md](proof.md) the paper proof, [CONJECTURES.md](CONJECTURES.md) the evidence for each pattern and [ESCALATION.md](ESCALATION.md) the status.

## State

* For every real $n$-party binary XOR game satisfying Miller–Shi A and B, $n\ge2$, the supremal error in the stated strategy metric satisfies $D_f(t)\asymp_f r_f(t)$, uniformly over finite dimensions. The same product isometry and junk vector handle all actions and the state. A displaced qubit strategy suffices for the lower bound.
* The radius satisfies $r_f(t)\sim c_f t^{\alpha_f}$ with rational $`0<\alpha_f\le1/2`$. The coefficient and exponent are computable on algebraic input. At fixed $n$ there is an effective finite list with semialgebraic level sets. Nonsingularity gives $1/2$ and singularity gives at most $1/4$.
* In the inherited normalization $D_{383}(t)=\tfrac12(4/3)^{1/4}t^{1/4}+O(t^{3/4})$. Section 5 gives an exact small-loss radius for Euclidean chords, with $D_{383}/r_{383}\to1/4$. The other 14 exact orbits have exponent $1/2$.
* PRIOR.md (unpublished note) records the initial short search. Miller–Shi substantially overlaps the method for the upper bound. I found no prior solution of the general singular rate. OpenAlex and Semantic Scholar citation searches returned 429. I used OpenCitations and inspected the resulting titles via OpenAlex and arXiv. Priority remains unestablished.

## What worked and what fell short

1. The finite sign formula for the angular graph after quantifier elimination gives a vanishing polynomial. Cancellation forces a pair of comparable monomials, and one-variable semialgebraicity fixes a pair near zero. Reading slopes alone could pick the wrong branch. The two-sided test (3) selects the exponent without expanding Puiseux series.
2. Choosing independent signs for joint blocks could be nonlocal. Orienting each site's spectrum to the semicircle of its own ideal coordinate excludes both maxima on every mixed-string pair. This gives a uniform gap from $M$ on the unwanted subspaces. Weights in (5) use the projection onto $g(z_b)$, since a different pair could win a far block.
3. An auxiliary phase change can be absorbed in an isometry. The two setting actions have a preserved real inner product which controls the physical chord linearly near either maximum. State-only estimates would miss this lower bound.
4. For 383 the fixed-phase loss is exact for a witness, but differs from the optimized loss. Direct Walsh expansion gives a symmetric expression after reversing the fourth lift. The squared deficit separates the quartic mean from transverse motion. A local fourth-party phase balances the leading errors at half the mean displacement. Bounding all residuals independently by $O(\sqrt t)$ gave the leading constant with a weaker remainder. Reserving their portion of the score loss and applying concavity to $F^2$ in (13) improves this to $O(t^{3/4})$.

## Verification and next steps

Run from this directory

~~~sh
sh verify.sh
~~~

The final run exited zero. This uses the supplied systemd scope with 8 GB maximum and affinity to four CPUs. Bytecode is disabled. It runs [base/verify.py](base/verify.py), [base/walsh.py](base/walsh.py) and [check_rates.py](check_rates.py) together. They checked the inherited value and rank certificates, the 39 original Walsh witnesses, the 15 rates and counts, both 383 charts, the radius identity and the single-action phase table. All new files are at the top level. The inherited tree was left unchanged. No separate audit file was present under the supplied base tree.

**Remaining distance to the requested theorem is zero.** This is a paper proof with exact arithmetic checks, without Lean or a general-purpose implementation of real quantifier elimination. No mathematical step remains pending for the stated target. For a future independent audit, first replay the script. Then check the projection weights in (5), the lower bound (8), and the use of the local phase and remaining loss in (13). Only the classification of the other orbits needs the inherited geometric proof.

# Can two signals share more information than one of them gives?

> **AI-generated, read by two AI referees, no human review.** Checked 22 December 2026. The referee read an earlier draft of the [main proof](proof.md). The corrections to scope and credit are included here. The [alternative fit](alternative-fit.md) was written by the referee and checked by one more AI session. **Re-checked on our other machine by a separate AI session** (also Claude): it derived every theorem again, recomputed all numbers in exact arithmetic and found no error. Its two small corrections are applied. It had no network, so it did not check the source papers or the prior work. Lean checks the three-bit counterexample and its persistence.

Imagine two weather sensors and a record of whether it rained. On a day when it rained, a reading that raised the chance of rain gave positive information. A reading that lowered it gave misinformation. How much of each did the sensors have in common?

In 2017 Robin A. A. Ince [conjectured](https://arxiv.org/pdf/1602.05063v3#page=41) that separating the two signs would give two monotone redundancy lattices. In plain words, the amount shared should be at most what either sensor gives alone. Each sensor should in turn give at most what the pair gives. We test these claims for Ince's main fit, equation (31).

**Verdict — false for both signs.** The misinformation half is already refuted by the paper's own Table 7, where the magnitudes along {1}{2}, {2}, {12} are 0, 0.158, 0. The new result is failure of the positive half. One law also makes both magnitudes fail on the same lower edge.

Here “new” is relative to the [limited search](PRIOR_WORK.md). The three nodes above mean shared, second sensor alone, and both together. A lower edge compares the shared amount with one sensor. Under (31) we also give an exact test for a jump at independence. Under **equation (32) the positive half holds for two sources**.

[Proofs](proof.md) · [Alternative fit](alternative-fit.md) · [Prior work and credit](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Lean scope](lean/faithfulness.md) · [Referee report](audit-opus/AUDIT.md)

## A worked example with three bits

Let $`S`$ be the outcome and $`A,B`$ the readings. Each takes values 0 and 1. Use the following counts out of 20.

| Outcome | AB = 00 | AB = 01 | AB = 10 | AB = 11 |
|---|---:|---:|---:|---:|
| S = 0 | 1 | 2 | 4 | 2 |
| S = 1 | 3 | 4 | 3 | 1 |

Equation (31) fits the distribution of greatest entropy that preserves all three pairwise tables. Here the fit gives back the original counts. The [proof](proof.md#3-exact-counterexample) checks this by multiplying the four counts of each parity. Both products are 24.

Consider $`SAB=010`$. The chance of outcome 0 starts at $`9/20`$. Reading B alone raises it to $`5/11`$. Reading A alone raises it to $`6/10`$. But after A, adding B **lowers** it to $`4/7`$.

Measure each change in bits by taking the base-two logarithm of the final probability divided by the starting probability. Ince's common change is the sum of the two separate changes minus the joint change. Here it is

```math
 \log_2\frac{4}{3}+\log_2\frac{100}{99}-\log_2\frac{80}{63}
 =\log_2\frac{35}{33}>\log_2\frac{100}{99}.
```

All four changes are positive, so the rule keeps this case. The common amount exceeds B's own change. This also contradicts the local bound in [equation (42)](https://arxiv.org/pdf/1602.05063v3#page=26).

Keep a common change only when all four signs agree strictly. Weight each term by its original probability in the fit, counting rejected cases as zero. For B alone, use just the sign of B's change.

| Average in bits | Common | B alone | Cases kept for the common term |
|---|---:|---:|---|
| Positive information | 0.03395556 | 0.00724978 | 010, 101 |
| Misinformation magnitude | 0.03371875 | 0.00717617 | 001, 110 |

For example, the two positive cases together weigh $`8/20`$ and each contributes $`\log_2(35/33)`$ before weighting. For each row let $`D`$ be common minus B alone. In row order the exact values of $`2^{20D}`$ are

```math
 \frac{370701844597161}{256000000000000}
 \quad\text{and}\quad
 \frac{640000000000}{442973513367}.
```

Both exceed one. Both violations persist if the probabilities change slightly and the fit is recomputed.

The misinformation comparison uses magnitudes. If that lattice is instead ordered by its signed negative values, the edge to B is not violated, but the edge to A is: its value -0.17963 is below the common value -0.03372. In magnitudes this law also breaks an upper edge: A alone gives 0.17963 bits of misinformation and the pair 0.17580.

## When does the shared amount jump?

Suppose B is independent of the outcome. Its local changes are all zero. Nothing passes the four tests. Yet a tiny dependence can let through a term of appreciable size.

**Exact criterion for (31).** Take finite alphabets with at least two values each and positive probability for every triple. Write $`q`$ for the fit. At independence the positive shared amount is discontinuous exactly when some triple satisfies

```math
 q(s)\le q(s\mid a,b)<q(s\mid a).
```

For misinformation, reverse both comparisons. The [proof](proof.md#5-where-can-the-split-jump) also covers jumps away from independence.

Even with three bits, **both ratios of common to B alone can tend to infinity along the same path**. Both denominators stay positive and tend to zero. We do not know the full criterion for simultaneous jumps when both S and B have more than two values.

## Prior work and credit

* The measure and conjecture are due to Robin A. A. Ince, [*Entropy* 19 (2017), 318](https://doi.org/10.3390/e19070318). The counts and the positive comparison came from an earlier AI search for this project.
* Ince's Table 7 already refutes the misinformation half in either order direction, because the magnitude rises from 0 to 0.158 bits and returns to 0. Ince prints that term but does not draw this conclusion. Table 7's positive values are monotone, with equality on the lower edge, so it does not settle the positive half.
* [Rauh et al.](https://arxiv.org/pdf/2204.10982v2#page=6) already stated discontinuity of the signed measure. [Matthias et al.](https://arxiv.org/pdf/2512.16662v2#page=12) explain the zero at independence. [dit](https://github.com/dit/dit/pull/373) reports a Lean counterexample to continuity with fixed support. The search found no corresponding criterion for each sign or proof that both ratios diverge together. The exact overlap with the Lean example remains unclear.

## Trust and scope

The positive result uses the paper's main reference distribution, Definition 4.2 and equation (31), which it uses for all its examples. The paper also offers an alternative, Definition 4.3 and equation (32), that omits the source-source constraint. This law is not a counterexample for that alternative.

Definition numbers follow the [preprint](https://arxiv.org/pdf/1602.05063v3#page=15). The [extension](alternative-fit.md) proves all four positive comparisons under (32) for two finite sources. Misinformation can still fail.

**Lean** verifies the unique fit of the example, both strict comparisons against B, the local violation at 010 and persistence of both strict comparisons for every maximizing fit near the example. It omits the full lattice, the A and AB nodes, Table 7, the correlation condition, jumps, divergence and the extension. The [formalization guide](lean/faithfulness.md) maps the statements to the code.

## Running the checks

Run `bash verify.sh` from this folder. Python 3.9 or later suffices for the certificate, eleven corruption tests, the alternative fit and the jump illustration. NumPy and SciPy enable an extra numerical check of both fits. Set `PYTHON` to select an interpreter.

For Lean, set `FC` to a [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout with built Mathlib and install its Lean toolchain. We used Lean 4.33.1. The script reports skipped checks and needs no network. The referee's longer searches in [audit-opus](audit-opus/) are separate.

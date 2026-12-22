# Adding bell curves at equal distances: how many peaks can the sum have?

**In plain English.** Take some bell curves (Gaussians) of the same width, give each its own weight, and add them. How many peaks does the sum have? If the curves are narrow, each one keeps its own peak. If they are wide, everything melts into one hill. One might guess that there are never more peaks than curves. That is wrong. Between narrow and wide there can be a stage with **one peak more than there are curves**: a peak near each centre, and an extra one in the middle. In the middle no single curve is high, but all of them add up. On the way from there to one of the centres, the other curves fade before that one has fully risen, so there is a shallow dip.

**An example with four curves and five peaks.** Put four bell curves in ordinary space at the corners of a regular tetrahedron with side 1. Give them the weights 200 : 199 : 198 : 197 and the width (standard deviation) $`\sigma=1/\sqrt{7.1}\approx0.375`$. Heights are measured so that the heaviest curve alone has height 1:

| Peak | Height | Lowest point on the straight way from the middle peak |
|---|---:|---:|
| in the middle | 1.0488 | |
| near corner 1 (weight 200) | 1.1127 | 1.0486 |
| near corner 2 (weight 199) | 1.1082 | 1.0478 |
| near corner 3 (weight 198) | 1.1037 | 1.0470 |
| near corner 4 (weight 197) | 1.0993 | 1.0461 |

The dips are small, but that there are five peaks is proved with exact fractions. For the same weights, other widths give:

| Width | 0.5 | 0.395 | 0.3945 | 0.393 | 0.39 | 0.375 | 0.37 | 0.3 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Peaks | 1 | 2 | 3 | 4 | **5** | **5** | 4 | 4 |

There are five peaks exactly for widths between about 0.3711 and 0.3929.

**The result.** Let the centres of q ≥ 4 such curves all have the same distance from each other, and let the weights be any positive numbers. Then the sum has **at most q + 1 peaks**. We also give a test that finds the exact number of peaks. For fixed weights the extra peak exists on one open interval of widths, or never.

(Four centres at equal distances need three dimensions, and q centres need q − 1. A picture in the plane can only show three curves, and that case was known.)

> **What was known before.** Three curves with any weights: **Külske and Meißner (2020)** for equal distances, in the language of Potts models, and **Okahara and Kobayashi (October 2026)** for any three centres. The reduction to one unknown number, on which our proof rests, is also in Okahara and Kobayashi. Any number of curves with **equal** weights: **Edelsbrunner, Fasy and Rote (2013)** and work on Potts models. **What remains ours is the case of unequal weights with four or more curves:** the bound, the complete test, and the interval for every fixed choice of weights. Details are [below](#what-is-ours-and-what-is-not).

> **Checking status (22 December 2026):** hand proof, with exact arithmetic for the key inequalities and the example. **Nothing is checked in Lean.** Written by one AI agent (OpenAI's GPT-6.3 Astra), then checked by one separate AI referee (Anthropic's Claude) with its own programs. The referee found no gap in the mathematics. It asked for one more credit and some added half-sentences, which are made here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** A separate AI audit found a partial overlap for every part of the result, listed below. It found no earlier statement of what we call ours. The audit is limited: some citation services refused its requests, so not all papers citing the sources could be listed, and some sites and code searches were closed to it. We make no claim of priority.

## The source

Herbert Edelsbrunner, Brittany Terese Fasy and Günter Rote, *Add Isotropic Gaussian Kernels at Own Risk: More and More Resilient Modes in Higher Dimensions*, Discrete & Computational Geometry 49 (2013), 797–822 ([DOI](https://doi.org/10.1007/s00454-013-9517-x), [authors' manuscript](https://pub.ista.ac.at/~edels/Papers/2013-02-AddatOwnRisk.pdf#page=20)). They study equal weights, show that the extra peak exists on a whole range of widths, and ask on p. 20 of the manuscript:

> How robust are they under moving individual kernels or changing their weights?

We answer the part about changing weights, for fixed centres at equal distances. The part about moving the centres stays open here.

**What stands.** Everything in their paper that we used. The authors asked an open-ended question and made no conjecture, so nothing is contradicted.

## The result

Peaks are called *modes*. Let $`q\ge3`$, let the centres $`\mu_1,\dots,\mu_q`$ have equal mutual distances $`d>0`$, let $`w_1,\dots,w_q>0`$ and $`\sigma>0`$, and put

```math
f(u)=\sum_{i=1}^q w_i\exp\left(-\frac{\|u-\mu_i\|^2}{2\sigma^2}\right),\qquad B=\frac{d^2}{2\sigma^2}.
```

A large B means narrow curves. Everything depends only on B and the ratios of the weights. The example has $`B=71/20`$.

1. **Bound.** $`f`$ has at most $`q+1`$ modes. *Degenerate* modes, which are flatter than a normal peak, are included. Every mode is a strict maximum.
2. **The bound is attained** with pairwise distinct weights.
3. **A test for the number of modes.** For each curve i there is an explicit function $`S_i(t)`$ of one variable, built from all the weights. The number of modes is the number of times these functions cross the level B from below, plus one if B is below a certain value C. The [table in PROOF.md, §5](PROOF.md#5-scalar-mode-count), turns this into comparisons of B with a few numbers that depend only on the weights. It also settles all cases of equality and of ties for the largest weight. The test compares exact real numbers. A program with rounded numbers cannot decide exact equality.
4. **One interval.** For fixed weights there are $`q+1`$ modes exactly when $`D<B<U`$. Here D comes from a lightest curve and U from a heaviest one, by the rules in [§6](PROOF.md#6-how-robust-is-the-extra-mode), but both numbers depend on **all** weights. If $`U\le D`$, or if §6 gives no U, there is no such width.
5. **More uneven weights make it worse.** Raise all weights to the same power greater than 1. Unless they are all equal, the interval gets strictly smaller, and for a large enough power it is gone. Equal weights give the widest interval along every such path. Small enough changes of the weights keep the extra mode at every width inside the equal-weight range.
6. **Narrow curves.** For every fixed choice of weights, all sufficiently narrow curves give exactly $`2^q-1`$ *critical points* (places where the slope is zero: peaks, passes and so on), one for each nonempty subset of the curves. How narrow is narrow enough depends on the weights. So there is no bound like q + 1 for all critical points.

For four curves:

| Weights | Five modes for B between | Widths (side 1) between |
|---|---|---|
| all equal (known) | 3.21874 and 4 | 0.35355 and 0.39413 |
| 200 : 199 : 198 : 197 | 3.23855 and 3.63018 | 0.37113 and 0.39293 |

These decimals are ordinary numerical values. So a spread of 1.5 percent in the weights already removes about half of the interval.

**How the proof works.** Finding the modes of $`f`$ is the same as finding the lowest points of an energy that depends on q numbers with a fixed sum. At such a point at most one of the numbers can be above 1. This leaves one family of candidates for each curve, and each family is described by a single variable t. The new step is the shape of $`S_i`$ for any number of curves. It goes up all the way, or first down and then up, and only for a single heaviest curve it can go up, down and up. Then one counts.

## What is ours and what is not

**Not ours:**

- **Christof Külske and Daniel Meißner (2020),** [*Stable and metastable phases for the Curie–Weiss–Potts model in vector-valued fields via singularity theory*](https://doi.org/10.1007/s10955-020-02615-y): three curves at equal distances with any weights and the sharp bound four, in the language of Potts models. Their pictures also show where the four minima occur. Okahara and Kobayashi point this out themselves on pages 1 and 2.
- **Rintaro Okahara and Kei Kobayashi,** [arXiv:2610.15369](https://arxiv.org/abs/2610.15369) (October 2026), Theorem 1 and Corollary 2: at most four modes for three curves with any weights, any centres and a common covariance, degenerate modes included. Also the method: the reduction to one multiplier, at most one number above 1, the sums $`S_i`$ and the slope criterion.
- **Herbert Edelsbrunner, Brittany Terese Fasy and Günter Rote (2013),** Main Theorem: equal weights for every q, with the $`q+1`$ modes, the interval of widths, and $`2^q-1`$ critical points for narrow curves.
- **Jungkyoung Lee,** [arXiv:2110.03160](https://arxiv.org/pdf/2110.03160#page=10), Theorem 3.4(3): the count for equal weights in the Potts model, thresholds included.
- **Narrow curves with equal weights:** also [Peter Tiňo, Theorem 2.6](https://petertino.github.io/web/PAPERS/ism.bifurc.csf.pdf), and [Ivan Bešević, Theorem 3.4](https://hexagonmath.org/pdf/2612.02344v1#page=9) (preprint, December 2026, on coordination games).
- **Kevin Fathi,** [Zenodo 21316419](https://zenodo.org/records/21316419), Proposition 2.5, §6.4 and Theorem 6.10: the same model with partial results for unequal weights. There is only one critical point for $`B<2`$. For small differences of the weights and B in a bounded range above q, there are q stable solutions, each the only one in a specified neighbourhood. The count outside these neighbourhoods is left open.
- **Wei Xie,** [Zenodo 25310566](https://zenodo.org/records/25310566) (17 December 2026), Theorems 11 and 13: at most two modes, for any weights, if all centres lie in a ball of radius about 1.24856 widths, and at most three if the ball is slightly larger. For our centres this covers small B.
- **SeokBin Ma,** [Zenodo 24391774](https://zenodo.org/records/24391774), Theorem 4.1: the general correspondence between modes and lowest points of the energy.
- **That q + 1 modes occur for some distinct weights** follows at once from the equal-weight case, because ordinary peaks survive small changes.

**Ours, as far as the audit found,** for unequal weights and four or more curves:

- the upper bound $`q+1`$;
- the complete test, with all thresholds, ties and flat crossings;
- the single interval of widths for every fixed choice of weights, with its two ends, and its shrinking under powers;
- the exact count $`2^q-1`$ for narrow curves with any fixed weights, a smaller step beyond the equal-weight case.

For three curves most of this was known, and we do not present that case as new.

## What stays open

- **Is $`2^q-1`$ always the largest number of critical points?** We prove it only for narrow curves, together with a very coarse general bound. In 180 random cases of intermediate width with three to five curves, the referee's search found no more than $`2^q-1`$.
- **Other arrangements of the centres,** and what happens to the extra peak when single centres move. For four or more curves in general position nothing follows from this page.
- **Different widths** for the single curves. The proof needs one common width.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9 and NumPy
sh check.sh all    # also the referee's programs, about 10 minutes,
                   # needs SciPy, SymPy and mpmath as well
```

Set `PYTHON` to choose an interpreter. The searches for modes support the proof. They cannot show that nothing was missed.

| Program | What it does |
|---|---|
| [example.py](example.py) | The example above: climbs on the sum of the four curves in space and compares with the test ([example.out](example.out)) |
| [certify.py](certify.py) | Exact fractions: the inequalities behind the shape of $`S_i`$, the expansion at a tie, and the five modes of the example ([certificate.out](certificate.out)) |
| [scalar.py](scalar.py) | The test with ordinary rounded numbers. Give B and then the weights ([scalar.out](scalar.out) is the example) |
| [check_modes.py](check_modes.py) | Searches for modes of the sum itself in 75 random cases with four to eight curves, and 6 cases with ties, and compares with the test ([modes.out](modes.out)) |
| [audit/algebra.py](audit/algebra.py) (written by the referee, like all programs in `audit/` except `recount.py`) | Every displayed identity of the proof, symbolically ([algebra.out](audit/algebra.out)) |
| [audit/ivcheck.py](audit/ivcheck.py) | The main inequalities at 19,688 points or boxes in interval arithmetic ([ivcheck.out](audit/ivcheck.out)) |
| [audit/compare.py](audit/compare.py), [audit/lib.py](audit/lib.py) | 25,200 random and difficult cases with three to nine curves: modes found by climbing against the referee's own version of the test. No mismatch, and never more than q + 1 ([compare.out](audit/compare.out)) |
| [audit/hunt.py](audit/hunt.py) | 525 more cases with 2,000 random starts each, looking for q + 2 modes. None found ([hunt.out](audit/hunt.out)) |
| [audit/degenerate.py](audit/degenerate.py) | The degenerate cases with 60 digits ([degenerate.out](audit/degenerate.out)) |
| [audit/shrink.py](audit/shrink.py) | The interval under powers of the weights ([shrink.out](audit/shrink.out)) |
| [audit/crit.py](audit/crit.py), [audit/recount.py](audit/recount.py) | All critical points for narrow and intermediate widths. One of the 24 narrow runs found 62 points instead of 63. The recount with more starts finds 63 ([crit.out](audit/crit.out), [recount.out](audit/recount.out)) |
| [audit/vs_author.py](audit/vs_author.py) | `scalar.py` against the referee's version in 6,000 cases ([vs_author.out](audit/vs_author.out)) |

**Referee fixes applied.** The case of three curves at equal distances is credited to Külske and Meißner. In PROOF.md, reasons are added at two places of §6 where the interval is empty and at one comparison of turning points, and §7 says why its counting bound grows with the degree. This page says that the test compares exact real numbers. After the prior-work audit the credits to Fathi, Xie, Tiňo and Bešević were added.

## Not checked

- The referee worked offline and did not read the paper of Külske and Meißner or the others cited only by link. The credit follows the statement of Okahara and Kobayashi and the audit, which looked at the paper.
- We did not check the proofs in the cited preprints and Zenodo deposits. We count them as earlier public claims.
- `scalar.py` is not reliable extremely close to a threshold, and no program here decides exact equality there.
- The audit covers what was public and findable on 22 December 2026. Recent or unindexed work may be missing.

## Use of AI

The proof and the programs in this folder were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude), except `recount.py`. Another Claude agent applied the fixes and wrote this page, `example.py`, `check.sh` and `recount.py`, which have not been refereed separately. That agent also changed a file path in `vs_author.py` and a comment in `hunt.py`, and saved the outputs of `algebra.py`, `ivcheck.py` and `vs_author.py`. The work was directed by Finnegan Norris. Please cite Edelsbrunner, Fasy and Rote for the question, and Okahara and Kobayashi and Külske and Meißner for the case of three curves and the method.

# How many imaginary images contribute far from a rational lens

**In plain English.** When radio waves pass through a cloud of plasma, the cloud acts as a lens, and the waves can arrive along several paths, or "images". In wave optics there are also "imaginary images", which have complex positions and still add to the signal. For the example lenses in a paper of 2024, Shi observed that, when the source is far off to the side, the number of imaginary images that contribute equals the number of poles of the lens function, and suggested that this is probably a general feature. We prove the observed counts, 2 and 4, for Shi's two lens types. We also give the exact count for every rational lens in a wide class. The equality holds for most such lenses, but not for all. For the smooth, positive, bell-shaped lens 4/((1+z²)(4+z²)), which has four poles, only two imaginary images contribute.

> **Checking status (22 December 2026):** hand proof, **not in Lean**. Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by an AI referee from a different model family (Anthropic's Claude), which wrote its own contour tracer before opening the author's programs. The referee found no mathematical error. It asked for changes in wording and scope and for a conflict with an earlier paper to be resolved, which is done here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** The counts 2 and 4 were already claimed (Shi; Jow, Pen and Feldbrugge), and general procedures for deciding which saddles contribute exist. Not found elsewhere: the proofs at large offset, the classification by poles including aligned and multiple poles, and the four-pole lens with count 2. Other groups are working on the same integral right now (see below). The search of citing papers is incomplete, because OpenAlex refused the queries.

## Exact statement

Source: X. Shi, [*Stokes Phenomena in Lensing*](https://doi.org/10.3847/1538-4357/ad6761), ApJ 972, 118 (2024) ([arXiv:2408.17043](https://arxiv.org/abs/2408.17043)), §3.2 (p. 8 of the preprint):

> At β → ∞, N_im equals the number of poles of the lens. These patterns of N_im at either β = 0 or β → ∞ do not depend on the details of the lens and are likely features of generic lens models.

The phase is φ(x) = (x − β)²/2 − κψ(x), with source offset β, strength κ ≠ 0 and lens profile ψ. Images are the stationary points of φ. A nonreal one is an *effective imaginary image* if its contour of steepest ascent of Re(iφ) meets the real axis. This is the test in §2.3 of the paper. N_im is their number.

**Theorem 1 (Shi's two profiles).** Fix any real κ ≠ 0. For all sufficiently large β, N_im = 2 for ψ = 1/(1+z²), and N_im = 4 for ψ = 1/(1 + z²/2 + z⁴/8), the "simG" lens with k_max = 2.

**Theorem 2 (general count).** Let ψ be a real rational function without real poles, bounded at infinity. For large β, look at the function g(z) = z − (z²/2 − κψ(z))/β and its critical values.

- Each pole in the lower half-plane has a small cluster of critical values, which span a segment (simple pole) or a convex polygon (multiple pole).
- N_im is the number of critical values that lie on the upper boundary of their own cluster and are not covered, in horizontal position, by the cluster of another lower pole directly above.

Only poles on the same vertical line can cover each other. So if all poles are simple, and those in the lower half-plane have different real parts, then N_im equals the number of poles. [PROOF.md](PROOF.md), §3, states the rule precisely, for a slightly larger class.

**Counterexample to the equality for all lenses.** For ψ(z) = 4/((1+z²)(4+z²)) and every fixed κ ≠ 0, N_im = 2 for all sufficiently large β, although there are four simple poles. This ψ is positive and even, with a single maximum.

The poles alone do not decide the count. These three lenses have the same four poles, ±i and ±2i:

| ψ, with κ = 1 | N_im for large β |
|---|---:|
| 4/((1+z²)(4+z²)) | 2 |
| 1/(1+z²) + 2/(4+z²) | 3 |
| 1/(1+z²) + 4/(4+z²) | 4 |

**The limit can be reached late.** The four-pole counterexample still gives 3, not 2, at moderate offsets such as β = 10. Numerically (not proved) it changes to 2 at β ≈ 17.6 for κ = 1 and at β ≈ 22.9 for κ = −1. The proof gives no explicit threshold.

## What this means for Shi's statement

- **The pattern is right for the lenses shown in the paper**, and we prove it for them.
- **It is generic among all real rational lenses:** a small change of the poles makes the equality hold.
- **It is not generic among even lenses,** such as the ones in the paper. There, the failure in our example survives small even changes.
- Shi takes ψ to be positive. Our counterexample is in that class. One other example in [PROOF.md](PROOF.md), −2z/(1+z²), is not, and only illustrates Theorem 2.
- So the equality is not a universal rule. We do not say that the paper's calculations are wrong.

## A conflicting count in an earlier paper

Feldbrugge, Pen and Turok ([arXiv:1909.04632](https://arxiv.org/abs/1909.04632), pp. 28–29) study the lens 1/(1+z²) with the same test for contributing saddles. Their variables are μ = β and α = −2κ. Outside the caustic they assign **one** complex saddle for α > 1, and for α < 1 they do so at large |μ|.

At large offset the count is **two**. This is Theorem 1. One is right only at moderate offset. The change from one to two happens at the following offsets (numerical, not proved):

| κ | α | β at the change from one to two |
|---:|---:|---:|
| −1 | 2 | 2.170 |
| −1/2 | 1 | 1.887 |
| −1/4 | 1/2 | 1.664 |
| +1 | −2 | 1.619 |

The referee also checked this without following any contour. At κ = −1, β = 3 and unit frequency, the diffraction integral agrees with the real image plus **both** complex saddles to about 10⁻¹⁶. With only one of them the error is 0.008. The second term is exponentially small, but the integral needs it.

We have read those pages only in part, so we do not say why they give one.

## What was already known

- **Shi** (2024) states the count for both signs of the first lens, and for the second lens with one sign plotted.
- **Jow, Pen and Feldbrugge** ([arXiv:2204.12004](https://arxiv.org/abs/2204.12004), Appendix A, Fig. A1) already draw two contributing nonreal saddles for the first lens at large offset, in one sign.
- **The general procedure** (follow the ascent contour, or use the adjacency of saddles) is standard, and there are several methods for carrying it out.
- **Separate, active work on the same integral.** Aniceto, Feldbrugge and Howls ([arXiv:2606.28271](https://arxiv.org/abs/2606.28271), and [arXiv:2612.30978](https://arxiv.org/abs/2612.30978) of 18 December 2026) and Crew and Feldbrugge ([arXiv:2610.22767](https://arxiv.org/abs/2610.22767)) determine contributing saddles by other methods, for this lens at unit offset among others. The first of these has a lens with four simple poles where only one complex saddle contributes, at offset 0.1. That shows that naive counting can fail at finite offset. We found no statement there about large offsets.

**New as far as we found:** the proofs at large offset, the classification by poles with aligned and multiple poles, and the four-pole lens with count 2.

## Why it is true

For large β the function g is close to z, except near the poles. The steepest ascent contours are exactly the curves that g maps to vertical rays going up. Each simple pole of the lower half-plane has two saddles beside it, whose images under g are the ends of a short, nearly horizontal segment. A vertical ray from an end of this segment runs up to the real axis freely, unless the segment of a higher pole is in the way. If it is, the contour crosses to another branch and ends near that pole instead of on the real axis.

## Check it yourself

```sh
sh check.sh        # the author's contour tracer, seconds
sh check.sh all    # also the referee's faster programs, a few minutes
```

The first form needs Python 3.8 or later with NumPy. The second also needs mpmath. All programs are floating-point evidence, some with up to 90 digits. **The proof does not use them.** [NUMERICS.md](NUMERICS.md) describes the first program.

| Program | What it does |
|---|---|
| [contours.py](contours.py) | Follows both ascent contours from every relevant saddle for ten lenses at β = 100 and 1000 ([contours.out](contours.out)) |
| [plot.py](plot.py) | Draws the figure below (needs Pillow and the DejaVu Sans font) |
| [audit/ref_trace.py](audit/ref_trace.py) (written by the referee, like all programs in `audit/`) | A separate tracer, used by the programs below |
| [audit/shi_values.py](audit/shi_values.py) | Calibration: finds the transitions printed by Shi at κ = −10, 3.67 and 5.93 ([shi_values.out](audit/shi_values.out)) |
| [audit/conflict.py](audit/conflict.py), [audit/quadrature.py](audit/quadrature.py) | The comparison with Feldbrugge, Pen and Turok, including the integral ([conflict.out](audit/conflict.out), [quadrature.out](audit/quadrature.out)) |
| [audit/thresholds.py](audit/thresholds.py) | The offsets at which the counts settle, and four even variations of the counterexample ([thresholds.out](audit/thresholds.out)) |
| [audit/constants.py](audit/constants.py) | The constants of §6 of the proof ([constants.out](audit/constants.out)) |
| [audit/named_lenses.py](audit/named_lenses.py), [audit/gaps.py](audit/gaps.py) | The named lenses for offsets up to 10¹² ([named_lenses.out](audit/named_lenses.out), [gaps.out](audit/gaps.out)) |
| [audit/random_lenses.py](audit/random_lenses.py), [audit/asymptotic.py](audit/asymptotic.py) | 80 and 27 random lenses, with aligned and multiple poles, against the rule: no disagreement ([random_lenses.out](audit/random_lenses.out), [asymptotic.out](audit/asymptotic.out)). Slow, not part of `check.sh` |

In `random_lenses.out`, the count at β = 10¹⁰ differs from the number of pole locations for 48 of the 80 lenses. Those lenses were chosen to have many aligned or multiple poles.

![Contours for the four-pole lens](stack.png)

Left: the ascent contours of the four relevant saddles for 4/((1+z²)(4+z²)) at κ = 1, β = 100. Right: their images under g. The two orange rays are blocked by the segment of the upper pole.

**Referee fixes applied.** The conflict with Feldbrugge, Pen and Turok is resolved. Shi's assumption that ψ is positive is stated, and the example outside that class is marked. "Generic" is explained for all lenses and for even lenses. The sentence with Shi's hedge is quoted. The test is cited from §2.3. The warning about moderate offsets is added.

## Prior-work search, 22 December 2026

Two audits covered DataCite, Zenodo, arXiv, zbMATH Open, INSPIRE, Left to Solve, public code repositories, author pages and the open web.

**Gaps.** The search of citing papers is incomplete, because OpenAlex refused the queries. Semantic Scholar, OpenCitations and INSPIRE were used instead. The paper by Feldbrugge, Pen and Turok was read only in part. This is an active area, so new work may appear at any time. We make no claim of priority beyond "not found".

## What is open or not covered

- An explicit offset beyond which the count is final, as a function of the lens.
- Poles on the real axis, complex lenses, lenses that are not rational, and limits in which κ grows with β.
- A Lean proof.

## Use of AI

The proof, `contours.py`, `plot.py` and [NUMERICS.md](NUMERICS.md) were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` and this page were written by another (Anthropic's Claude), which also applied the referee's fixes. The work was directed by Finnegan Norris, who takes responsibility for the content. Please cite Shi for the observation, and Jow, Pen and Feldbrugge for the earlier diagram.

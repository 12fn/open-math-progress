# Where the central dip in the projected dispersion of an Einasto sphere begins

**In plain English.** The Einasto model is a standard description of dark matter haloes, with one shape number n. Astronomers look at how fast the matter moves along the line of sight, at each distance from the centre on the sky. Baes (2022) reports that this "velocity dispersion" falls steadily outwards if n is at most 1/2, and has a dip at the centre if n is larger than 1/2. We prove that the change happens at a larger value, n = 0.62724 to five digits. At n = 3/5, for example, there is no dip: the dispersion is largest at the centre and falls all the way out. The curves plotted in the paper are correct. It has no curve between n = 0.5 and n = 1, and the dip just above the true transition is far too small to see in any plot.

> **Checking status (22 December 2026):** hand proof with a short exact computation, **not in Lean**. Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by an AI referee from a different model family (Anthropic's Claude), which rederived every section and wrote its own programs before opening the author's. The referee found it sound and asked only for more precise numbers and clearer wording, which are supplied here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** Baes already claims both the decrease for n ≤ 1/2 and the central dip at larger n. Not found elsewhere: the central peak at n = 3/5, the corrected transition n\* = 0.627237841…, the uniqueness of that root, and the theorem that there is exactly one maximum above n\*. The search of citing papers is incomplete, because OpenAlex refused the queries.

## Exact statement

Take a spherical, self-gravitating Einasto model with density proportional to exp(−r^(1/n)) in suitable units, isotropic velocities, no truncation, and pressure that vanishes at infinity. Let σ(R) be the line-of-sight velocity dispersion at projected radius R, weighted by density, as given by the Jeans equation.

**Theorem.** There is a number n\* with

```math
0.627237841009447<n_*<0.627237841009448
```

such that

- for 0 < n ≤ n\*, σ is strictly decreasing from the centre to zero;
- for every finite n > n\*, σ strictly increases to exactly one maximum at a positive radius and then strictly decreases to zero.

n\* is the only solution in 0 < n < 1 of

```math
\Gamma(3n)\,\Gamma(1-n)\,I_3(n)=n\,\Gamma(n)^2 I_1(n),\qquad I_k(n)=\int_0^1\frac{u^2\,du}{(1+u^{1/n})^{kn}} .
```

**Scope below n = 1/2.** There the isotropic distribution function becomes negative, so no real isotropic system has these moments. That part is a formal result about the Jeans equation. The paper treats that range in the same way, with dashed curves. The disputed range 1/2 < n ≤ n\* is physically admissible.

## What the paper says, and what changes

M. Baes, [*The Einasto model for dark matter haloes*](https://doi.org/10.1051/0004-6361/202244567), A&A 667, A47 (2022) ([arXiv:2209.03639](https://arxiv.org/abs/2209.03639)), §4.1, p. 6:

> Models with n ≤ ½ have a monotonically decreasing line-of-sight velocity dispersion profile, whereas the profile for models with n > ½ have a central depression.

- **What does not stand.** The second half fails for 1/2 < n ≤ n\*. We use the meaning of "central depression" given on p. 5 for the intrinsic profile: a rise to a maximum, then a decrease. The paper says that the line-of-sight profiles behave "in a very similar way".
- **What stands.** The first half is right. The second half is right for every n > n\*. The paper's threshold 1/2 for the **intrinsic** dispersion is also right, and §7 of [PROOF.md](PROOF.md) proves it. Every curve in Fig. 3 agrees with the theorem. Nothing here points to a fault in the SpheCow software used for the paper.
- **Why the figure could not show it.** Fig. 3 jumps from n = 0.5 to n = 1. And just above n\* the dip is tiny, as the table shows (45-digit numerics, not a proof).

| n | Radius of the maximum, in units where the density is exp(−r^(1/n)) | Rise of σ from the centre to the maximum |
|---:|---:|---:|
| 0.63 | 0.0011 | 2 × 10⁻⁹ |
| 0.65 | 0.026 | 9 × 10⁻⁶ |
| 0.7 | 0.10 | 0.04 percent |
| 0.8 | 0.25 | 0.4 percent |
| 1 | 0.54 | 1.9 percent |

**Comparison with the published figure.** We read values off Fig. 3b and compared them with a separate integration. For n = 0.2, 0.5, 1, 2, 5, 10 and four radii each, the largest difference was below 0.14 percent, and below 0.04 percent for the solid curves. This is a graphical comparison, with no error bound.

For n = 3/5 the squared dispersion S = σ² falls from 0.0910559453 at the centre to 0.0910545357 at R = 0.01, 0.0649619208 at R = 1 and 0.0294448491 at R = 2, in the units of [PROOF.md](PROOF.md). The proof gives the slope of S against R² at the centre: it lies between −0.012188708305122 and −0.012188708305121.

## What was already known

- **Baes (2022)** gives the numerical study, the decrease for n ≤ 1/2, the central dip for larger n (with the wrong starting value), and the correct intrinsic threshold. The dynamical formulas are in Baes, Camps and Vandenbroucke, [SpheCow](https://doi.org/10.1051/0004-6361/202141281), A&A 652, A36 (2021).
- **Cardone, Piedipalumbo and Tortora** ([arXiv:astro-ph/0501151](https://arxiv.org/abs/astro-ph/0501151)) plot dispersions for these models at larger indices only (n above about 2.9).
- **Ciotti** (A&A 249, 99, 1991) and later authors study the Sérsic models. These fix the surface brightness and not the density in space, so the same index does not mean the same model.

**New as far as we found:** the items listed in the audit note above.

## Why it is true

A line of sight through the centre also passes through matter far from the centre, so the behaviour near the centre in space does not decide the behaviour on the sky. The projected dispersion squared is a weighted average of a simple function h along the line of sight. For n ≤ 1/2, h decreases and so does the average. For larger n, h has one peak. The sign of the central slope is then decided by the equation above, whose two sides cross exactly once. A separate argument shows that every stationary point of σ² away from the centre is a strict maximum, so there can be at most one.

## Check it yourself

```sh
sh check.sh        # the certificate and an independent integration, seconds
sh check.sh all    # also the referee's programs, about ten minutes
```

The first form needs only Python 3.8 or later. The second also needs mpmath, NumPy and SciPy.

| Program | What it does |
|---|---|
| [certify.py](certify.py) | Exact rational bounds for the interval around n\* and for the slope at 3/5 ([certify.out](certify.out)). Part of the proof |
| [compare.py](compare.py) | Floating-point integration from spherical shells ([compare.out](compare.out)). Not part of the proof. Its values of S at n = 3/5 are good to about 1 part in 100,000 only |
| [audit/nstar_iv.py](audit/nstar_iv.py) (written by the referee) | The same interval by a different series and separate interval arithmetic ([nstar_iv.out](audit/nstar_iv.out)) |
| [audit/shape.py](audit/shape.py), [audit/near.py](audit/near.py), [audit/second.py](audit/second.py) (written by the referee) | 45-digit study of the sign of the slope and of the curvature at the maximum ([shape.out](audit/shape.out), [near.out](audit/near.out), [second.out](audit/second.out)) |
| [audit/raw.py](audit/raw.py), [audit/rawcmp.py](audit/rawcmp.py) (written by the referee) | The dispersion straight from the definition, compared with the reduced formula ([rawcmp.out](audit/rawcmp.out)) |
| [audit/rise.py](audit/rise.py) | The table of small rises and the values of S above ([rise.out](audit/rise.out)). It uses the referee's `shape.py` |

The figure comparison is saved in [compare_figure.out](compare_figure.out). It needs page 5 of the published PDF converted to SVG, which we do not include: `pdftocairo -f 5 -l 5 -svg <paper>.pdf fig.svg`, then `python3 compare.py fig.svg`.

In `shape.out`, the column t² S''/S is accurate only to about 1 part in 10,000 or worse, as the referee points out. Use `second.out` for the curvature. At the upper end of the interval, `shape.out` shows only minus signs, because the rise there lies closer to the centre than its first sample. `near.out` finds it, at R of about 10⁻²⁴.

**Referee fixes applied.** Correct digits for S at n = 3/5. The size of the dip just above n\*. The facts that Fig. 3 has no curve between 0.5 and 1 and that the intrinsic threshold is right now stand at the start of the proof. One sentence in §6 is spelled out.

## Prior-work search, 22 December 2026

A first search covered DataCite, Zenodo, arXiv, zbMATH Open, MathWorld, Left to Solve and the open web. A second audit read the closest papers on Einasto and Sérsic models, the author's list of publications and the available citation lists. Neither found a correction to §4.1, nor the value 0.62724.

**Gaps.** The search of citing papers is incomplete, because OpenAlex refused the queries. Semantic Scholar, OpenCitations and INSPIRE lists were used instead. We make no claim of priority beyond "not found".

## What is open or not covered

- Truncated or anisotropic models, and dispersions averaged over an aperture.
- How the central value of σ depends on n.
- A Lean proof.

## Use of AI

The proof and its two programs were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` and this page were written by another (Anthropic's Claude), which also applied the referee's fixes. The work was directed by Finnegan Norris, who takes responsibility for the content. Please cite Baes for the model study and the dynamical formulas.

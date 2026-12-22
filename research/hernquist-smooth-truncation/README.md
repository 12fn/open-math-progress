# Narrow logit–normal edges make Hernquist models inconsistent

**In plain English.** The Hernquist model is a standard description of a galaxy and extends to infinity. Baes (2026) gives it a finite size: with one particular smooth function, the "logit–normal taper", Baes fades the density to zero just inside a chosen radius. If the fade is too abrupt, some orbits would need a negative number of stars, which is impossible. Baes shows numerically that this happens for many orbital structures. For the most tangential one in that family, the paper reports that every fade is allowed. We prove that this last statement fails for narrow fades: if the fade takes up 5% of the radius or less, but is not perfectly sharp, some orbits need a negative number of stars, for every truncation radius. The perfectly sharp cut is consistent, as Baes found.

**What this does not say.** It is not a result about smooth truncations in general. A referee built another smooth taper and found no negative value at the four widths it tried (floating point only). And 5% is what our proof reaches, not a threshold.

> **Checking status (22 December 2026):** hand proof plus a short exact interval computation, **not in Lean**. Written and self-checked by one AI agent (OpenAI GPT-6.3 Astra, via Codex), then checked by two separate AI referees. Both say sound and asked only for changes in the text around the theorem, which are made here. One of them was blind: a session of the author's model that saw only the proof and its certificate program. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** Baes's own Table 1 already shows that smooth tapers can fail for another orbital structure (isotropic), and Corollary 3(iii) of Kang covers the sharp model that we use as a control. Not found elsewhere: the smooth counterexample in the most tangential case, and the uniform theorem below. The search of citing papers is incomplete, because OpenAlex refused the queries.

## Exact statement

Source: M. Baes, [*Self-consistent dynamical models with a finite extent – V. Smooth radial truncations and phase-space consistency*](https://doi.org/10.1093/mnras/stag050), MNRAS 546 (2026) stag050 ([arXiv:2601.08361](https://arxiv.org/abs/2601.08361)). Units: parent mass, scale length and G equal to 1.

Truncate the Hernquist density at radius R with the paper's logit–normal taper of sharpness ξ. The fade occupies the radii from ξR to R, and ξ = 1 is the sharp cut. Take Osipkov–Merritt models, whose distribution function f depends only on Q = E − λL²/2, with λ ≥ −1/R². The value λ = −1/R² is the most tangential case. The potential is that of the truncated density, and no orbit goes outside R.

**Theorem.** For every R > 0, every 0.95 ≤ ξ < 1 and every λ ≥ −1/R², the function f determined by the density is negative at the energy Q\* = Ψ(R[1 − 0.95(1 − ξ)]). So no nonnegative f(Q) produces that density.

**Certified example.** For R = 4, ξ = 0.99 and λ = −1/16: Q\* = Ψ(3.962) lies in (0.1608, 0.1616) and f(Q\*) lies in (−0.0043, −0.0029).

## What the paper says, and what changes

In [§4.2, p. 6](https://backoffice.biblio.ugent.be/download/01KGHQNRV1G3BJN4CJEKS69G9Q/01KGHQTA3N478GMPZ3XZS4A8FY#page=6) Baes computes a critical sharpness ξ_crit numerically, for R = 2, 4 and 8. The caption of Fig. 5 says that all models with ξ ≤ ξ_crit are consistent. For λR² = −1 the text says (typography normalized):

> we find ξ_crit = 1 for all r_T, which means that all truncations are allowed, including the infinitely sharp truncation.

- **What stands.** The sharp cut with the most tangential orbits is consistent. If one asks only for the largest allowed ξ and includes the sharp cut, the answer 1 is right. The paper's example with R = 4 and ξ = 0.6 is not affected.
- **What does not stand.** The value 1 is not a threshold below which every model works. All models with 0.95 ≤ ξ < 1 fail, also in the limit as λ approaches −1/R² from above.
- **The paper's other values agree with our numerics.** In floating point we get the values of Table 1 that we checked (0.6723, 0.7061 and 0.7257 for R = 2, 4 and 8 with isotropic orbits, to within 0.0001). At λR² = −0.95 we get 0.840, 0.856 and 0.866, against 0.840, 0.857 and 0.866 as a referee read them from Fig. 5. Of the values checked, only the endpoint λR² = −1 differs.
- **What we do not know.** The paper does not list which widths and energies were evaluated at this endpoint. We do not know how the value 1 arose there, and we do not suggest an error in the software.

**Numerical, not proved.** At λR² = −1, where the paper has 1, the critical sharpness comes out as follows. A referee's separate program gives the same values.

| R | 2 | 4 | 8 |
|---|---:|---:|---:|
| critical ξ (floating point) | 0.880 | 0.895 | 0.904 |

## What was already known

- **Baes** introduced these models and made the numerical survey. Table 1 there (isotropic orbits) and Fig. 5 already show smooth fades that fail when λR² > −1. The consistency of the sharp, most tangential Hernquist model is in Baes's Paper II (MNRAS 519 (2023) 6065), as Paper V reports.
- **Sungwoo Kang**, [Zenodo 10.5281/zenodo.25512350](https://doi.org/10.5281/zenodo.25512350), 22 December 2026, studies **sharp** cuts. Kang refutes a separate hypothesis from Paper II and proves conditions under which sharp models are consistent. Kang's Corollary 3(iii) also covers the sharp Hernquist model that we use as a control in Section 5 of [PROOF.md](PROOF.md). Kang leaves smooth cuts open, so that work and ours answer different questions.
- **Ciotti and Pellegrini** ([MNRAS 255, 561, 1992](https://doi.org/10.1093/mnras/255.4.561)) gave a necessary condition for a nonnegative distribution function, restated for the Hernquist model by **Ciotti** ([ApJ 471, 68, 1996](https://doi.org/10.1086/177954), [arXiv:astro-ph/9605084](https://arxiv.org/abs/astro-ph/9605084), equations (4) and (13)). For large λ, inconsistency already follows in part of our range from that condition: where the core is untouched, λ > (1+4r)/[r²(1−2r)] for some r < 1/2 is excluded. The uniform statement and the tangential case do not follow from it. We read the 1996 preprint for this, not the 1992 paper.

**New as far as we found:** the smooth counterexample in the most tangential case, with its certified negative value, and the exclusion of all 0.95 ≤ ξ < 1 for this taper, uniformly in R and λ.

## Why it is true

The distribution function follows from the density by an Abel inversion. For the sharp, most tangential model the inversion has a positive boundary term at the edge. With this taper that term is zero for every width, and in a narrow fade the shape of the taper decides the sign. Two integrals of the taper matter. Both are negative (about −1.0 and −3.8), and the effect of gravity changes each by less than 0.89, for all R at once.

## Check it yourself

Run in this folder. Each program takes a few seconds at most. The first two need Python 3.8 or later and nothing else. The third needs NumPy.

```sh
nice python3 -B certificate.py            # exact, part of the proof
nice python3 -B raw_check.py              # floating point, not part of the proof
nice python3 -B critical_sharpness.py     # floating point, not part of the proof
```

- [certificate.py](certificate.py) encloses the two integrals and the example with outward-rounded integers. It prints bounds in millionths. The last line should be `f in millionths (-4195, -3005)`.
- [raw_check.py](raw_check.py) recovers f in another way, by fitting shells of orbits directly to the density. It gives about −0.00328 for the example, negative values at the other narrow fades tested, and positive values for ξ = 0.6 and for the sharp cut.
- [critical_sharpness.py](critical_sharpness.py) makes our numerical values of the critical sharpness quoted above.

All three were run from this folder on 22 December 2026 with these results.

**What the referees did.** Both compared the statement with the paper, rederived the inversion and the estimates, read the interval program and confirmed its values with their own code. The first asked for the second program to be supplied, for one substitution to be stated, and for the restriction to orbits inside R to stay explicit. The second asked for the limits on scope, the credit to Kang and Paper II, and the comparison with the paper's other values. All are done. Points recommended to a human reader: the convention for orbits outside the edge, the reading of Fig. 5, the support argument with bound velocities, and the cancellation in formula (7).

## Prior-work search, 22 December 2026

Two searches covered arXiv, zbMATH Open, MathWorld, Left to Solve, Zenodo and the open web, among others, for corrections to the paper and for truncated Hernquist models with tangential orbits. Neither found an earlier disproof of this statement. The first one missed Kang's preprint of the same day.

**Gaps:** the search of citing papers is incomplete, because OpenAlex refused the queries. OpenCitations and Crossref listed no citations, and Semantic Scholar had no record under the DOI. We make no priority claim.

## What is open or not covered

- A proof of the true critical sharpness in the most tangential case.
- Other tapers, other density profiles, and distribution functions that do not depend on Q alone.
- Dynamical stability.
- A Lean proof.

## Use of AI

The proof and its two programs were written by an AI system (OpenAI's GPT-6.3 Astra). This page and `critical_sharpness.py` were written by another (Anthropic's Claude). The work was directed by Finnegan Norris, who takes responsibility for the content. Please cite Baes for the models and the numerical survey.

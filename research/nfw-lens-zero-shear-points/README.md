# An ellipsoidal NFW lens has exactly two zero-shear points

**In plain English.** The NFW profile is the standard model for a dark-matter halo. Seen as a gravitational lens, a flattened halo shears the images of background galaxies almost everywhere. Heyrovský and Karamazov (2024) already state that for every nonzero flattening the shear vanishes at a pair of points on the short axis, one on each side of the centre, and they compute where. We prove that there are no others.

> **Checking status (22 December 2026):** hand proof, **not in Lean**. Written and self-checked by one AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a blind AI referee that saw only the proof and its two programs, and wrote its own code before it opened them. Verdict: sound, with one citation to correct. The referee was a separate session of the same AI model as the author, so shared blind spots are possible. A second blind referee from a different model family (Anthropic Claude) also found the proof sound, tested it with its own programs, and asked for wording fixes, which are done. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** The pair of points, for every nonzero eccentricity, and the equation for their position are due to Heyrovský and Karamazov. Not found elsewhere: the proof that there are no other zeros and that each crossing is simple, the criteria on the profile, and the examples with several pairs. The search of citing papers is incomplete, because OpenAlex refused the queries.

## Exact statement

Take the isolated lens of [Heyrovský and Karamazov, arXiv:2404.00169v2](https://arxiv.org/pdf/2404.00169v2#page=13) ([A&A 690, A19, 2024](https://doi.org/10.1051/0004-6361/202450189)), with NFW density on similar ellipsoids. The **surface density** is then constant on similar ellipses. Let their eccentricity be 0 < e < 1, let q = √(1 − e²), and let the strength be κ_s > 0.

**Theorem.** Away from the centre, the shear (γ₁, γ₂) vanishes at exactly two points. They are (0, ±q·a\*) on the minor axis, where a\* > 0 depends on e but not on κ_s. Both are simple zeros of the map (γ₁, γ₂).

Section 5 of [PROOF.md](PROOF.md) says when the same count holds for other surface profiles K(a), positive, strictly decreasing and continuously differentiable, under a mild growth condition at the centre. Let p = −d log K / d log a be the logarithmic slope.

- **If p is nondecreasing:** at axis ratio q there is exactly one pair if and only if a certain number c_q between 0 and 1, given by an integral equation, lies strictly between the inner and outer limits of p. There is exactly one pair for every 0 < q < 1 if and only if the inner limit is 0 and the outer limit is at least 1.
- **If p may fluctuate:** it is enough that p has limits on either side of c_q and passes through c_q once.
- **If K is only strictly decreasing:** there can be arbitrarily many pairs, even for finite sums of concentric Gaussians.

## What was already known

- **Heyrovský and Karamazov** gave the model, state the pair of points for every nonzero eccentricity, and give the root equation (46), which they solve numerically. In §4.3.3, p. 13, they use "the positive root" of γ₁(0, x) = 0. We found no proof there that there is only one root.
- **M. Karamazov's 2022 doctoral thesis**, §4.4.5, printed p. 123, already describes a pair of zero-shear points caused by ellipticity, in a cluster with subhalos. This comes from the prior-work audit; the authors of this page have not read that passage.
- The real integral formulas for the deflection and its derivatives are in [Keeton's catalogue](https://arxiv.org/pdf/astro-ph/0102341#page=5), which credits Schramm (1990).
- The key step, that a marginal of a log-concave function is log-concave, is Prékopa's theorem. We adapt the transport proof in [Saumard and Wellner, Theorem 3.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC4847755/), because we need the strict version.

**New as far as we found:** the proof that these are the only zeros and that they are simple, the criteria for other profiles, and the examples with several pairs.

## Why it is true

The mixed component γ₂ has a strict sign inside each quadrant, so zeros can lie only on the axes. On the long axis one derivative of the deflection is always too large for the shear to vanish. On the short axis, divide the corresponding derivative by the local surface density. Zero shear means that this ratio is 1. The ratio starts at 2q/(1+q) < 1, tends to infinity, and strictly increases, because the projected NFW profile gets steadily steeper on a log-log plot.

## Check it yourself

Python 3.9 or later, standard library only. Run in this folder. Each takes a few seconds at most.

```sh
nice python3 -B coefficients.py    # exact integers
nice python3 -B checks.py          # floating point
```

- [coefficients.py](coefficients.py) checks the algebra that links our integrals to the printed formulas (30), (31), (35), (36) and (46). It prints "All coefficient identities passed on the 7 x 7 x 5 integer grid."
- [checks.py](checks.py) compares separate evaluations of the shear at 88 positions (all differences below 3·10⁻⁹) and scans the minor axis at seven eccentricities. It finds one sign change each time. It first prints a rounding error of 0.00325 at one circular point, where the printed formula loses accuracy in ordinary double precision, and then replaces that value with a 50-digit one. Examples of y in the paper's scaled units: 0.00530 at e = 0.6, 0.1028 at e = 0.9, 0.1317 at e = 0.973. This is evidence only, and these decimals are not certified.

The proof does not depend on either program. Both were rerun from this folder on 22 December 2026 and passed.

**What the referees did.** The first rederived the formulas from the source, including the sign of the complex square root, the strict monotonicity step and both directions of the criterion in Section 5. It corrected the A&A article number and noted that "simple" must refer to the components of the shear. Both are done. Points it recommends to a human reader: strictness after transport, and the comparison of survival ratios in Section 5.2. The second referee computed the shear directly from the surface density at 25 pairs of flattening and radius, counted the zeros at 13 eccentricities, tested the Section 5 criteria on several hundred random profiles, and settled the question of the deflection convention for slowly decaying profiles.

## Prior-work search, 22 December 2026

Two searches covered arXiv, zbMATH Open, MathWorld, Zenodo, Left to Solve and the open web, among others, for zero-shear points, umbilics of elliptical lenses and uniqueness for general profiles. Neither found an earlier proof of the count. The closest other work, by Meena and Bagla ([2020](https://doi.org/10.1093/mnras/stz3632), [2023](https://arxiv.org/pdf/2304.08326)), makes the **potential** elliptical, not the surface density.

**Gaps:** the search of citing papers is incomplete. OpenAlex refused the queries, and Semantic Scholar was not available in the first search. OpenCitations and Crossref both report four citing papers. We screened their titles and the abstracts we could get, and none appears to treat this question. We make no priority claim.

## What is open or not covered

- External shear, reduced shear, elliptical potentials, and halos with an extra point mass.
- Critical umbilics, which need convergence 1 as well as zero shear. The two points reach convergence 1 together, at one strength given in Section 4 of the proof.
- Whether the separation of the two points has only one maximum as e varies (Fig. 6 of the source).
- A Lean proof.

## Use of AI

The proof and the programs were written by an AI system (OpenAI's GPT-6.3 Astra), and this page was written by another (Anthropic's Claude), under the direction of Finnegan Norris, who takes responsibility for the content. Please cite Heyrovský and Karamazov for the model, the two points and their positions.

# The magnifications of three lensed images never add up to an exact constant

**In plain English.** A round dark-matter halo can act as a gravitational lens and show three images of one distant source. Give each image its magnification with a plus or minus sign and add them up. For some simple lenses this sum is the same wherever the source is. For a family of halo models that includes the NFW, super-NFW and Hernquist profiles, Torres-Ballesteros and Castañeda reported in 2025 that the sum varies, except at one special strength for each model. We prove that there is no such strength: the sum always varies a little, for every model in the family. This is what the first version of their preprint said in 2024. In practice their rule holds up well. At the strengths they quote, the sum varies by less than 0.58%, within the 1% that they allow.

> **Checking status (22 December 2026):** hand proof for the main theorem, interval arithmetic for the certified percentages, **not in Lean**. Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by an AI referee from a different model family (Anthropic's Claude), which wrote its own programs before opening the author's. The referee found no error in the mathematics, the constants or the interval certificate. It asked for a fairer account of the source and for clearer hypotheses, which is done here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** The authors themselves observed the variation numerically, and the behaviour of the faint central image follows from published formulas. Not found elsewhere: a proof for every outer slope and every strength, and certified bounds.

## The source

D. A. Torres-Ballesteros and L. Castañeda, MNRAS 540 (2025), 3150–3169, [DOI 10.1093/mnras/staf922](https://doi.org/10.1093/mnras/staf922), [arXiv:2406.07695](https://arxiv.org/abs/2406.07695). The lenses are spherical, with density proportional to 1/(s(1+s)^(n−1)) at scaled radius s. The outer slope is n > 2: n = 3 is NFW, n = 7/2 is super-NFW and n = 4 is Hernquist. The strength κ₀ is the characteristic convergence, and I is the sum of the signed magnifications.

- **Version 1** (June 2024, §§5.2 and 6) says that for a fixed κ₀ the sum "is not constant (strictly speaking)".
- **Version 2 and the journal** (2025) say in the abstract: "Additionally, I is constant only for a specific κ₀, which is different for each model." The values are near 5.9, 4.5 and 3.1.
- The authors saw the variation that remains there. The caption of their Fig. 10 says that "the small deviations from a constant line that can be observed, are the result of the uncertainties in finding" the special strength.

**What this page changes, and what stands.** The deviations are not a matter of finding the strength more precisely: no value of κ₀ removes them. The observation that the sum varies in general is right, and so is the practical point that it is constant to about 1% over a range of strengths. The lens models and formulas of the paper are not in question.

## Exact statement

**Theorem.** Take any real n > 2 and any κ₀ > 0. Inside the radial caustic (0 < y < Y, where y is the source position) there are exactly three images, and I(y) is not constant on any open interval of source positions. With A = κ₀ Γ(n−1)/√π and V the limit of I at perfect alignment,

I(y) = V + 1/(A² log²(1/y)) + O(log log(1/y) / log³(1/y)) as y → 0.

An explicit lower bound for the spread Δ = sup I − inf I, for the three named lenses and every strength, with p = n − 1:

Δ > 0.9 / (A² [15 + 3p log(1 + πA)]²).

**A more general local theorem** ([PROOF.md](PROOF.md), §2). The same conclusion near alignment holds for a circular lens if its surface density diverges like log(1/r) at the centre, and if away from the centre the aligned source has only finitely many Einstein rings, all simple and slightly smoother than C². There is also a version without circular symmetry, for a shear that is a fixed fraction below 1 of the convergence and finitely many regular outer images. These are statements about sources near alignment. They do not give the number of images elsewhere. A construction in §2.3 shows that C² smoothness alone is not enough.

## How large is the variation?

**At the quoted strengths** (certified by interval arithmetic, for all source positions inside the caustic):

| Lens | κ₀ | V | Spread, as a percentage of V |
|---|---:|---:|---|
| NFW | 5.9 | 1.35601 | between 0.5496 and 0.5500 |
| super-NFW | 4.5 | 1.24915 | between 0.5774 and 0.5780 |
| Hernquist | 3.1 | 1.18217 | between 0.5670 and 0.5680 |

These percentages are relative to the alignment limit V. The authors compare with the mean over their sample, which gives slightly smaller numbers.

**Tuning gains almost nothing** (floating point, not certified; relative to the mean):

| Lens | Smallest possible spread | At κ₀ | At the quoted κ₀ |
|---|---:|---:|---:|
| NFW | 0.495% | 6.107 | 0.547% |
| super-NFW | 0.508% | 4.693 | 0.575% |
| Hernquist | 0.490% | 3.255 | 0.565% |

**Over the authors' whole ranges**, 4.5–7.8, 3.5–6 and 2.4–4.3, the spread is certified to be more than 0.002 in absolute terms and more than 0.18% of V.

**Near the lower ends of those ranges** the spread exceeds 1.1%, certified at κ₀ = 4.55, 3.55 and 2.45. The excess over 1% comes only from sources extremely close to alignment: within 0.29%, 0.18% and 0.07% of the caustic radius (floating point). That is less than one hundred-thousandth of the caustic area. A grid of sources that starts further out does not see it, so the authors' ranges look like correct results for a finite grid.

**Their own numbers agree.** According to the prior-work audit, the authors' public notebook already prints sampled spreads of 0.00574, 0.00547 and 0.00507 in absolute terms, at nearby strengths and without the innermost 1% of source positions. Our full spreads at the quoted strengths are 0.00745, 0.00721 and 0.00670. They are larger because they include that inner region.

## Why it is true

The faint third image sits near the centre of the halo, where the surface density grows like a logarithm. As the source approaches alignment, its magnification dies out only like 1/log²(1/y). The two bright images together approach their limit much faster, like y². So the faint image always leaves a remainder that nothing can cancel. The sum is an analytic function of y inside the caustic, so if it were constant on any short interval it would be constant everywhere.

## What was already known

- **Torres-Ballesteros and Castañeda (2024, 2025):** the model family, its lensing formulas, the variation of the sum for the three named profiles, and the practical 1% criterion.
- **Karamazov, Timko and Heyrovský** ([arXiv:2103.16965](https://arxiv.org/abs/2103.16965), 2021, Eqs. 15–17 and A2–A4): the logarithmic behaviour of the NFW Jacobian at small image radius. Together with the source paper's own series, a change of variables gives the leading term 1/(A² log²(1/y)). We do not claim that term.
- **Wei, Chu and Shu** ([arXiv:1804.07339](https://arxiv.org/abs/1804.07339), 2018): numerical sums for NFW, nearly constant.

**New as far as we found:** the proof that no strength makes the sum constant, for every n > 2, the certified bounds, and the general local theorem under the hypotheses above. Before this, only the three named lenses had been treated, and only numerically.

## Check it yourself

```sh
python3 -m pip install python-flint==0.9.0
sh check.sh        # under a minute
sh check.sh all    # also the referee's programs, about five minutes
```

The first form needs Python 3 with python-flint. The second also needs mpmath, SymPy, NumPy and SciPy. Set `PYTHON` to choose an interpreter, and `PYTHON_SCIPY` if NumPy and SciPy live in another one.

| Program | What it does |
|---|---|
| [certify.py](certify.py) | The certified bounds, with outward rounding. `python3 certify.py 208` repeats them at 208 bits ([144 bits](certify.out), [208 bits](certify-208.out)) |
| [brute.py](brute.py) | A separate floating-point check from the projection integral ([brute.out](brute.out)) |
| [audit/own.py](audit/own.py) (written by the referee, like all programs in `audit/`) | The three quoted cases in 30-digit arithmetic, by direct integration ([own.out](audit/own.out)). Takes about four minutes |
| [audit/scan.py](audit/scan.py), [audit/scan2.py](audit/scan2.py), [audit/thr.py](audit/thr.py), [audit/sampling.py](audit/sampling.py) | The floating-point numbers above, and a sweep over 131 lenses ([scan](audit/scan.out), [scan2](audit/scan2.out), [thr](audit/thr.out), [sampling](audit/sampling.out)). They use [audit/fast.py](audit/fast.py) |
| [audit/tiny.py](audit/tiny.py), [audit/counter.py](audit/counter.py), [audit/shear.py](audit/shear.py) | Sources extremely close to alignment, the construction of §2.3, and NFW with shear ([tiny](audit/tiny.out), [counter](audit/counter.out), [shear](audit/shear.out)) |
| [audit/dots.py](audit/dots.py), [audit/symb.py](audit/symb.py) | The derivative formulas used by the certificate and the proof ([dots](audit/dots.out), [symb](audit/symb.out)) |

In [scan2.out](audit/scan2.out), three cases are marked BAD only because a ratio that should be at least 1 was rounded to 1 − 10⁻¹⁵, and three setups with n = 12 failed because the search bracket was too short. `dots.py` repeats two of those three with a wider bracket, and they pass.

**Referee fixes applied.** The caption of Fig. 10 is quoted and answered. The tuning table, the size of the inner region and the sensitivity of the lower ends are added. Two hypotheses in §2 are spelled out. The run at 208 bits no longer needs an edit of the program.

## Not checked

- **The published correction**, [staf2238](https://doi.org/10.1093/mnras/staf2238) (December 2025), has not been read by the author of the proof, by the referee, or by any person working on this. The prior-work audit, an AI system, reports that it changes four equations typographically, (75), (77), (80) and (C5), and adds a reference, and that the lens equation and the reported sums are unchanged. We have not confirmed that. The theorem is derived from the density, so it does not depend on it. Read the correction before relying on our account of the paper.
- The typeset journal version. Quotations and equation numbers are from version 2 on arXiv. The quotation from version 1 and the notebook figures are taken from the prior-work audit.
- The interval certificate relies on the libraries Arb and python-flint.
- Extended sources, noise, missing images and detectability. The results are for ideal point sources with all three images included.

The searches found no paper citing the source other than its correction. Two services limited our queries, and one recent deposit could not be opened. We make no claim of priority beyond "not found".

## Use of AI

The proof, `certify.py` and `brute.py` were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude). Another Claude agent applied the referee's fixes and wrote this page, which has not been refereed separately. The work was directed by Finnegan Norris. Please cite Torres-Ballesteros and Castañeda for the model and the observation, and Karamazov, Timko and Heyrovský for the central image.

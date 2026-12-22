# Does the error in a cosmological distance formula always get smaller?

> **Checking status (22 December 2026) — AI-generated, read by two AI referees, no human review.** The referee checked the main proofs and traced a likely source of the mismatch. **Re-checked on our other machine by a separate AI session** (also Claude): it derived the theorems again, recomputed every table entry and found no mathematical error. It asked us to remove one unsupported sentence about practical effect, which is done. It had no network, so it did not check the source papers, the data taken from them or the prior work. The [five-digit formula](five-digits.md) was written by an AI referee and checked by two more AI sessions. Lean checks part of the main proof.

**Yes for Adachi and Kasai’s exact Padé fractions. With the printed decimals, the error can grow as redshift or matter density increases.** Both versions miss both accuracy limits for gravitational lenses. In those two lens tests the largest error amounts to **at most 0.0016 magnitude** to two significant figures. That is far below the scatter of about 0.1 magnitude in a single supernova distance. We did not study its effect on averages over many objects.

[Proof](proof.md) · [Five-digit formula](five-digits.md) · [Prior work and credit](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Lean coverage](lean/faithfulness.md) · [Referee report](audit-opus/AUDIT.md)

## In plain words

If we know how much light a star emits, its apparent brightness tells us its *luminosity distance*. A model of the expanding universe also predicts that distance from redshift, the stretching of the light’s wavelength. The prediction usually takes an integral. Masaru Adachi and Masumi Kasai gave a useful shortcut for a flat universe with matter and a cosmological constant. It uses a ratio of two cubic polynomials.

Does the shortcut become more accurate for more distant sources? The answer turns on a few digits. Take the matter density parameter to be 0.3. With the coefficients in Eq. (1.2), the distance at redshift 0.5625 is about 0.00789% too large. At redshift 3 it is about 0.02925% too small. The size of the error has more than tripled. Keep redshift 3 and raise the density parameter to 0.4. The error grows again, to about 0.04473%.

**These effects have a history.** Amanda Farah’s [2024 wcosmo notebook](https://github.com/ColmTalbot/wcosmo/blob/27358c6e2930c0cdd6955afd7e2aded450ae67fd/examples/accuracy_comparisons_with_astropy.ipynb) already shows both reversals. A [2013 plot by Wei, Yan and Zhou](https://arxiv.org/pdf/1312.1117v1#page=6) already shows the exact cubic’s errors at the two source redshifts. Those values exceed both lens limits at lens redshift zero. Our contribution is the proof, the rounding diagnosis and the certified repairs.

## What the paper says

[Adachi and Kasai, §2 next to Fig. 1](https://arxiv.org/pdf/1111.6396#page=3) state: “Since our method is based on the Taylor expansion and the Padé approximant with respect to x = a³(1 − Ωm)/Ωm, it is evident that the error in our method decreases monotonically with increasing redshift z (or increasing Ωm), i.e., with decreasing x.” They give no range and do not say whether this means the exact fractions or the decimals of Eq. (1.2), so both are tested here. The §4 tolerances explicitly refer to Eq. (1.2).

The [2012 paper in *Progress of Theoretical Physics* 127, 145–152](https://doi.org/10.1143/PTP.127.145) defines error in Eq. (2.12) as the absolute difference divided by the true distance, in percent. We use the exact integral as the reference. The question concerns the distance error. The function $`\Phi`$ in the shortcut has its own monotonicity properties.

**Theorem.** For the standard filled beam, let $`0<\Omega_m<1`$ and $`0\le z_1<z_2<\infty`$. With the [fractions in Eqs. (2.6)–(2.11)](https://arxiv.org/pdf/1111.6396#page=2), the shortcut always overestimates the distance. Its error strictly decreases when any one of the source redshift $`z_2`$, lens redshift $`z_1`$ or matter density parameter $`\Omega_m`$ increases with the others fixed. At $`\Omega_m=1`$ the formula is exact. Luminosity distance uses $`z_1=0`$.

## Why rounding matters

Think of dividing the light path into short steps. The ratio of approximate to true distance is an average of the ratios on those steps, weighted by their true lengths. In the coordinate used in the [proof](proof.md), the local ratio is

```math
R(x)=\sqrt{1+x}\,[\Phi(x)+6x\Phi'(x)],\qquad
x=\frac{1-\Omega_m}{\Omega_m(1+z)^3}.
```

For the fractions, $`R`$ starts at 1 and increases strictly. Increasing either redshift moves one end of the averaging interval towards smaller $`x`$. Increasing the density moves both ends that way. Each change lowers the average.

The slope at zero is $`1/2-7(q_1-p_1)`$, where $`p_1,q_1`$ are the linear coefficients of the numerator and denominator. Their exact difference $`q_1-p_1=1/14`$ gives slope zero. In print the difference is $`1.392-1.320=0.072`$. Now the slope is $`-0.004`$. The local ratio dips below 1 before rising again. This explains how the average can cross 1 and the absolute error can start to grow.

## Two tests for gravitational lenses

A foreground galaxy can bend light from a more distant source. The distance between them enters the calculation. [Section 4](https://arxiv.org/pdf/1111.6396#page=5) gives two limits at $`\Omega_m=0.3`$. Each must hold for **every** lens redshift from zero up to, but excluding, the source redshift. The table gives certified intervals for the **maximum absolute percentage error** over that whole range.

| Formula | Source at 1 | Source at 3 |
|---|---:|---:|
| Paper’s limit | < 0.02% | < 0.01% |
| Printed Eq. (1.2) | (0.0739914, 0.0739915)% | (0.0507699, 0.0507700)% |
| Exact fractions | (0.0333406, 0.0333407)% | (0.0173314, 0.0173315)% |
| Withdrawn 2010 version | (0.0214516, 0.0214517)% | (0.0087735, 0.0087736)% |
| One change | (0.0174912, 0.0174913)% | (0.0079120, 0.0079121)% |
| Two extra digits | (0.0162275, 0.0162276)% | (0.0084168, 0.0084169)% |

The errors in these lens tests are small. The largest, 0.074%, is 0.0016 magnitudes, far below the scatter of about 0.1 magnitudes in a single supernova distance. The point is that the stated accuracy is not met, not that published cosmology changes.

The magnitude equivalent is $`5\lvert\log_{10}(d_{\rm approx}/d_{\rm true})\rvert`$, about 0.001607 at the worst lens. The scale above refers only to these two tests. The printed formula does worst near lens redshifts 0.499 and 0.311 respectively. Even at lens zero, it misses both limits.

## How to meet the limits

The simplest repair changes one printed coefficient, 1.320 to 1.3205. That is half of the 2.641 in the authors' 2010 preprint. If instead each changed coefficient must be the exact value correctly rounded to more significant digits, one change is never enough and two extra digits are needed. The following choice achieves that minimum:

```math
\Phi_{\rm mixed}(x)=
\frac{1+1.3204x+0.4415x^2+0.02656x^3}
     {1+1.3919x+0.5121x^2+0.03944x^3}.
```

The paper calls the coefficients before normalization $`b_i,c_i`$. The normalized coefficients are $`p_i=b_i/2`$ and $`q_i=c_i`$. No uniform number of significant digits on the six normalized coefficients works. Rounding the original $`b_i,c_i`$ to four significant digits **before** dividing the $`b_i`$ by two gives exactly the one-coefficient repair 1.3205.

Both repairs meet the lens limits. Both still allow reversals. A [separate five-digit formula](five-digits.md) preserves strict decrease **and** meets both limits. It changes all six coefficients. We do not know the best possible accuracy with five digits.

## Where the mismatch probably came from

The authors' withdrawn first preprint, [arXiv:1012.2670v1](https://arxiv.org/pdf/1012.2670v1), Eq. (2), prints the numerator as 2 + 2.641x + 0.8830x² + 0.05313x³ with the same denominator. Halving 2.641 gives 1.3205, but the later version prints 1.320. The 2010 coefficients reproduce the plotted curve in Fig. 1 of 1111.6396 to 0.0002 percentage points and 14 of the 15 Table I entries with Ωm < 1. Their largest lens errors are 0.0215% and 0.0088%, in line with the stated 0.02% and 0.01%. So the published tolerances appear to describe that earlier rounding, not Eq. (1.2) as printed. This is inferred from the numerical match. The authors have not confirmed it.

**One distinction matters for a strict bound.** The 2010 formula also halves 0.05313 to 0.026565, although the exact value 0.05312495 rounds to 0.05312. At lens zero and source 1 its error is 0.02145%, **above** 0.02%. The one-change repair keeps the later cubic coefficient 0.02656 and gives 0.01749% there. The [numerical comparison](PRIOR_WORK.md) supports an explanation of the figures, without establishing which coefficients were used.

## Verification and limits

Lean 4 with Mathlib proves overestimation and strict decrease in source redshift and density for the exact cubic in scaled variables, strict decrease of the exact formula's error with lens redshift, sharp local bounds, the coincidence limit and two printed reversals starting at $`(\Omega_m,z)=(10/21,0.03)`$. At density 1 the formal error is zero by definition. The change of variables, identification of the Padé fractions, numerical examples at density 0.3, curve classification and all-order theorem are outside Lean. The lens tolerances and the repairs are also outside Lean.

The bounds treat the decimal coefficients as exact numbers. They do not bound floating-point cancellation, compare against competing methods or address the empty beam.

## Running the checks

Run `bash verify.sh` here with Python 3.9 or later. The [rational verifier](checks/verify.py) checks the bounds and rounding claims. [Nine changes](checks/mutate.py) to its certificate must be rejected. [A separate program](checks/five_digits.py) checks the five-digit formula. The [historical check](checks/history.py) verifies the 2010 bounds and compares the digitized figure numerically.

The script also rebuilds the [Lean proofs](lean/faithfulness.md) if Lean and a built Mathlib are available. Set `FC` to the [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout. We used Lean 4.33.1. If SymPy and mpmath are installed, the script also runs the [filled-beam part of the referee’s program](audit-opus/check_opus.py) as a numerical cross-check.

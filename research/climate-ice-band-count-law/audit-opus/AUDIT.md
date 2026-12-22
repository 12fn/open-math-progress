# Referee report: sharp many-band law for the two-threshold climate equation

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

22 December 2026. Written by an AI referee (Anthropic Claude) from the author's files, the published article and new programs in this folder. No human has checked it. No author file was changed.

## Verdict: SOUND WITH FIXES

I found no error in the mathematics. The turn map, the counting argument, the completeness argument at the critical forcing and the displacement ceiling all survived. Numbers recomputed from the differential equation by separate code agree with every printed constant.

The write-up is not ready for a stranger. README.md never states the equation, gives no units or formulas, and uses internal language. Fixes 1 to 4 below are required before publication. Fix 5 is recommended.

## Claims

| Claim | Status | Basis |
|---|---|---|
| Critical forcing 297.391194823850 to ...851 | Holds | Recomputed: 297.39119482385024824 |
| Exactly one even branch per sign for each large m, on a single interval | Holds, for unspecified "large" | Proof re-derived. Scan at the critical forcing finds exactly one per sign for each N from 1 to 383 |
| Amplitude limits 2.19758562..., 2.34106384... | Holds | Formula gives 2.19758562615 and 2.34106384544. Extrapolated shooting gives 2.1975856326 and 2.3410638461 |
| R = 18.2193732... | Holds | Formula gives 18.219373214651. Extrapolated shooting gives 18.219373073 and 18.219373245 |
| Endpoint, width and overlap formulas with their errors | Holds | Re-derived. At m = 180 the shot overlap is 0.1009374, formula 0.1009376 |
| Infinite but countable total at the critical forcing, finite at nearby ones | Holds | Compactness and analyticity argument read line by line |
| Total 2R/\|Q-Q*\| + O(1) nearby | Holds | Proof re-derived. Scans and window ends agree (below) |
| Odd N gives a distinct reflected pair | Holds | Proof, and direct shooting at N = 41, 81, 161, 321 |
| Four profiles for each large number of icy land components | Holds | Counting checked. Components touching a coast must be included |
| Displacement ceiling C/\|alpha\| + O(1), C = 0.173530925... | Holds | Formula gives 0.173530925154. Shooting through N = 319 extrapolates to 0.173530927 |
| Mean and sea-edge limits at the critical forcing | Holds | At m = 80, 81 the scaled mean shifts are 6.43378 and -3.28397, inside the claimed intervals. Scaled sea-edge shifts are 0.18863 and -0.10057 |
| Same law for nearby coefficients | Holds as a local statement | Hypotheses are sufficient. A distant second set also follows the formulas (below) |

## The eight points

**1. Turn map.** Signs and formulas re-derived by hand. The remainder terms are genuinely differentiable: the exact map is smooth by the implicit function theorem and stays smooth after the powers of k are divided out, including at k = 0. Derivatives of up to N iterates are bounded by a factor (1 + C/N)^N, so uniformity holds. I also measured the orders from the equation at x = 0.2 for k between 0.016 and 0.0009. The change of k is of order 3.000 in one step and 4.00 over a pair. The position error is of order 2.000 in one step and 3.000 over a pair. These are the claimed orders.

**2. Uniqueness and intervals.** The two end phases are strictly monotone in the forcing, so each type occupies one interval. The crossings at the coast at the interval ends have nonzero flux, so they are not tangencies. One convention needs stating: at one end of an interval the contact profile keeps the count N, and at the other end the last arc has shrunk to zero length and the profile belongs to a lower count. README.md does not say this.

**3. Completeness.** A global argument is given and I found no gap. A large count forces small energy on land, which forces every such solution onto the single ocean family, not just the constructed ones. For bounded counts, infinitely many solutions would give a continuum of pole temperatures by analyticity. That continuum would have to end at a coast or pole contact, and the interval checks exclude all of those. I traced the cases of an icy pole, a warm pole, a pole at threshold, a shrinking polar cap, a second ice segment and propagation to the opposite coast, and found none missing. The result depends on excluding intermediate absorption at the threshold. If it were allowed, land held at exactly -1 degrees would be one more equilibrium.

**4. Nonsymmetric solutions and displacement.** The joint limit is handled correctly. Any match requires the forcing to be within C'/N of the critical value of both coasts separately, which bounds N times the displacement before any limit is taken.

**5. Interval arithmetic and independent numbers.** certify.py and constants.py were read in full and rerun, both PASS, as did samples.py. My solver uses 34 digits and works from the equation. It compares with direct shooting at m = 20, 40, 80, 160, with odd counts, and with displaced double contacts.

A separate scan shoots from the left pole across the sphere and assumes neither symmetry nor the ocean classification. At the critical forcing it finds one solution per sign for each N from 1 to 383. Above that the grid runs out of resolution and misses some. It finds 12 solutions with N = 0 and misses at least one, the mirror image of a listed solution near a grazing sea contact, so the true number is at least 13. This contradicts nothing claimed.

Nearby totals:

| Change of forcing | Shift (radians) | Total found | 2R/delta |
|---:|---:|---:|---:|
| 0.8 | 0 | 55 | 45.6 |
| 0.4 / -0.4 | 0 | 103 / 103 | 91.1 |
| 0.2 / -0.2 | 0 | 189 / 187 | 182.2 |
| 0.1 / -0.1 | 0 | 373 / 375 | 364.4 |
| 0.05 / -0.05 | 0 | 719 / 717, too low | 728.8 |
| 0 | 0.005 | 77 | 69.4 |
| 0 | 0.001 | 355 | 347.1 |
| 0.1 | 0.001 | 187 | 177.8 |

Here delta = |Q-Q*| + V cos(pi/8)|alpha|. The rows for changes of 0.1 and 0.05 without a shift, and for a shift of 0.001 alone, use a finer scan for N above 60. They assume two solutions for each N from 1 to 60 and 14 for N = 0. The totals at 0.05 are too low because the scan misses solutions. I settled this by computing the window ends directly. At a change of +0.05 the even types with a warm equator exist for N = 362 and 364 but not 366, and with an icy equator for 360 and 362 but not 364. The scan had missed several of them. The cutoff R/0.05 = 364.4 is therefore confirmed.

**6. General coefficients.** The hypotheses are enough: strict land forces of both signs, a single smooth ocean family with nonzero forcing derivative, and, for total counts, the listed contact exclusions. I ran B = 1.9, D/B = 0.26, A = 205, sunlight 1.2 - 0.6x^2, absorption 0.38 / 0.66 / 0.9, thresholds 0 and -7, and a continent half-width of 0.45 radians. The critical forcing is 344.55109010881 and R = 14.0918894759. Shot values at m = 80 are 14.08796 and 14.09312 for the width, and 2.27491 and 3.22406 for the amplitude against 2.27326 and 3.22273. The scan finds one solution per sign for each N from 5 to 376. For N from 1 to 4 it does not, so "sufficiently large" cannot be dropped in general. This set is far from the published one, so it tests the formulas. The contact exclusions were not certified for it.

**7. Units and physical reading.** The coefficients match Table 1 and Eq. (34) of the article. Q is one quarter of the total solar irradiance, which README.md should say. The physical limits are currently almost absent: one sentence on stability and smoothing. The solutions exist only because the albedo jumps abruptly and the land sits within a tiny fraction of a degree of freezing. At m = 40 the ripple at the equator is 0.0015 degrees.

**8. Wording.** README.md uses "Target 1 proved", "supplied data" and "base case". PRIOR_WORK.md undersells two papers. No guessed pronouns and no absolute local paths in the files meant for publication. No copied paper text beyond short, attributed references.

## How new, and who would care

The earlier public page already had the infinite family, windows of order 1/m, amplitudes of order 1/m^2 and a local upper bound of the same order. New here are the exact constants, exactly one branch per type, the nonsymmetric solutions, finiteness of every bounded count, the total near the critical forcing and the displacement ceiling. That is a real sharpening and a tidy piece of analysis with fairly standard tools for a discontinuous oscillator. Interest is probably limited to the few people who study multiple equilibria in energy balance models. It says nothing practical about climate. Two short web searches and the author's own search found no earlier statement of this law, which is weak evidence of novelty.

## Required fixes

### Fix 1. Replace README.md entirely with this text

The author model in the status line is copied from the earlier page. Confirm it before publishing. 

*[Replacement text left out here. It is now in the published files.]*

### Fix 2. PRIOR_WORK.md

Replace the opening paragraph with:

*[Replacement text left out here. It is now in the published files.]*

Replace the sentences from "The [Slushball study]" to "simpler models." with:

*[Replacement text left out here. It is now in the published files.]*

### Fix 3. proof.md

Replace "This is the index used in the question's data." with:

*[Replacement text left out here. It is now in the published files.]*

Replace "This settles the limiting and side-of-approach assertions of [base conjecture 2](../../climate-equilibria-one-insolation/CONJECTURES.md)." with:

*[Replacement text left out here. It is now in the published files.]*

### Fix 4. Internal files

Do not publish TARGET.md, CHECKPOINT.md or ESCALATION.md. They are process notes. After Fixes 1 and 2 nothing public links to them.

In CONJECTURES.md replace "(base conjecture 2)" with "(Conjecture 2 on the earlier page)", and "The [base conjecture 1]" with "[Conjecture 1 on the earlier page]". Keep the link targets.

### Fix 5. Recommended

In proof.md and ocean.md replace the link text "base proof" with "earlier proof". The meaning is clear, but "base" is internal language.

## Not checked

* The full texts of Díaz and Tello, Hetzer and the Slushball paper. I relied on the earlier page's descriptions.
* Stability and smoothing. I repeat the earlier page's numerical findings and did not recompute them.
* The proof of the 48 equilibria at Q = 297 on the earlier page.
* Any explicit starting count or neighborhood size. None is claimed.
* The second-order coefficients in CONJECTURES.md, beyond seeing that they fit the author's table.
* The contact exclusions for the second coefficient set.
* My scans use floating point. They can miss close pairs of solutions and are supporting evidence, not proof.

## Files in this folder

hp.py (solver), partA.py and partB.py (constants and shooting), extra.py (map orders, mean, sea edge), ends.py (window ends), printed.py (evaluates the formulas as printed in Fix 1), second.py (second coefficient set), census.c, census2.c, zoom.py, nbhd.sh and second_census.sh (scans), with matching .log files.

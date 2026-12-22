# Referee report: third Lorenz-96 doubling at F = -33/5

AI referee (Claude), 22 December 2026. Author's files not edited. Scripts and logs are beside this file.

## Verdict: SOUND WITH FIXES

The mathematics is correct. I found no gap in the proof. The fixes are wording: credit for the known decimal, the supercritical/subcritical convention, one sentence that can be misread as false, and a singular "Hopf bifurcation" where there are two.

| Claim | Verdict |
|---|---|
| Period-4 parents exist for all F < -3 and are exactly the family born at -3 | SOUND |
| Zero eigenvalue on them for F < -3 only at F = -33/5 | SOUND |
| The zero is simple; no other imaginary-axis eigenvalue **at -33/5** | SOUND (README.md must say "at -33/5") |
| Transversality, alpha = 13945/34874 | SOUND |
| Cubic coefficient beta = 380903/1285356, nondegenerate pitchfork | SOUND |
| Exactly two daughters per parent for F slightly below, none for F at or slightly above, locally | SOUND |
| Eight daughters, least period 8, one shift orbit; parents persist | SOUND |
| Subcritical by the sign of the critical eigenvalue | SOUND |
| How this is set against the published "supercritical" label | FIX: say it is about the label and convention, not a wrong result |
| Repetition in dimension 8k, inside the 8-periodic subspace | SOUND |
| Lean files compile and match their description | SOUND, partial formalization as stated |
| Priority and credit | FIX: put the known decimal up front; van Kekem's thesis not checked |
| CONJECTURES.md | SOUND, optional addition below |

## 1. Proof check (by hand)

* **Section 1.** I rederived the half-sums and half-differences, 2ab = t-1, e^2 = D, r = 1-2b, r + 1/r = 2e, 1/r - r = 2(t-1), xy = eH, x^2+y^2 = 2DH, and F = 2t+3/(t-2). The exclusions x = 0, e = 0, r = 0, t = 2 all hold. F < 0 forces t < -1. There x^2 > 0 because D > (t-1)^2, and F'(t) > 0 because 3/(t-2)^2 < 1/3. So F runs once over (-infinity, -3), and the four sign choices are one shift orbit. This is a classification of all least-period-4 equilibria with F < 0, stronger than continuation alone.
* **Section 2.** Both displayed blocks are right, including wrap signs. The quartic factors have one sign for t < 0, so t = -3 is the only zero. The slope is 2789*5/(47*742) = 13945/34874. The imaginary-root exclusions are right.
* **Section 3.** The normalizations are consistent: l V = 1, and p^T c(.,v) equals l C(E_+ . , V). No factor of 2 is lost, since C is the full polarization and w already carries the 1/2.
* **Section 4.** The splitting, the equivariance Z(-s) = S^4 Z(s), oddness, and the second implicit-function step are right. That step gives exact local counting, not only existence. The neighbourhood is fixed first and mu is then taken small, which is the correct order.
* **Section 5.** The Schur-complement argument is right: small eigenvalue = g_s times (1 + O(|mu|+s^2)). The parent has alpha mu, the daughters -2 alpha mu.

## 2. Independent numerics (`ref_check.py`, `hopf.py`, `stage4.py`; 50 digits, no author code)

* Newton continuation from F = -3.01 to about -10^8. The odd block determinant changes sign once, at F = -6.6 (secant root agrees with -33/5 to about 1e-50). The even block determinant never vanishes. Scaled by |F|^3, the determinants have no interior extremum near zero, so there is no sign of a tangential zero between samples. The proof covers this exactly.
* My bordered normal form gives alpha = 0.39986809657624591386 and beta = 0.29634046909961131391, matching the paper to 25 digits. The quadratic coefficient is 0.
* For mu = -10^-1 to -10^-8, s^2/(-mu) tends to 1.34935366 = alpha/beta. The small eigenvalue divided by alpha mu (parent) and by -2 alpha mu (daughter) tends to 1. The two daughters are exchanged by the half-turn, and all eight shifts are distinct.
* Unstable dimension: parent 4 just above -6.6 and 3 below; daughters 4. **The parent becomes less unstable as F decreases through -6.6.** That confirms "subcritical" in the critical direction.
* 300 random Newton starts within 0.3 of the parent, at each of five forcings: 3 equilibria for mu = -0.01 and -0.001; 1 for mu = 0, 0.001 and 0.01.
* **Two** complex pairs cross on the parent before -6.6: odd block at F = -3.785258, even block at F = -3.853125. The text speaks of one Hopf bifurcation.
* My first run gave a wrong alpha and beta. The cause was my own indexing bug (mpmath returns 0 for negative matrix indices). It is fixed, and the eigenvalue slope and branch amplitude confirm the values without using the normal form.

Author's scripts rerun in a scratch copy: `check.py` passes, `mutate.py` rejects all 104 corruptions, `derive.py` reproduces the coefficients (`author_scripts.log`).

## 3. What the sources say

* **Value.** Table 3 of arXiv:1712.05730 (p. 24) lists the third value as -6.6, while the later entries carry seven decimals. Pelzer and Sterk, Table 1, print -6.6000000. Both are labelled numerical. So -33/5 is what a reader would already guess; **what is new is the proof, not the number.**
* **Direction.** The preprint says the new equilibria exist for F below the bifurcation value and calls them unstable. Both are correct and agree with this result.
* **Label.** The Figure 9 caption puts "(supercritical)" in brackets for all the pitchforks at once. The running text on the third step does not use the word. Pelzer and Sterk section 3.2 calls the whole cascade supercritical.
* **In what sense.** For steps one and two the authors use the standard sense: negative cubic term, stable daughters. Pelzer and Sterk section 3.1 gives the criterion that new branches extend to the side where the parent becomes unstable. At the third step the parent is already unstable and its critical eigenvalue turns negative on the daughters' side, so by that criterion the step is subcritical. If the word means only "new branches appear past the threshold as F decreases", the label is fine. The authors never claim to have computed this sign.
* **Conclusion.** Do not write that this "contradicts" the paper or that the authors made an error. No location, side, count or stability statement of theirs is wrong. The author's files do not use "contradicts", but the summary sent to me did.

## 4. Lean

Compiled in a scratch copy with no errors or warnings (`lean.log`). `certificate` uses no axioms; `realJet`, `spectrum`, `critical`, `family`, `noOtherImag` and `direction` use only propext, Classical.choice, Quot.sound. No `sorry` or `native_decide`. I checked `quad`, `cross`, `leftJ`, `chi`, `eq4` and every scale factor in `checks` against the proof by hand; they match. The boundary paragraph in `faithfulness.md` is accurate: the bifurcation theorem itself is not formalized.

## 5. Fixes, with exact replacement text

**Fix 1 (required). README.md, opening.** Replace
> **Verdict — proved locally in dimension eight.** The critical forcing is exactly **−33/5**.

with
> **Verdict — proved locally in dimension eight.** Van Kekem and Sterk located this step numerically at −6.6, and Pelzer and Sterk list −6.6000000. We prove that the value is exactly **−33/5** and that the event is a nondegenerate pitchfork. The number is not new. The proof is, as far as our limited search shows.

**Fix 2 (required). README.md, "The precise question".** As written this can be read as covering all F < −3, which is false because of the Hopf crossings. Replace
> There is one simple zero per parent and no other imaginary-axis eigenvalue.

with
> At \(F_*\) each parent has one simple zero eigenvalue and no other eigenvalue on the imaginary axis.

**Fix 3 (required). README.md, "Direction and stability", last sentence.** Replace
> This qualifies the supercritical label in the [2019 schematic](https://arxiv.org/pdf/1712.05730#page=25) and [2020 discussion](https://doi.org/10.3390/mca25040078).

with
> The [2019 schematic](https://arxiv.org/pdf/1712.05730#page=25) and the [2020 discussion](https://doi.org/10.3390/mca25040078) call the whole cascade supercritical. That fits if the word means only that new branches appear as the forcing decreases past the threshold. It does not fit the third step if the word refers to the critical eigenvalue, as it does for their first two steps. This is a point about terminology. Their reported location, branch side, number of equilibria and instability are all confirmed here.

**Fix 4 (required). proof.md, after the theorem.** Replace
> with a qualification about the word *supercritical* in Fig. 9 and [Pelzer and Sterk, §3.2](https://doi.org/10.3390/mca25040078).

with
> with a remark on terminology. Fig. 9 and [Pelzer and Sterk, §3.2](https://doi.org/10.3390/mca25040078) use *supercritical* for the cascade as a whole, which is correct as a statement about the side on which branches appear when the forcing decreases. The sign of the critical eigenvalue at this step is not discussed there.

**Fix 5 (required). Hopf count.** In README.md replace
> the intervening Hopf bifurcation and the general conjecture

with
> the imaginary-axis crossings between −3 and −33/5 (numerically two, near −3.785 and −3.853) and the general conjecture

In PRIOR_WORK.md replace
> No proof of the intervening Hopf is claimed here.

with
> No proof is claimed here about the complex pairs that cross the imaginary axis between −3 and −33/5. Numerically there are two, near −3.785 and −3.853.

**Fix 6 (required). README.md, review status.** Replace
> There has been no independent referee review.

with
> A separate AI referee pass checked the proof, recomputed the coefficients with independent code and recompiled the Lean files. No human expert has reviewed it.

**Fix 7 (required). PRIOR_WORK.md, last paragraph.** Replace
> I found no prior proof of the exact local third step.

with
> Van Kekem's Groningen doctoral thesis on the Lorenz-96 model could not be opened, so it has not been checked for an analytic treatment of the third step. In the material read, I found no prior proof of the exact local third step.

If someone obtains and reads the thesis first, use what it says instead.

**Fix 8 (optional). CONJECTURES.md, last sentence.** Replace
> No further unproved numerical pattern arose from the computations here.

with
> An unproved numerical observation from the referee pass is that the dynamical sign does not settle after the third step. The second and fourth steps come out supercritical in the critical direction, and the third and fifth subcritical, while all open toward decreasing forcing. The fourth and fifth steps were computed at −8.01071231 in dimension 16 and −8.43604079 in dimension 32. This is four data points, not a conjecture.

## 6. Not checked

* Van Kekem's PhD thesis: the Groningen repository blocked access. This is the likeliest place for an earlier analytic treatment.
* The journal version beyond its text layer: conjecture number (1, PDF p. 18), Table 3 value and "(supercritical)" captions agree with the preprint.
* The full list of citing papers. I did two web searches, and read for relevant terms only in Pelzer and Sterk, Pelzer's 2020 master's thesis, and Kerin and Engler. None has the exact value or a proof of the third step.
* Global statements: the general conjecture, the transverse spectrum in dimension 8k, and whether the two complex crossings are nondegenerate Hopf bifurcations.
* `prior.py` was not run.

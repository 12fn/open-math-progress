# Referee report: many equilibria at one insolation (Samuelsberg–Jakobsen, ε = 0)

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

## Verdict: SOUND WITH FIXES

The mathematics holds. I found no error in either theorem, the interval code or the certificates. An independent solver reproduces all 48 profiles and Q_*. There are two must-fix items, both in the write-up:

1. **The original authors' public data already contain eight equilibria at one Q.** "More than seven" is not new and cannot be the headline. What is new is the proof, the 48, and the infinite family.
2. **The write-up never says what these states are physically.** Nearly all are fine ice stripes on land held a hair from freezing. All but two of them are linearly unstable, and most disappear when the albedo step is smoothed.

There are no fatal issues.

---

## Must fix

### M1. Eight coexisting equilibria are already in the authors' deposit

The Zenodo deposit 10.5281/zenodo.11083624 (April 2024) is cited in PRIOR_WORK.md only as "figure code". Its folder `eps0/stationary-solutions` holds the computed profiles. Eight files have a row at **exactly Q = 289**, so no interpolation is involved. I refined each row to a coast mismatch below 1e-35, with correct ice signs. They are eight distinct symmetric solutions:

| Deposited file | T(equator) °C | T(pole) °C |
|---|---|---|
| 2CL-continent-frozen-over-BRANCH1 | −9.7454 | −14.1303 |
| NoCL-continent-frozen-over | −9.3576 | −6.0454 |
| 2CL-on-continent-icefree-oceans | −8.9179 | −5.8805 |
| 4CL …ice-at-equator-BRANCH1 | −7.6775 | −16.4426 |
| 4CL …ice-at-equator-BRANCH2 | −3.5712 | −33.9813 |
| 4CL …ice-at-equator-BRANCH3 | −2.2788 | −38.5626 |
| 4CL …land-at-equator-BRANCH1 | 4.3249 | −42.2531 |
| no-ice-cover | 21.7827 | 0.2550 |

My solver also finds the snowball state there (T(equator) = −35.9275), which makes nine. The deposited snowball file only starts at Q = 300. At Q = 297 the deposit has seven of the 48 (rows 3, 4, 5, 45, 46, 47, 48), including both 8-critical-latitude profiles.

So the article's "at most seven" already disagrees with its own data. That is a numerical observation in the deposit, not a proof, and the deposit does not remark on it. Logs: `eight.log`, `census_289.log`.

**README.md, title.** Replace `# More than seven equilibria on the same planet` with

> # Infinitely many ice-band equilibria at one insolation in an idealized climate model

**README.md, "The question", last paragraph.** Replace from "The precise question settled is" through "imposes no stability or monotonicity condition." with

> The authors' own [data deposit](https://zenodo.org/records/11083624) already goes past seven. Eight of its ε = 0 files have a profile at exactly Q = 289 W/m², and these are eight different symmetric states. The deposit does not comment on this, and it is numerical evidence rather than proof. We therefore do not claim to be the first to find more than seven. What is added here is a computer-assisted proof, a much larger certified count at one Q, and a proof that at one Q the number is infinite. Table 1 and Eq. (34) are unchanged with ε = 0, and the question imposes no stability or monotonicity condition.

**README.md, "Limits and related work".** Replace "I found no previous resolution for this exact table and geography." with

> I found no earlier proof, no count near 48 and no infinite family for this exact table and geography. The authors' data deposit already contains eight coexisting numerical states at Q = 289, and seven of the 48 states listed here at Q = 297.

**PRIOR_WORK.md, first paragraph.** Replace "No located source already established eight or more equilibria at one forcing for this exact table and symmetric geography." with

> The authors' Zenodo deposit (10.5281/zenodo.11083624, folder `eps0/stationary-solutions`) already contains eight distinct numerical symmetric equilibria at exactly Q = 289, although the article states a maximum of seven. It also contains seven of our 48 profiles at Q = 297, two of them with eight critical latitudes. No located source proves eight or more, reports a count near 48, or shows infinitely many for this exact table and symmetric geography.

**PRIOR_WORK.md, first bullet.** Replace "[figure code](https://zenodo.org/records/11083624)" with

> [figure code and computed profiles](https://zenodo.org/records/11083624)

### M2. Say plainly what the solutions mean physically

README.md says only that there is no stability classification. A reader will take "48 equilibria" as 48 possible climates. What I computed (numerical, not certified):

- **Tiny amplitude.** For the profiles with 21 to 23 land crossings, land temperature stays within 0.008 °C of −1 °C across the whole continent. Each stripe is about one degree of latitude wide.
- **Unstable.** Of the 48, only the snowball and ice-free states have no unstable mode. Every other profile has at least two, and the 24-edge-per-hemisphere profile has 46.
- **Dependent on the sharp albedo jump.** Replacing the step with a tanh ramp cuts the number of symmetric solutions I find at Q = 297:

| tanh steepness per °C | 5 | 10 | 25 | 50 | 100 | 200 | 400 | step |
|---|---|---|---|---|---|---|---|---|
| solutions found | 9 | 13 | 17 | 21 | 29 | 35 | 41 | 49 |

The article's own stability analysis uses σ = 50 in scaled temperature. That is 5 per °C if temperature is scaled by 10 °C, and 50 per °C on land if land is scaled by its own 1 °C. The count is then 9 or about 21 (the 21 run used 50 at sea too).

**README.md.** Insert this section directly after "What is proved":

> ## What this does and does not mean
>
> This is a statement about an idealized equation, not a prediction that Earth has 48 or infinitely many possible climates. Most of these states are fine stripes of ice and bare ground on a continent held almost exactly at its freezing point. In the most striped ones the land stays within 0.008 °C of −1 °C and each stripe is about one degree of latitude wide.
>
> Separate numerical checks, which are not part of the proof, indicate that of the 48 states only the fully frozen and fully ice-free ones are stable. The others would not persist under small disturbances. The large count also depends on the albedo jumping abruptly at the freezing temperature. With a smooth transition as steep as 5 per °C in a tanh profile, the same numerical search finds 9 symmetric states at 297 W/m² instead of 49. The infinite family relies on the exact jump.

**README.md, "Limits and related work".** Replace "There is no completeness claim at 297, stability classification, result for a smoothed albedo, or count for ε = 0.1." with

> There is no completeness claim at 297, and no proved stability classification, result for a smoothed albedo, or count for ε = 0.1. The list of 48 is known to be incomplete numerically. An independent search found a 49th symmetric state, with T(equator) ≈ −18.99733 °C, T(pole) ≈ −10.07356 °C, frozen land and two sea crossings per hemisphere. It has not been certified.

---

## Optional

**O1. Mean temperature convention.** README.md uses the area-weighted mean. The deposited plotting code averages over a uniform grid in colatitude, with no area weight. For row 47 that gives −20.75 °C rather than −13.07 °C, so the table will not line up with the article's Fig. 2. After "Their area-weighted global means differ pairwise by more than 0.0005 °C." add

> The article's deposited plotting code uses an unweighted average over colatitude, so these means should not be read against its Figure 2.

**O2. Name the precedent properly.** In README.md replace "[Díaz and Tello (2002)](https://doi.org/10.1002/mma.289) already report infinite multiplicity by shooting in a simpler climate model." with

> Infinite multiplicity in this kind of model is not new. [Díaz and Tello (2002), "Infinitely many stationary solutions for a simple climate model via a shooting method"](https://doi.org/10.1002/mma.289), already prove it for some values of the solar constant in a simpler model with a discontinuous coalbedo.

The rest of the credit is fair. Bensid and Díaz (arXiv:1808.03979) also prove stability and instability results in a simplified Budyko model and could be cited next to M2.

**O3. The limiting profile.** Land held at exactly −1 °C, joined to the limiting ocean, is correctly not counted. It would count if the albedo at the threshold could take any value in between, as in multivalued formulations: the required absorbed fraction runs from 0.545 to 0.596, inside [0.4, 0.7]. One sentence in proof.md would head off the question:

> If the albedo were allowed to take intermediate values at the threshold, land held at −1 joined to the limiting ocean would itself be an equilibrium at $Q_*$. We use the single-valued step law off the threshold and do not count it.

**O4. Conjecture 2 now has evidence at Q_* itself.** For matched profiles at Q_* I get m²·|T(0)+1| =

| m | 10 | 20 | 30 | 40 |
|---|---|---|---|---|
| warm equator | 2.2340 | 2.2067 | 2.2016 | 2.1999 |
| icy equator | 2.3626 | 2.3464 | not found | not found |

This supports a finite limit for the warm sign. "Not found" means my bracket search missed the root, not that it is absent. Conjecture 1 also agrees with my census: one solution of each listed type and no others in the class.

**O5. ESCALATION.md.** Replace "The existence question is fully settled." with

> The existence question is settled by proof. The authors' deposit already showed eight states numerically.

Regenerate `ice-equilibria.zip` after any edit, since it bundles the old text.

---

## What I checked

**Model.** Table 1, Eq. (34), geography, albedos, thresholds, units, and continuity of temperature and flux at coasts and ice edges all match the article. The article itself treats several critical latitudes as valid equilibria, shows a non-monotone unstable one in Fig. 3, and sets no limit on edges, stability or monotonicity. The 48 are admissible under its definition.

**Proof.** I read every step: edge contraction, sign and concavity arguments including pole and equator, the mean formula, the limiting ocean, the land energy bound, the angle argument, distinctness and the local converse. I found no gap.

**Code.** I read `bounds.py`, `check_297.py` and `check_limit.py` and found no unsound interval step or missing check. Both checkers pass here. The mutation test passes the intact certificates and rejects all six corruptions for the stated reasons.

**Independent solver.** `hp.py` uses Taylor stepping in colatitude at 38 digits and shares no code with the author's.
- All 48 profiles reproduced. Edges agree within 1.3e-12 (claimed 1e-10) and mean labels within 5e-6 °C (claimed 1e-5).
- Q_* = 297.39119482…, inside (297.38, 297.41), with limiting sea edge x = 0.6116325552.
- At Q_* I matched profiles with 3, 6, 10 and 20 land crossings for both equatorial signs, and 30 and 40 for the warm sign.

**Blind census.** `curves.py` finds 49 symmetric solutions at Q = 297, the 48 plus the one in M2. Tripling the grid gives the same 49.

**Published results.** At Q = 289 and Q = 297, starting from the deposited rows, the solver converges to solutions whose equator and pole temperatures agree with the deposit to within 0.001 °C (15 profiles). Rows at the very ends of some deposited branches do not refine to exact solutions, which is expected next to a fold.

**Stability.** I used two methods. One is an ice-edge eigenvalue count for the step albedo, run on all 49. The other is a finite-volume Jacobian with smoothed albedo, run on four of the 48 and four profiles on other branches. They agree except in two under-resolved runs at the steepest setting: one did not converge, and the other gave 3 unstable modes instead of 2.

**Two things about the deposit, for our information only.**
- It draws `2CL-no-ice-cont-BRANCH3` as stable. Both of my methods find it unstable.
- Its stability code divides all temperatures by 10 °C but uses the same scaled threshold on land and sea. That appears to put land freezing at −10 °C instead of −1 °C.

I have not raised either with the authors. Neither affects this claim.

## What I could not check

- **Díaz and Tello (2002), full text.** The repository refused the download (401). I relied on the abstract, so I cannot compare hypotheses in detail.
- **Samuelsberg's 2022 thesis.** The host did not resolve, and ResearchGate returned 403. It could contain related counts.
- **Completeness.** My census is floating point and covers symmetric solutions only. A close pair could be missed.
- **Stability, smoothing counts and the 49th solution** are numerical, not proved.
- **Large m.** The infinite family rests on the written proof. My numerics stop at m = 40.

## Files here

- `hp.py`, `polish297.py`, `polished297.json`: solver and the 48-profile comparison
- `curves.py`, `census297.log`, `census_fine.log`, `census_289.log`, `census_other.log`, `smooth297.log`: census runs
- `eight.py`, `fold.py`, `zenodo_match.py`, `zenodo_count.py`: comparison with the deposit
- `qstar.py`, `qstar_m.py`: Q_* and profiles there
- `stability.py`, `stability_q.py`, `fdstab.py`: stability
- `author_*.log`, `author_files.md5`: checker reruns, and hashes showing the author's files are unedited

`zenodo_count.log` interpolates between deposited rows, so its counts near branch ends are unreliable. For example, it shows eight at Q = 288.01, but two of those do not exist until just above Q = 288.5. Use `eight.log`.

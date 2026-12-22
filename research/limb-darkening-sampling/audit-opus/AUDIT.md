SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: Claude Opus, 22 December 2026. The two theorems are correct and the code does what it says. The fixes concern wording and scope. No author file was changed. Own programs are `ref_*.py` in this folder (run from here; numpy, scipy, mpmath).

## Verdict by claim

| Claim | Finding |
|---|---|
| Volumes 13.942250328..., 13.220176248..., ratio 94.820964605824013529% | Correct. Own 40-digit quadrature of the c2-section lengths, with no arctan formula, agrees to every printed digit. |
| Map draws uniformly from the full physical set | Correct. Checked by hand, by 50-digit finite-difference Jacobian, and by Monte Carlo in both directions. |
| Paper's 95.3% | Same set, same flat density. The gap is 2.2 standard errors. Do not call it an error. |

## 1. Source comparison (arXiv 1509.03483v2; MNRAS copy returned HTTP 403, not read)

* The quotation is exact and on p. 7. The set-up starts on p. 6 (section 4.2).
* Physical conditions, p. 2: I "an everywhere-positive intensity profile", II monotonically decreasing from centre to limb, III "a negative curl at the limb". Section 2 uses strict signs on 0 <= mu < 1; the simulation used 10^3 equal steps "from 0 to 1". The end mu = 1 matters only on a plane. The folder's closed-interval strict version differs by a null set. Good.
* c3 < 0 is **the paper's third physical condition, by definition** (criterion E, Eq. 15, and "For III we simply test if c3 < 0"). It is a modelling assumption about the limb, not a consequence of positive decreasing intensity. The result depends on it. See [the extension](../extension.md): without III the volume is D/9 + 4/3.
* Eq. (13) as printed is mu^{1/2} times the true second derivative. The sign at the limb is the same, so nothing changes. The proof handles this correctly.
* "A to G" in section 4.2 means Eq. (28), with F: c4 > 0 and G: c2 > 9 c3^2/(32 c4) applied always. The next paragraph treats "the unmodified versions of criteria F and G" separately and reports 100%. The certified set matches Eq. (28) literally. Lean's `AG` has the same seven tests, with G multiplied by c4 > 0.
* **Unmodified criteria give exactly 100%.** With F: c4 > -1 and G only when -1 < 3c3/(8c4) < 0, criteria A to G are equivalent to conditions I to III point by point. Proof: if G applies, it is the interior-minimum test. If not, the minimum of I' is at mu = 1 and is B. A then gives I > 0. Conversely c4 > -1 follows because c4 = c/2 > -beta > -1. My test found 0 disagreements in 5,000,000 random points. RESULT.md never says this. It should.
* The paper's box contains the whole physical set, so the box does not bias 95.3%. The mu grid accepts about 2 extra points in 376,000, and it would push the fraction down, not up.

## 2. How to treat 95.3%

* Standard error for n = 10,000 at p = 0.94821: 0.222 points. Observed minus exact: +0.479 points, z = 2.16.
* P(a result at least this high) is 1.5% for 9530 hits, 2.7% if 9525 rounds up to 95.3%. Two-sided: 3.2% to 5.5%.
* This is one check chosen after the fact, so it is weak evidence of anything.
* **The paper's second simulation supports the exact value.** Section 4.3 needed 101,163,869 trials for 10^6 accepted points in a box of volume 81(8 + 6 sqrt 2). That gives a volume for A to G of 13.199 +/- 0.013, against 13.2202 exact (1.6 standard errors).
* What does change is the summary "> 95%" (p. 7, Fig. 4 caption, p. 11 "over 95%"). The exact value is 0.18 points below 95%. "About 95%" is right.

## 3. Proof, checked by hand

All of these hold: the substitution and its 2/3 Jacobian; r = integral of 2x q(x); the identity I = 1 - r + (x^2/3){2q(x/2) + q(x)}; both charts; element 8 on the simplex and volume 4/3; element (2/3)p/L^2 on the vertex part; integral of p(1-p) = 1/6; J' = L^-2; the 6p determinant; D/9; the Dirichlet (1,2,1) remark; the inverse; null boundaries; all cuboid bounds in section 5, including 9L - v^2 = 8(v - 3/4)^2 and 8 + 6 sqrt 2.

The closed form is simpler than the one printed. With phi = arctan(sqrt 2):

    D = 42 + 27 sqrt2 (pi - phi),   A = 12 + 27 sqrt2 (3 pi/2 - 2 phi).

(Uses arctan(2 sqrt 2) = pi - 2 phi. Checked to 20 digits.)

## 4. Monte Carlo and Jacobian

Reference sample: my own rejection sampler with floating-point polynomial tests.

* Author's `transform`, 600,000 draws, against 600,000 rejection draws. KS p-values: c2 0.89, c3 0.69, c4 0.61, sum 0.66. All 34 joint moments of degree 1 to 4: largest |z| 1.20. 30 random projections: smallest p 0.065. Two-sample chi-square on 512 joint cells: p 0.88.
* Reverse direction: 4,004,219 rejection points pulled back to the cube by my own inverse. KS p-values 0.63, 0.14, 0.94. Chi-square on 16^3 cells: p 0.65.
* Seam u = 12/D: counts within 0.03, 0.01, 0.003 and 0.001 on each side all have |z| at most 1.6. The map is continuous there to 50 digits.
* 16,918,496 further rejection points: endpoint fraction z = -0.52, modified A to G fraction z = +0.10. (Smaller runs gave endpoint z of -2.4 and -1.8; the large independent run shows that was chance.)
* |det| = D/9 to a relative 1e-25 at 64 points, four of them within 1e-6 of the seam.
* Round trip of 600,000 author draws through my inverse: largest cube error 8e-15.

## 5. Numerical safety

* On a grid of 3,380 extreme inputs the code either returned a point with error below 5e-16 of the largest coefficient (checked for w > 1e-300) or raised `ArithmeticError`. It never returned an unphysical point.
* Refusal starts only when h or w is within about 2^-48 of 1, or when tiny inputs underflow (not reachable with `random.random()`). For ordinary random inputs the refusal probability is about 1.3e-15 per draw. Discarding refused points changes the law by at most about that much in total variation. **The bias is real in principle and irrelevant in practice.**
* `draw()` raises instead of drawing again, and `transform` raises `ValueError` at exactly 0 or 1. An optimiser or sampler that touches the cube faces will stop with an exception. The user must be told. Fix 4.
* It takes one point at a time, not arrays.

## 6. What Lean proves

`bash verify.sh` passes in a scratch copy: 7 theorems, only the three standard axioms, no `sorry`. Lean proves: conditions on the profile reduce to `Phys`; `AG` implies `Phys`; both volumes and their ratio as expressions in J and pi; a unique inverse of J; and the integral identity for `draw` for every measurable nonnegative function.

Lean does **not** prove: the decimals (Python checker only); that `q` is the derivative of `intensity` (elementary, stated in the faithfulness note); that `draw` is one-to-one or lands in the set at every point (only almost everywhere follows); the unmodified-criteria equivalence; anything about `sing.py` or its bisection. RESULT.md is close to honest here but should name the decimals. Fix 3.

## 7. Is it useful?

A little. State the gain modestly.

| Method | Physical draws | Share of the physical set reached | Cost here |
|---|---:|---:|---:|
| This map, author's code | 100% | 100% | 19 us per draw |
| This map, vectorised by me | 100% | 100% | 0.7 us |
| Rejection from the box (0,9) x (-8-6 sqrt2,0) x (-1,9) | 0.94% accepted | 100% | 4 us in numpy, 22 us in plain Python |
| Kipping's cone (R = 1/2) | 97.43% | 94.07% | closed form, no root solve |
| Kipping's cone, then an exact test | 97.43% accepted | 94.07% | closed form plus test |

* For drawing points offline, simple rejection is already fast enough. The authors' Python is no faster than plain-Python rejection.
* For MCMC with a flat prior on (c2, c3, c4), the exact inequality test is enough. No map is needed.
* The real use is nested sampling, which needs a map from the unit cube. There this replaces a map that misses 5.9% of the set and puts 2.6% of draws outside it.
* The change in the prior is small. Mean intensities at mu = 0 to 0.8 differ by at most 0.011 between the cone and the exact prior, with prior scatter 0.1 to 0.2. The paper says 97.7% of Sing's (2010) Kepler-band table already falls inside the cone map's cube.
* I ran no transit fit. No one should claim better planet radii from this.
* A flat prior in these coefficients is a convention. It is not flat in the intensity profile.

My cone figures agree with the paper's 97.3% to 97.4% and, within 1.4 standard errors, its 94.4%.

## Required fixes (exact text)

**Fix 1. RESULT.md, "The statement resolved": replace the paragraph beginning "The exact continuum answer is below 95%."**

> The exact value is 94.82%. The reported 95.3% comes from 10,000 accepted points, so its standard error is about 0.22 percentage points and it lies 2.2 standard errors above the exact value. A gap this large in either direction arises by chance about 3% to 6% of the time, allowing for rounding. That is not evidence of a mistake in the simulation. The paper's second simulation (section 4.3: 1,000,000 accepted points in 101,163,869 trials) implies a volume of 13.199 ± 0.013 for criteria A to G, in agreement with the exact 13.2202. The paper's summary "> 95%" is better read as "about 95%". The separate 94.4% figure describes the approximate cone transformation.

**Fix 2. RESULT.md, same section: replace the paragraph beginning "The normalized intensity is" by**

> The normalized intensity is $`I(\mu)=1-\sum_{k=2}^4 c_k(1-\mu^{k/2})`$ on $`[0,1]`$. "Physical" means the paper's three conditions: (I) $`I>0`$, (II) $`I'>0`$, (III) negative curvature at the limb, which the paper tests as $`c_3<0`$. Condition III is a modelling assumption of the paper and does not follow from I and II. "Modified criteria" means Eq. (28), where F is $`c_4>0`$ and G is $`c_2>9c_3^2/(32c_4)`$ in all cases. With the paper's unmodified criteria (F is $`c_4>-1`$, and G applies only when $`-1<3c_3/(8c_4)<0`$) the two sets are identical and the completeness is exactly 100%, as the paper's own simulation found. Whether the inequalities are strict, and whether the disc centre is included, changes only sets of volume zero.

**Fix 3. RESULT.md, "Trust and reproduction": after the sentence ending "for all nonnegative measurable test functions." insert**

> Lean proves the volumes and the ratio as exact expressions in arctan and π. The decimal values come from the separate rational-arithmetic checker. Lean does not prove that the map is one-to-one at every point, and it says nothing about the Python code.

**Fix 4. RESULT.md, "Using the prior": replace the sentences "It requires open inputs. A rounded triple on or outside a physical face raises ArithmeticError." by**

> Inputs must lie strictly between 0 and 1; exactly 0 or 1 raises ValueError. If rounding puts the triple on or outside a physical face, ArithmeticError is raised and `draw()` does not try again. This needs w or h within about 4e-15 of 1, or inputs so small that they underflow. For ordinary double-precision random inputs it happens about once in 10^15 draws, so discarding such points has no practical effect on the distribution. Optimisers and samplers that can touch the cube faces should clip their inputs or catch both exceptions.

**Fix 5. RESULT.md: add a section after "Using the prior"**

> ## How much this helps
>
> The gain is modest. The map covers the whole physical set and every exact draw is physical. In our tests Kipping's closed-form cone map gave 97.4% physical draws and reached 94.1% of the set. The map is useful where a sampler needs a transform from the unit cube, as in nested sampling. For MCMC with a flat prior, testing the exact inequalities is enough. For drawing points offline, rejection from a tight box accepts about 0.94% of proposals and is about as fast as this unvectorised code. Average intensity profiles under the two priors differ by about 0.01 of the central intensity, small beside the prior scatter of 0.1 to 0.2. We have not tested the effect on a fitted transit. A flat prior in these coefficients is a convention and is not flat in the intensity profile.

**Fix 6. RESULT.md, table: replace "All physical triples" by "Conditions I to III (also the unmodified criteria A to G)".**

Optional: print D and A in the simpler form of section 3.

## What should lead a public page

Lead with the map, then the exact fraction. Do not lead with 95.3% against 94.82%. Suggested opening:

> The three-parameter limb-darkening law of Sing has a curved set of physically allowed coefficients. We give an exact map from three uniform random numbers to that set, so a fit can use a flat prior over all of it with no rejection step. The map needs one short numerical root solve. The same calculation gives exact volumes: the simplified criteria in Kipping (2016), Eq. 28, keep 94.82% of the physical set, consistent with the roughly 95% found there by simulation. The unmodified criteria in that paper keep all of it.

Avoid "corrects", "refutes", "error" and "below the claimed 95%".

## Not checked

The published MNRAS version (HTTP 403), any erratum, the ldc3 code (GitHub excluded), the novelty search in the earlier prior-work file beyond Hippke et al. section 3.6 (which lists the Sing case as not implemented), and any real transit fit.

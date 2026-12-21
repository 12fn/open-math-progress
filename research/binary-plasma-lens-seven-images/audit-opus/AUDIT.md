# Hostile referee audit: binary-plasma-lens-images

2026-12-21. Reviewed: README.md, proof.md, family.md, CONJECTURES.md, ESCALATION.md, NOTES.md, PRIOR-WORK.md, scout/, the Python checkers, lean/, plot.py and figure.svg. Not reviewed: scratch/. Nothing outside audit-opus/ was changed (sha256 compared before and after).

## Verdict

**The headline survives. family.md does not survive as written. Do not publish until R1 and R2 are fixed.**

* **Counterexample: SOUND.** For h=1, unit core, centres (+-3,0), both theta_0^2=39 and source (2,323/20), my own code finds exactly 7 regular images and exactly 3 critical curves. N_crit+2=5 fails for this lens.
* **Maximum of seven images at h=1: SOUND** by hand check.
* **Explicit strip a>=3, 3.9<=w/(a^2+1)<4: SOUND**, rechecked with separate code.
* **family.md threshold theorem under A>=6: one bullet FALSE, one UNPROVED**, for 6<=A<6.964. Both hold for A>=7.
* **Framing is stronger than the source supports.** The authors reported a numerical pattern and expressly declined to claim it for all such lenses.

## Required fixes

### R1. WRONG: family.md, "Four images off the vertical axis" (lines 59-63), and bullets 2 and 3 at the top

The displayed bound
`b_*/w <= sqrt(3A)/(4A) + 1/(2 sqrt A)` is said to follow from `2y/(A+y^2) <= 1/sqrt A`. That inequality gives `1/sqrt A` for the second term, not half of it. The display is false, for example at w=4A, where b_*/w = 3 sqrt3/(4 sqrt A) = 1.299/sqrt A, already above the claimed 1/sqrt A.

What the proof needs is j+b_*^2 < w^2/4. Exactly, with p the smaller root of h (p in (2A,4A]):

    b_*^2/w^2 = 16 (p-A)^3/p^4,      j/w^2 = 4 (A-1)(p-2A)^2/p^4.

Both increase in p on this range, so the worst case is w=4A, where the sum is (28A-1)/(16A^2). The condition is

    4A^2 - 28A + 1 > 0,   that is   A > (7+4 sqrt3)/2 = 6.9641...

It fails for 6<=A<6.9641. At A=6, w=24: w^2-4(j+b_*^2) = -92, so the quadratic for k has no real roots and the four off-axis images do not exist.

Consequences:

* **Bullet 2 ("For every w>4A, seven regular images are possible on the vertical source axis") is false under A>=6.** Such a source needs three axis images, which confines b to the window between f_w(sqrt(q-A)) and b_*, plus four off-axis images. For A in [6,6.9641) and w slightly above 4A the quadratic has no real roots anywhere in that window. Exact arithmetic (family_threshold.py) excludes seven at A=6 with w=24.1, 24.5, 25, 26, 27, at A=6.5 with w=26.1, 26.5, 27, and at A=6.9 with w=27.7.
* **Bullet 3 (a fixed off-axis source with seven images for |w-4A|<eps) has no proof for A in [6,6.9641).** My floating-point grid scan at A=6, 6.5, 6.9 near w=4A found at most five. That is evidence, not a disproof.

**Fix:** keep A>=6 for bullet 1 (three curves for 3A<=w<4A, five for w>4A), which is sound. Require A>=7, or A>(7+4 sqrt3)/2, in bullets 2 and 3. Replace the display with the two exact formulas above. The rest of the argument then goes through.

**Same error elsewhere:**

* CONJECTURES.md: "the continuous threshold proof gives hits just below 4 for each A>=6" must become A>=7.
* NOTES.md, 19:51 entry: "seven-image continuation for all A=a^2+1>=6". Add a dated correction.
* check.py does not test this inequality. README.md's "Paper proofs with independently checked algebra" therefore oversells it. Add the check, or list which steps are machine-checked and which are hand proofs. Mutation tests cannot catch a step nobody checks.

The counterexample has A=10 and the strip has A>=10, so neither is affected.

### R2. OVERCLAIM: what the authors claimed

The quotation is exact and comes from the right place. The scope is fair: the sentence follows h=3, equal-strength, unit-core examples, but the next sentence extends the pattern to all SPL lenses "regardless of h and the relationship between the angular scales of the binary components", so h=1 with equal strengths is included.

That passage ends: "nor do we claim that this bound is universal for all dual component SPL lenses." They call it an "apparent relation" they tested numerically. So:

* README.md title "The proposed binary plasma lens bound fails": use something like "A binary plasma lens with seven images and three critical curves", subtitle "the numerical pattern N_images <= N_crit+2 is not universal".
* README.md table "Proposed ceiling", proof.md "the proposed rule is", family.md "the proposed bound", ESCALATION.md "The requested universal bound fails": use "suggested" or "numerically observed".
* Quote the disclaimer next to the bound, not just a paraphrase. "They explicitly leave universality open" is accurate but undersells an outright refusal to claim it.
* Do not write that the authors were wrong or that a conjecture of theirs was refuted. This settles a question they left open.

### R3. MISSING PRIOR WORK: Shin & Evans, arXiv:0804.3743

"Lensing by binary galaxies modelled as isothermal spheres" is not in PRIOR-WORK.md. It treats two **cored** lenses with the attractive sign, finds a maximum of 7 images, and describes swallowtails forming in a caustic "without any corresponding change in the topology of the critical curves". That is the generic reason a count of critical curves cannot bound a count of images. It does not contain this result (different profile and sign, no N_crit+2 statement), but the general idea is not new and the text should say so and cite it. I found it with one search, so the search needs another pass over the gravitational binary-lens literature before any novelty statement.

## Should fix

* **S1. Exponent conflict in the paper, not disclosed.** The paper's Eq. (17) prints the softened denominator as (theta^2+theta_c^2)^(h+1). That conflicts with its own softening substitution, Eqs. (27)-(29), Eq. (32) and the Table 2 value theta_crit=0.354 at h=1. The folder uses the consistent exponent (h+1)/2, which is right. proof.md should say so in a sentence, because a reader starting from (17) gets a different lens.
* **S2. Say how delicate the example is.** The lens has w/A=3.9, just below the three-to-five transition at 4. The seven-image source region with beta_x, beta_y>0 has area about 0.0105 theta_c^2 in a floating-point scan, spanning roughly beta_x 1.36-2.17 and beta_y 16.124-16.175. At beta_x=2 it is about 0.033 high, near beta_y=16.15. Three of the seven images have |mu| of 0.032, 0.0044 and 0.0020. The four brighter ones have 14.3, 10.6, 6.95 and 2.25.
* **S3. "Visible" images.** The paper's Conclusions phrase the pattern for "visible" images. README.md says no detection threshold is imposed. Go further and say that with a cutoff such as |mu|>0.05 only four images remain, so the example says nothing against a statement about bright images.
* **S4. Physical relevance.** Nothing here shows a consequence for extreme scattering events or any observation. scout/CANDIDATE.md's "Value 4.7 for modelling extreme scattering events" should not leak into public text. Call it a point-source, geometric-optics, single-plane mathematical counterexample.
* **S5. Reproduction.** lean/verify.sh fails with "taskset: failed to execute lean" unless ~/.elan/bin is on PATH. Document that, plus the need for a prebuilt formal-conjectures checkout.
* **S6. Lean scope.** README.md correctly says the family results are outside Lean. Any summary or abstract must keep that separation. Lean covers one lens and one source.
* **S7. ESCALATION.md** says the family results "are paper proofs" with no reservation. Update it after R1.

## Line-by-line status

| Item | Status |
|---|---|
| Quote, page, map, plus sign, theta_0^2=39, Eq. (22)/(29) reading of the y typo | SOUND; add S1 |
| N_crit = zero contours of the Jacobian in the image plane (paper p. 6) | SOUND, same meaning as the paper |
| proof.md: change of variables, cubic in D, separator 10u, arc ranges, three smooth circles | SOUND |
| proof.md: septic elimination, bijection with positive roots, regularity through Bezout | SOUND |
| proof.md: persistence on an open parameter set | SOUND |
| proof.md: at most seven at h=1, including unequal cores and strengths, critical sources and coincident centres | SOUND |
| proof.md: bound for rational exponents | SOUND |
| family.md bullet 1: three curves for 3A<=w<4A, five for w>4A, A>=6 | SOUND |
| family.md bullet 2 | **WRONG** for part of the stated range; SOUND for A>=7 |
| family.md bullet 3 | **GAP** for 6<=A<6.9641; SOUND for A>=7 |
| family.md: display bounding b_*/w | **WRONG** |
| family.md: regularity, three axis images, transverse perturbation | SOUND where the four images exist |
| family.md: explicit strip and the two-small-roots remark | SOUND |
| CONJECTURES.md | Marked as unproved; one false supporting sentence (R1) |
| figure.svg | Consistent with my curves, image positions and determinant signs |

## What I checked and how

**Source.** Read arXiv:1903.06384v1 directly; the PDF hash matches PRIOR-WORK.md. After rescaling, the example is theta_01=theta_02=1, theta_c=0.160, s=0.961, which lies inside the paper's Fig. 10 map, in the three-critical region beside the five-critical one. In the unit-core maps (Fig. 12, scales up to 4) it is off the plotted range.

**Critical curves (cad_critical.py).** Did not use their (u,D) reduction. Expanded the numerator of det DF as a polynomial in x and t=y^2, isolated every x where the slice can change, and counted positive roots between them with Sturm. The counts are 0,0,1,2,1,3,1 and the mirror image. The pieces join into one oval around each centre and one outer curve. A small missed oval would have to appear as an extra event, and there is none. contours_auto.py repeats this automatically: 3 components below w=4A and 5 above, for a=9/4, 3, 5.

**Images (images_exact.py).** Two routes, neither using their septic:

1. Resultant in the two deflection coefficients: degree 7, squarefree, 7 real admissible roots.
2. Interval search over a box containing every possible image (|z|<=|beta|+39): 2149 boxes, 7 certified, none undecided.

| x | y | det DF | abs(mu) |
|---|---|---|---|
| -2.55235 | 0.58908 | 229.0 | 0.0044 |
| -1.89627 | 1.29340 | -31.16 | 0.032 |
| 0.94751 | 4.81452 | -0.0699 | 14.3 |
| 1.00914 | 3.88869 | 0.0942 | 10.6 |
| 1.01619 | 6.61306 | 0.1438 | 6.95 |
| 1.25580 | 3.05031 | -0.4455 | 2.25 |
| 2.75326 | 0.51021 | 505.6 | 0.0020 |

The signs sum to +1, as degree theory requires.

**Family (family_check.py, family_threshold.py).** Rederived the determinant formula, axis factorizations and discriminants. Rechecked the strip signs in a separate Bernstein implementation. Nine members of the strip, with a^2 from 9 to 10^6, each gave seven regular images through the unrelated resultant route.

**Their verifiers.** check.py ACCEPT. check_slices.py ACCEPT (112 slices, 68 nonempty, 33,712 points). mutate.py rejected all 10 mutations.

**Lean.** All six modules built in a scratch copy with Lean 4.33.1. The only axioms are propext, Classical.choice and Quot.sound. A search found no sorry, axiom declaration, native_decide, admit, unsafe, implemented_by, extern or opaque. I restated the theorem without any project definitions and derived it from theirs, so the formal statement does match the English claim: seven images, three connected components, nonzero determinant at each image.

## Could not check

* The journal version. OUP returned 403, so PRIOR-WORK.md's "retains the caveat about universality" is unconfirmed by me. Equation numbers and wording are checked only against arXiv v1.
* Novelty and completeness of the prior-work search, including the upper-bound method. R3 shows the current search has holes.
* Whether bullet 3 is actually false, not just unproved, for 6<=A<6.9641.
* The exact shape of the seven-image source region. The figures in S2 are floating-point estimates.
* The conjectures, beyond rerunning the supplied slice checker.

## Running my scripts

`python family_threshold.py` needs only the standard library. The others need sympy and python-flint (seven_region_scan.py needs numpy) and run from this directory. seven_region_scan.py is a floating-point scout that uses their septic, so it is not independent evidence.

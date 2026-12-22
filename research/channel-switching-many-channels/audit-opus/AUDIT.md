**Claim 1 (order, identical channels, average and discounted): SOUND. Claim 2 (n=3, no constant timer, every parameter pair): SOUND. Claim 3 (rate and constant): SOUND. Claim 4 (unequal rates, rational counterexample): SOUND.**

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *The two optional suggestions, 4 and 5, have been taken up as well. The checkers named here are now in `checks/`, and `base/` is the [page for two channels](../../channel-switching-optimal-policies/README.md). Passages in square brackets shorten the original.*

No gap was found in any proof step. All findings below are MINOR or OPTIONAL: wording, scope and one free strengthening. "Sound" here means I followed the proofs and could not break them. It is a review by an AI model, not an external review.

# Findings

**1. MINOR. The cool-off half of the rate statement needs its condition and a warning (RESULT.md, "Further results").**
"Sufficiently long" is true but the reader is not told how long. The proof needs only $`R_2<r`$, which works out to an explicit condition. The approach is also very slow, so the formula must not be read as a finite-n estimate. In my simulation the cool-off loss divided by the leading term was 1.14 at n=3, 1.31 at n=10, 1.20 at n=20 and 1.00(3) at n=40 (a=1/2, c=1/8, cool-off 1.5a). With cool-off 4a it was 4.4 at n=14.

[Replacement text, now in README.md (Theorem 4) and rate.md §2: the condition $`\sigma>\gamma\log\bigl(2(2-\gamma)/(1-\gamma)\bigr)`$, called sufficient and not claimed necessary, and the warning about small $`n`$.]

**2. MINOR. RESULT.md never defines the timers.**
"Neither constant timer is optimal" depends on the class. A reader may take it to include timers with another visiting order or ones that leave good. By claim 1 those are not the natural competitors, but the theorem as proved is for the class in timing.md §1. [Replacement text, now in README.md: the definition of the two timer families.]

**3. MINOR. Say how small the strict loss is.**
Strictness is a theorem, but the practical loss of the best cool-off is tiny. It should not be sold as an operational improvement. [Replacement text, now in README.md: the size of the loss of the best cool-off and of the best call gap.]

**4. OPTIONAL. The counterexample is stronger than stated (unequal.md, RESULT.md).**
The bound 1/2 also holds for largest-belief rules that may leave good channels. So the largest-belief clause fails by itself, not merely "the joint order property". Proof, and a family of parameters, in `EXTENSION.md`. That text is unreviewed, so either have it checked or leave the present correct wording alone.

**5. OPTIONAL. CONJECTURES.md, last item.** The numerical evidence has a direction. [Suggested sentence, now in CONJECTURES.md: the threshold fell as the second belief rose. The referee adds that this says nothing about other states and is not proved.]

# What I checked by hand

* **Recursion.** Forced waiting preserves (I), (C) and the monotonicity, convexity and slope bounds. The induction on the number of positive entries gives (3), (E), (K), (C). The terminal bonus really satisfies all input properties, including equality (K). The one-sided curvature step uses only the lowered chord, and I found no hidden differentiability assumption.
* **Limits.** Discounted contraction, vanishing discount at fixed grid with span at most $`na`$, and the grid limit are in a legitimate order. Subsequences suffice for a policy. The value is unique by verification. The bias uniqueness argument for the average problem also holds.
* **Verification.** (8) covers private randomisation, history dependence, several paid changes at one instant and limsup. Leaving good has slack at least $`c>0`$ for the limiting bias, so ties cannot make leaving good necessary. First contact needs belief at least $`c/a`$, which gives a positive reentry time and local finiteness. The result is an existence statement and says so.
* **Timers.** The support argument, (11)–(23), both second-order expansions and the final linear combination. The contradiction holds for every $`0<b<1`$, $`0<r<1`$, $`D_0>0`$. These cover every pair $`0<c<\gamma^2`$ and every positive timer. No sign of the auxiliary slope is assumed. The §5 example bounds are right.
* **Rate.** (25)–(29), the index shifts, the coupling and the truncation. The time limit is taken first at fixed $`n`$, then $`n\to\infty`$. Error constants depending on $`n`$ are only in terms that vanish in the first limit. Both bounds have the same constant.
* **Unequal rates.** Theorem 5 in both directions, both rational bounds (21/40 < 24/40, and 1/2+1/140), and Theorem 6 including the n-round claim, the span bound and the truncation argument.
* **Base quotations.** The identities and two-channel facts used are stated in `base/`. (25) also follows independently of the base.

# What I computed, from the statements only

All values are floating point and uncertified.

| Check | Result |
|---|---|
| n=2 control, a=.5, c=.125 | formula .57072, time lattice (step .05a) .57026 |
| n=3 optimum, same parameters | continuous solver .6236906, lattice extrapolated to zero step .6236895 |
| n=3 best cool-off, best call gap | .6234838, .616693. Exact event simulation agrees (.62343(9), .61670(8)) |
| 35 pairs (a from .05 to .97, c/a² from .02 to .97) | optimum strictly above both timers every time. Cool-off gap 2.7e-9 to 2.5e-4, call-gap gap at least 2.0e-6 |
| Unrestricted n=3 lattice, 10 average and 6 discounted parameter sets | all destinations and leaving good allowed. No order violation beyond an end-of-grid artefact, which shrinks from 3e-7 to 2e-12 as the last age goes from 12 to 24. Leaving good never profitable. (K) to rounding error |
| Unrestricted n=4 lattice, 3 parameter sets, coarse steps | no order violation, leaving good never profitable |
| Rate constant, a=.5, c=.125, cool-off 1.5a | loss/lead 1.195, 1.119, 1.066(10), 0.998(26) at n=20, 26, 32, 40 |
| Same, cool-off 2.5a (inside the proved condition) | 1.644, 1.288, 1.071(46) at n=20, 30, 40 |
| Rate constant, a=.7, c=.245, cool-off 1.5a | 1.294, 1.209, 1.118, 0.999(33) at n=8, 12, 16, 22 |
| Unequal example | unrestricted .52080 on the lattice, two slow channels .52099 exactly, all greedy rules .50000 |
| Own derivation of the timer sign certificate | same three polynomials, 30, 49 and 99 terms, all coefficients positive |

**What these show.** The order claim, the strict timer loss and the rate constant are consistent with independent calculation, and a wrong constant by 10 percent would be visible in the last rate rows. **What they cannot show.** A finite list of parameters says nothing about all pairs. A lattice cannot prove a continuous-time statement. The rate runs test the cool-off rule, that is the upper bound on the loss. The matching lower bound for the optimum rests on the proof alone. The smallest cool-off gap (2.7e-9) was not tested for solver convergence. Gaps of 3.5e-8 and above were unchanged under refinement in the cases I tried.

# Lean

`verify.sh` was run on a scratch copy and passes. Seven theorems, only the standard axioms, and the altered endpoint is rejected. The statements match CHECKS.md. They are conditional algebra: the endpoint identity, regularity, the options in the recursion and attainment enter as hypotheses. I also instantiated the hypotheses of `best_destination` with a nonconstant example, so it is not vacuous. CHECKS.md is honest that the recursion, stochastic process, limits, timers, rate and unequal rates are not formalised. "Partial Lean verification" in RESULT.md is accurate.

# Not checked

* Novelty and prior work, except that the timer class matches Section 2 of arXiv:2101.03888v2.
* The alternative moment derivation in CHECKS.md §4 in detail. The main proof does not need it.
* `audit_timing.py` and `check_timing.py` line by line. I ran them and rederived the certificate separately.
* The optimum for n≥5 numerically, or for n=4 on a fine grid. Theorem 6 numerically beyond the one example at two fees.
* Any interval-certified numerical value.
* The proofs of the base result itself, taken as already refereed.

# Files beside this one

`lattice3.c`, `lattice4.c` (order, value), `contin3.py`, `crosscheck.py` (continuous n=3 optimum and timers), `simrate.c` (event simulation), `timing_algebra.py` (certificate), `unequal_lattice.c`, `unequal_family_check.py`, and their logs. No author file was changed.

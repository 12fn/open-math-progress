# Referee report

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *It is an edited copy: only paths, mentions of working files and notes on how the jobs were run were changed or removed. The folder `code/` is now `checks/`. The further results of the referee are in [proof.md](../proof.md), sections 8 and 9, and the larger gains found by search are in [CONJECTURES.md](../CONJECTURES.md). The programs of the referee are not published. Two planted errors in `cert_L3.py` and one in `cert_small.py` that were missed then are now caught by sharper assertions; the two in `cert2_L3.py` change only digits after the twentieth.*

*Written by an AI referee (Claude) in a session of its own. It covers sections 0 to 7 of the proofs and the conjectures.*

**SOUND WITH FIXES.** Theorems 1-6 and Proposition 7 hold. Conjecture C2 is FALSE, and with it the "distance three: none found" part of C5; CONJECTURES.md must be corrected before anything goes out.

## Verdict per statement
| item | verdict |
|---|---|
| T1 dropping sites, T2 monotone, T3 Lipschitz | correct, all rates may depend on time; T3 needs one more clause (fix 8) |
| T4 two-site current | correct (own symbolic solution) |
| Theorem 1 | correct; J_per and J_av recomputed, both certificates valid |
| Theorem 2, and smooth rates | correct, uniform in L |
| Theorem 3, L=1 and L=2 | correct; steps 1-4 checked by hand, no gap found |
| Theorem 4 | correct |
| Theorem 5 (i)-(iii) | correct |
| Theorem 6 | correct; the constant in O(T^2) depends on L, rates and shape (fix 9) |
| Proposition 7 | correct; c = 1.05066636e-4, same exact fraction |
| C1 one inner bond | not refuted |
| C2 entry and exit together | **REFUTED**, certified counterexample |
| C3 equal means | not refuted |
| C4 best gain 0.00102 at L=3 | out of date: 1.135e-3 found |
| C5 pairs of bonds | "distance three: none found" is wrong at L=3 and L=4 |
| Katz et al. statement | agrees with the paper's Corollary 11, eq. (4) and conclusion, and with proof.md section 7. proof.md does not mention Katz |
| "Whose question" in RESULT.md | misstates the source (fix 6) |

## The counterexample to C2
L=3, two phases of length 3/50. Rates (a0,a1,a2,a3) = (1/10, 10^4, 56, 5/2), then (19/10, 10^4, 56, 1). Only entry and exit vary.
J_av = 14924579530000/16480923046703 = 0.905566969017. J_per = 0.905684316963818. Gain 1.2959e-4.
- Certified with my own 220-bit interval program, separately for the flow over each of the four bonds.
- A second program (quad precision, nonnegative arithmetic) finds the same sign for the nearby protocol (0.1,1e4,56,2.5375),(1.9,1e4,56,0.9625), period 2 pi/51.8.
- L=4: rates (a0(t), 2e7, 48.6, 2e7, a4(t)) reach 9.8e-4 (search, quad precision).
- Why it was missed: the gain needs a first hop thousands of times faster than the entry. At a2=56 it is negative for a1=2000 and positive for a1=5000.
- It does not touch any theorem. Theorem 4 lets only ONE end vary.

## What was checked
"Own" means written by me, not copied from the author. I read RESULT.md, proof.md and CONJECTURES.md first. The basic simulator, the exact J_av and Thm 1 runs and the first L=2 climbs were written before I opened `code/`; the interval certificate, the Theorem 4 brute force and the later searches were written after.

**Theorem 1.** Own quad-precision program and own interval certificate: J_per = 0.2832562538372286202275720300212360596 on every bond, J_av = 645/2278 exactly, difference 1.131458e-4, gain 3.99607e-4.
- `cert_L3.py`: directions of rounding, the truncation of both series, the P(Pois>n) weights and the residual bound are right. The overlap constant is right: my interval value for 8 periods is 0.56838, n/kappa = 14.0752.
- `cert2_L3.py`: the test-function inequality, the remainder bound and the l1 norm bound are right.
- The asserts are weaker than the statements (fix 10).

**Theorem 2.**
- (i) The product chain has entry 1, inner rates Lam, exit Lam-1; the coupling holds for any behaviour of site 3 because a_3 <= 1. From an empty start P(site 4 full) <= 1/Lam at all times, so also in the periodic regime.
- (ii) |s|_1 <= 2 a_3 P(site 4 full) is right, and so is the contraction bound. "Uniform in L" is justified: L enters only through (i).
- The averaged system needs only an upper bound, and T1 gives it exactly, so no error term is missing.
- The added bonds follow site 3; the old exit becomes the hop 3->4.
- Numbers: 1.131458e-4 - 3.015e-6 = 1.1013e-4; divided by J_av this is 3.889e-4. Smooth: 1.1013e-4 - 1e-5 > 1.0e-4, just.
- Own runs for L=4,5,6 with added rate 1e2, 1e3, 1e4, 1e6: gain 3.9961e-4 to 3.9967e-4 in every case.

**Theorem 3.**
- Step 1: the last-hop decomposition and the Jensen direction are right.
- Step 2: the reduction to atoms is weak continuity of a continuous periodised kernel, with the half weight on the diagonal. Both bounds on tau, the bound on m and the case of a large mass hold. A minimiser exists.
- Step 3: the derivative formulas are right (a pair spanning several lifts of a gap is counted by the sum over lifts). One-sided conditions are used correctly for gaps with u_i=0 or w_i=0, including gaps with no mass at all. X is unchanged across atoms and decreases with d-mass. The sign argument also works when the next gap with u_i>0 is the same one.
- Step 4: the algebra is right.
- Attack: 28,000 starts with 2 to 5 phases, each climbed (16.7 million evaluations), rates over six decades and more, periods from 1e-7 to 1e3 and beyond. Another 28,000 climbs with a scale-free score. Largest gain 6.7e-15, which is roundoff. The same scale-free program finds the C2 counterexamples at L=3, so it can see a gain.

**Theorem 4.**
- The process equals the best path system: exact dynamic programme over all choices to skip rings, all words up to length 14, 11, 9, 8, 7 for L=1..5, plus 20,000 words of length 20-27 for each L. No mismatch.
- The rank axioms were tested on all subsets of the entry rings, and of the exit rings: no failure. The same test fails for an inner bond, so it can fail.
- The formula for the second derivative is right: the diagonal has measure zero, and two entry rings with no other ring between them are parallel or loops.
- Inhomogeneous and time-dependent other rates are fine for concavity. The step to J_av needs the other rates constant, as stated.
- Passage to the long-run current: a pointwise limit of concave functionals is concave. T3 gives continuity in L1. Time shifts are fine.

**Theorem 5.** Own symbolic J_3. The numerator has 67 terms, six of them negative, and the six squares leave no negative coefficient, so the certificate covers all positive rates. Denominator coefficients are positive. (ii) is right, strict because the probability is < 1.

**Theorem 6 and Proposition 7.** The commutator algebra holds, including the counter part. Bounded measurable shapes are enough. G is exactly symmetric in my rational runs for L=2..5, also with backward hops. J = 1780/3159, c and 586400/767637 agree exactly.

**T1-T3.** 200,000 random coupled histories, L=1..8, random starts, 19 million steps: no failure.

**Conjectures.**
- C1: second-order form in quad precision for L=3,4,5, rates over 14 decades, scale-free score: always negative. Large amplitude, 2 to 4 phases, L=3,4,5,6: about 29 million evaluations, none above 7e-15 (roundoff). Chains L=6,7,8 with random fast and slow bonds: 33,000 protocols, none above 6e-11 (floating matrix exponential; the L=6 climbs in stable arithmetic give no gain).
- C3: at equal rates the full second-order form has largest eigenvalue 1e-16 for L=1..8 over the whole frequency range. This covers all patterns at small amplitude, up to the frequency grid (120 points; 40 at L=8). Large amplitude, L=3,4,5: 25 million evaluations, nothing. L=6,7,8: 33,000 protocols, all negative.
- C4: larger gains were found by search; see CONJECTURES.md.
- C5: at L=4 and large amplitude, neighbours reach 7.2e-4 to 8.6e-4 and distance two 7.4e-4 to 1.29e-3. Distance three (bonds 0 and 3, L=4) has second-order size 2.2e-4, and distance four (L=5) 1.2e-4; these two are double precision only.

## Planted errors
All seven programs were rerun in a copy: all pass. Then one error at a time.
| program | caught | not caught |
|---|---|---|
| cert_L3 | wrong entry rate; hop onto a full site; phases in wrong order; series cut at 40 terms; Poisson weight off by one; Lam=10^5; weaker modulation | overlap with max instead of min; loss formula 4 times too small |
| cert2_L3 | wrong exclusion rule; counter on two bonds; one squaring too few | Taylor remainder dropped; max instead of min in the lower bound (both change only the 21st digit or later) |
| cert_small | sign of c; counter term lost; w for w^2 | the factor 1/2 lost (prints 2.10e-4 and still passes) |
| ceil3 | wrong J_2; weights swapped; 5/4 for 4/3; one square dropped | |

I recomputed the overlap, the loss, the enclosure and c independently, so the uncaught errors do not matter for the truth of the theorems.

## Required fixes (old text -> new text)
**1. CONJECTURES.md, C2.** Old: `**C2. Varying only entry and exit together never helps.** Evidence: second order L=3,4, max about 1e-14; climbs L=3,4 with the same caution.` -> New: `**C2 (refuted). Varying only entry and exit together can help.** L=3, two phases of length 3/50, rates (1/10, 10^4, 56, 5/2) then (19/10, 10^4, 56, 1): J_av = 14924579530000/16480923046703, J_per = 0.905684316963..., gain 0.013%. The earlier searches missed it because it needs a very fast first hop.`

**2. CONJECTURES.md, C5.** Old: `distance three or more none found. Evidence: L=3,4 only.` -> New: `distance three (entry and exit at L=3; bonds 0 and 3 at L=4) about 1e-4 to 2e-4, only when a hop between them is very fast. Evidence: L=3,4 only.`

**3. CONJECTURES.md, C4.** Old: `0.00102 (L=3), 0.00194 (L=4), 0.0022 (L=5)` -> New: `0.00113 (L=3), 0.00195 (L=4), 0.0022 (L=5), as fractions of the current`

**4. CONJECTURES.md, Mechanism.** Old: `L=2 has no pair of bonds of this kind except entry and exit.` -> New: `Entry and exit can play these roles too, if a very fast hop lets sites act as a store; at L=2 this is not enough (Thm 3).`

**5. RESULT.md, "Not shown".** Old: `**Not shown:** the largest possible gain;` -> New: `**Entry and exit together** can give a gain at L=3 (0.013% in a certified example), although neither alone can. **Not shown:** the largest possible gain;`

**6. RESULT.md, "Whose question".** Old: `The literature we started from asks it for the flow model, not for the exclusion process.` -> New: `The paper we started from (Massas and Margaliot, arXiv 2607.25435) proves that timing never helps in the ribosome flow model and asks which other "nonlinear transport systems" behave the same way. It does not ask about the exclusion process.` (Quotation not taken from the paper itself; the audit of prior work should confirm it.)

**7. RESULT.md, item 7.** Old: `gain 1.0506e-4 eps^2 + O(eps^3)` -> New: `raise the current by 1.0507e-4 eps^2 + O(eps^3), about 0.019% eps^2 of the current`. (The number is a difference of currents, not a gain as defined; 1.0506 is cut off, not rounded.) proof.md may keep `1.0506...e-4`.

**8. proof.md, T3.** Old: `so N hops too. Hence |J_per(a)` -> New: `so N hops too. For two rate functions, start from min(a_k,b_k) and add the missing rings of each. Hence |J_per(a)`

**9. proof.md, Theorem 6.** Old: `Then J_per = J_av + O(T^2), for every L.` -> New: `Then J_per = J_av + O(T^2) for every L; the constant depends on L, the means and the shape.`

**10. Tighten asserts to what is claimed.**
- `code/cert_L3.py`: `assert gap>F(8,100000) and gap/Jav>F(39,100000)` -> `assert gap>F(1131,10**7) and gap/Jav>F(399,10**6)`; `gap-loss>F(75,1000000)` -> `gap-loss>F(11,100000) and (gap-loss)/Jav>F(38,100000)`.
- `code/cert_small.py`: `assert c>0 and f>0` -> `assert c==F(109371647402827073610700,1040974100520949176109849737) and f==F(586400,767637)`.

**11. proof.md, table, Thm 1.** Old: `an explicit rational example with a gain at L=3` -> New: `an explicit rational example with a gain at L=3 (small: 0.04%)`. Row Thm 2: old `has a gain bounded below for all L>=3` -> new `has a gain above 0.038% for all L>=3`. Row Prop 7: old `gives a gain at L=3 (exact` -> new `gives a very small gain at L=3 (exact`.

**12. RESULT.md, status line.** `No referee` is no longer true. New: `Read by its author and one AI referee; no outside reader, no Lean.`

**13. Comments that promise checks the code does not make.** `code/check_L2.py`: delete `; (v) minimiser of R really has X=0`. `code/cert_small.py`: `(L=2..5)` -> `(L=1..4)`.

**14. proof.md, remarks after Theorem 4.** Old: `varying only the entry and one inner bond can give a gain.` -> New: `varying only the entry and one inner bond can give a gain, and so can varying only the entry and the exit (L=3, small: 0.013%).`

The new asserts of fix 10 were run in a copy of `cert_L3.py` and `cert_small.py`: both pass.

Wording otherwise fine: no "first", no advice for cells or roads, the model is named as a model.

## Known results that make parts routine (from memory, not searched)
- T1-T3: attractive coupling (Liggett); the same for tandem queues with blocking (Shanthikumar, Yao, Buzacott).
- Theorem 4: gammoids (Perfect, Mason); concavity of throughput in tandem lines. L=1 is a loss system with time-varying arrivals, near "Ross's conjecture" (Rolski, Heyman, about 1980).
- Path picture: last-passage percolation. Theorem 5(ii) uses Derrida, Evans, Hakim and Pasquier.

## Not checked
- The web and the original papers. Katz et al. was read only as a text copy; Massas and Margaliot only through notes.
- The author's floating searches were not rerun.
- Large L for the conjectures (beyond 8).

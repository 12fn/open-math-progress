# Referee report (edited): sound with fixes

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`. The report was edited for this page: file names, two notes on how the work was run, and a closing paragraph about computer jobs were changed or removed. No finding was changed.*

*Written by an AI referee (Claude). "The author" is the AI agent that wrote the draft. "The paper" is [Opmeer (2025)](https://doi.org/10.1371/journal.pone.0333087). The extension it mentions is now [smooth-births.md](../smooth-births.md).*

No theorem broke. Every lemma, theorem and certified example C1-C6 stands for the model written in proof.md section 1. Required: disclose that the finite-age problem in proof.md is not the paper's finite-age problem (fix 1), correct the claims about the paper (2, 3), state two missing assumptions (4, 5), narrow one claim (6), correct one test count (7), and repair two checks in the certificate programs (8, 9). The rest is wording.

## 1. Source (Opmeer 2025, PLOS One, e0333087)
- **Model.** With A=inf, section 1 is the paper's model: growth to l_max*f, intake l^2, births r0*f*l^3 at or above l_m and **zero below it**, chemostat food, 0<=F<=Fmax.
- **Finite age limit: a difference nobody mentions.** The paper gets births from the balance int (beta-M-F)n da = 0 up to amax, i.e. births = n(0)-n(amax). proof.md uses births = n(0). In scaled form the paper has R = B(1-S(A)). Lemma 2's end value becomes W(A)=S(A)(x(A)^3-pB), which has no fixed sign.
  - The count for the paper's own finite-age problem is therefore: at most 4 switches, and at most 3 if pB<=x(A)^3 at the optimum.
  - I found no case with 4. About 17,000 linear-programme cases gave none, but many of those had fished bands thinner than a cell, so they are weak evidence. About 3,740 cases on a dual solver also gave none, and pB/x(A)^3 never passed 1 there (largest .99996). This is evidence, not proof.
  - The author's output for Table 1 (now checks/out/table_check.txt) has "trunc" rows, so the difference was known. It is not in RESULT.md.
- **What the paper proves.** Bang-bang control only. It calls the analysis partial, solves numerically, and says only that the size "seems" to converge. The number of switches, a condition for one size, and the limit are left open.
- **"Its argument does not cover p=1+3k, q=3kf": right.** The argument needs the two coefficients not to vanish together. But the paper's conclusion is correct for its own finite-age problem. A free adult rule needs W=0 on adults, so pB=x(A)^3, so W(0)=xb^3-x(A)^3<0. But G=(1+3k)x>0 on juveniles forces W(0)>0. With births=n(0) and finite A there is no free rule either (Theorem 1). It can occur only for A=inf, and only with xb>0, since it needs xb^3=(1+3k) int Sx^3.
- **The formula for immature fish.** It is not in the stated model. It is the smoothing the paper uses "for numerical purposes": beta = r0 f l^3 (1+(1/2)e^{-10(l-lm)})/(1+e^{-10(l-lm)}), l in cm. It rises from 1/2 to 1, so immature fish get half the adult fecundity. That does not approximate the stated beta, which is 0 there.
- **Table 1, recomputed by my own programme.** Largest deviation from the seven printed ratios:

| version | births=n(0) | births=n(0)-n(amax) |
|---|---|---|
| stated model, 0 below l_m | .0186 | .0192 |
| half below l_m, or the printed formula in cm | .0012 | .0006 |

  So the table is reproduced to about rounding by the printed smoothing formula with the paper's own balance, and not by the stated model.
- **Which theorems hold for the smoothed formula.** The bound 3 does (author's remark (d) for a sharp half; the referee's extension, now smooth-births.md, for the printed formula). Theorems 2-6 and 9 are for the stated model only.
- The S1 code file could not be fetched and was not read.

## 2. Line by line
| Item | Result |
|---|---|
| Lemma 1 | Correct. Standard. |
| Lemma 2 | Correct, signs and end terms included. Standard. |
| Theorem 1 | Correct in all cases, for births=n(0). Shorter proof in section 6. Remark (d) misses a second coincidence (fix 11). |
| Lemma 3 | Correct. |
| Lemma 4 | Correct. |
| Theorem 2 | Correct in all cases (x*<0, =0, <=xb, >=m, lc=m). One text slip (fix 10). |
| Theorem 3 | Correct, also for finite A and phi=inf. |
| Theorem 4 and corollary | Correct, including 3K/(M+3K) and 324/175. |
| Theorem 5 | Correct; needs rho(f)>1 (fix 5). |
| Theorem 5' | (a) correct. (b) correct when the compactness step is written out. |
| Theorem 6 | (a)-(c) correct. (d) needs x*>xb (fix 12). A=inf should be said. |
| Theorem 7 | Correct for Theorems 1-3 and Lemmas 3, 4. For A=inf convergence is an assumption, not a consequence (fix 4). |
| Theorem 7' | Correct, same assumption for A=inf. |
| Theorem 8 | Correct. |
| Theorem 9 | Correct, every step followed. |
| Lemma 5 | Correct, first-term sign included. |
| C1 | Confirmed. Y=.583719708 at f=.849822, sizes .419186/.526533/.715273 (30 digits, all signs of W right). Own population simulation tends to .58372. |
| C2 | Confirmed. Least D-xb^3/(1+3k) about .00205, .00161, .00161 on 400 food levels each. A=3.6 is for births=n(0). |
| C3 | Confirmed. m=.38: four pieces .0500535861, best single .0498458. m=.2 and .48: one size, .0886348 and .00548172. |
| C4 | Confirmed. .633306, .630976, .638812 at f=.565, .570, .5816. |
| C5 | Confirmed. f=.653219, Y=.379610, size .449676; one local maximum on 300 food levels. Capped sizes .44625, .44934, .44964 at phi=50, 500, 5000. |
| C6 | Confirmed on 400 food levels from the viability limit .81594. |

## 3. Own random tests (linear programme from the definition, xb>0 and finite A included)
- **Theorem 2:** 28,880 comparisons with k .05-10 and phi .1-100. 28,706 agreed at once, 2 were too close to call, 172 disagreed. In all 172 an explicit rule computed at 40 digits beats the single size, as the theorem says; my grid was too coarse.
- **Theorem 3:** applied 13,267 times, no violation. **Theorem 5:** applied 3,307 times, no violation.
- **Four or more switches:** 47 grid patterns looked like it. All fell to at most 3 on a finer dual solver.

## 4. The author's programs, run in a separate copy
- **libm assumption.** True here as far as tested: worst error .51 ulp for exp and .52 for log over 400,000 random points each (glibc 2.39, aarch64). It can be avoided at no cost. With a relative 1e-12 margin instead of 4 ulp, C1, m=.2, m=.48 and three C4 points all certify, with the same C1 yield interval.
- **"below f0 no population (checked below)" is not checked.** f0 comes from floating-point bisection. A scan starting at f0*(1-1e-9) proves it by intervals in all three cases (fix 8).
- **iv_checks.py, plaice().** One assert ends in "or True", so it tests nothing. The proper test passes with the same result (fix 9).
- **Planted errors.** 12 planted: 9 caught by the program's own check, 1 visible only by comparing outputs, 2 missed.

| Program | Planted error | Caught? |
|---|---|---|
| cert.cpp | wrong closed form | yes |
| cert.cpp | wrong birth scaling | yes |
| cert.cpp | envelope power 2 instead of 3 | **no**, still prints CERTIFIED |
| iv_checks.py part 2 | wrong right side | yes |
| iv_checks.py part 2 | wrong integral formula | **no**, prints "holds at every food level in [1,1]", 1 cell |
| check_lp.py | two errors | yes, both |
| check_general.py | two errors | yes, both |
| condcheck | error in the test; error in dual.hpp | yes, both |
| simulate.cpp | food left out of births | only by comparing .6127 with .5837; no built-in check |

  The envelope power is right on paper (I checked the argument), so C1 and C3 are not affected.
- **The 2 mismatches not looked at.** They are the 6th and 7th of seed 2 (k=7.78738, m=.338459 and k=9.25951, m=.584822). At 60 digits the single size satisfies the optimality conditions in both, as Theorem 2 says.
- **The count of 80,000 is too high.** In 989 cases (924 solver, 65 criterion) a nan came back, and these were counted as agreement (fix 7). The ones I looked at have very large phi.
- **The 32-piece pattern.** My own programme gives the same kind of pattern on coarse grids, with gains of about 1e-13 where I noted them, and they vanish on finer grids. It is linear-programme degeneracy, not a counterexample. I did not rerun the author's 200-case seed.

## 5. Required fixes
1. **proof.md section 1**, after "Age limit A in (0,inf].", add: " For finite A we take births = n(0). The paper's finite-age problem uses births = n(0)-n(A), i.e. R=B(1-S(A)). There the end value in Lemma 2 is S(A)(x(A)^3-pB), and the proof of Theorem 1 gives at most 4 switches, or 3 if pB<=x(A)^3. The finite-A statements below are for births = n(0)."
   **RESULT.md**, after "A age limit.", add: " For finite A births equal n(0); the paper's own finite-age balance is n(0)-n(A), for which only a bound of 4 is proved."
2. **RESULT.md item 2.** Old: "the paper's argument does not cover it, and it changes no value." New: "the paper's argument does not cover it, but the paper's conclusion is correct for its own problem, which has a finite age limit. A free adult rule can occur only with no age limit and xb>0, and it changes no value."
   **proof.md Remark (a).** Old: "It is one coincidence of parameters and changes no value." New: "It can occur only for A=inf and xb>0, so the paper's conclusion holds for its own finite-age problem. It changes no value."
3. **RESULT.md, Table 1.** Old: "The author's Table 1: the model as stated differs by up to .018. Half the adult fecundity below maturity, as a formula in my text copy reads, matches within .002." New: "The author's Table 1: the model as stated differs by up to .019. The paper's numerics use a printed smoothing formula that gives immature fish half the adult fecundity; with it the table is matched within .002 (a referee's program: .0006, using the paper's balance n(0)-n(amax))."
   **proof.md Remark (d).** Old: "(a formula of this kind is printed in the text copy I used, see RESULT.md)" New: "(the paper's smoothing formula, used for its numerics only, has this limit, see RESULT.md)"
4. **proof.md 5a.** Old: "All integrals converge and Sw->0 when A=inf." New: "When A=inf we assume that all integrals converge and Sw->0." Same assumption in Theorem 7'.
5. **proof.md Theorem 5.** Old: "A=inf. Suppose r f^4 e^{-a_m} <= 1+phi" New: "A=inf and rho(f)>1. Suppose r f^4 e^{-a_m} <= 1+phi". At rho(f)=1 only "never fish" is admissible.
6. **RESULT.md item 7.** Old: "Same bound and same conditions for every growth law" New: "Same switch bound and same conditions of items 3 and 4 (Theorems 1 to 3 only, not 4, 5, 6 or 9) for every growth law"
7. **RESULT.md tests.** Old: "80,000 random cases against the dual solver, 12 mismatches. All 10 that were printed were rechecked at 60 digits and agree with the theorem (switch age too late for double precision); the other 2 were not looked at." New: "80,000 random cases against the dual solver, of which 989 returned nan and tested nothing; 12 mismatches in the rest. All 12 were rechecked at 60 digits (2 of them by a referee) and agree with the theorem (switch age too late for double precision)."
8. **cert.cpp.** Old: "f0*(1-1e-12)" New: "f0*(1-1e-9)". Before the scan add: `{Cell C=mk(a,a); if(c<=9&&!neg(itg(cu(C.d,1,0),I(1),C.am,I(0),true)-C.Bh)){puts("f0 not proved");return 2;}}`. Replace both 4-ulp pads by a relative 1e-12 margin and drop the assumption from proof.md section 7 and RESULT.md. Say in a comment that the envelope power 3 rests on the paper proof and is not tested by the program.
9. **iv_checks.py plaice().** Delete the line "assert l>=hi(am(I(fa))) or A is not None or st<1e-4 or True". Old: "if l>=hi(am(fp)) and v>0:" New: "if l>=hi(am(I(fa))) and v>0:". After the loop add: "assert ff<.6 and n>10".

## 6. Smaller fixes and advice
10. **proof.md Theorem 2(ii).** Old: "(or only falls)" New: "(or only rises)".
11. **proof.md Remark (d)**, add: "If p=2(1+3k) and q=3kf then G=0 on juveniles; as in Theorem 1, some optimal rule still has at most 3 switches."
12. **proof.md Theorem 6(d).** Old: "0<1-t<1 at x* and the rest at x2" New: "0<1-t<1 at x*>xb and the rest at x2". Section 4, first line, add: "A=inf in this section."
13. **Reads as if about a real stock.** RESULT.md C2, old: "One size is best for every cap and every h." New: "In this model one size is best for every cap and every h." Gain section, old: "Plaice-like maturity: no gain." New: "Plaice-like maturity: no gain in these model runs." I found no sentence that is direct advice.
- **Standard, do not sell:** Lemmas 1 and 2, existence, the bang-bang form, sufficiency at fixed food, Theorem 6(a).
- **Three results a modeller would care about most:** (1) at most three switches, and three only as leave, fish, leave, fish; (2) the simple test for one minimum size, with the plaice example; (3) one size can fail and then hold again as maturity size grows.
- **Shorter proof of Theorem 1.** Put c=3kf-q, p>0. Juveniles: G=(1+3k)x-c. Adults: G=(1+3k-p)x-c. Both lines pass through -c at x=0. If c>0, each part is (-,+) or shorter. If c<=0 (and not the exceptional case), juveniles are + and adults (+,-) or shorter. So G has at most 3 changes, and 3 only as (-,+,-,+). Appending + for finite A keeps both facts.

## 7. Not checked
- Novelty. The S1 code. Theorems 3-5 for the paper's own finite-age balance.
- Not run by me: gain tables, Lemma 5 differences, the Theorem 8 example, any numerical test of Theorem 9, the author's 200-case run (40 cases rerun), interval part 3 (C5 was recomputed in floating point only).
- My checks of C2-C6 are high-precision or floating-point values on food grids, not interval proofs.
- libm was tested at random points, not proved.

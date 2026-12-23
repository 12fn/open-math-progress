SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: Anthropic Claude (claude-opus-5-6), 23 December 2026. No human has refereed this. No author file was changed.

**Summary.** I found no wrong theorem: all nine items hold under the definitions in `proof.md`. The required fixes are about framing, attribution, one wrong statement about the source, and one citation that is easier to replace by an argument. RESULT.md currently oversells by listing items 6 to 9 under "False": none of them refutes the conjecture as its authors most plausibly meant it.

## 1. What the source says

I fetched arXiv:1610.02369v2 (13 pages). arXiv lists v1 and v2 only.

- **Quotation:** exact, page 11, including the typo "stablity". The abstract has a shorter version ("should be sufficient to assure transversal stability of periodic orbits for any singular timelike hypersurface, provided it is invariant under the geodesic flow").
- **"Vertical stability".** The source does define this for disks. It splits Lyapunov stability into a vertical condition dV/d|z| > 0 and a separate radial condition d2V/dR2 > 0, and calls the first "the necessary and sufficient condition" for vertical stability. "Transversal" is plainly the same thing for a general S, that is, reading (R1).
- **"Strong energy condition".** The source writes it with strict inequalities: sigma+P_phi+P_R > 0 and sigma+P_phi > 0.
- **"Invariant".** Not defined. Every worked case is reflection-symmetric. The authors also cite the first author's preliminary computations on spherical thin shells.

| Item | Failure of the conjecture as meant? |
|---|---|
| 6 (equality) | No. The source's inequalities are strict. It only shows that ">" cannot be weakened to ">=". |
| 7 (escape from the disk) | No. The orbit meets the source's vertical condition and fails its separate radial one. |
| 8 (plane turns) | No. The orbit stays near S, so nothing transversal fails. |
| 9 (Taub and flat) | No. It uses a weaker notion of invariance, and only its borderline case (fix 6). |

So the most likely intended conjecture is **confirmed**, by a short argument (Lemma 1 and Theorem 1). RESULT.md says this only in its second-last "Gaps" bullet. It must be in the verdict.

## 2. Signs (correct)

- Israel: 8 pi S_ab = -([K_ab] - h_ab [K]), n from M- to M+, K_ab = (1/2) d_l h_ab. A flat-inside, Schwarzschild-outside shell gives 8 pi sigma = 2(1-sqrt f)/R > 0, and `[K](u,u) = -8 pi Q(u,u)` there as an identity (checked symbolically).
- Trace: h has dimension D-1, so 8 pi S = (D-2)[K] and Q = S_ab - h_ab S/(D-2). Correct for all D >= 3.
- l'' = K(u,u), hence -sgn(l) a(u) with a = 4 pi Q(u,u) once K+ = -K-. Lemma 1 is correct.
- Gap: testing only u tangent to S is weaker than the SEC of the layer stress as a tensor in M (fix 4). Nothing breaks.

## 3. Items 1 to 3 (correct)

- (1.2), (2.1), (2.2), (2.3) rederived. The invariant set E = 0 stays invariant, because |E'| <= C E when a >= a0.
- Grazing: at l = 0 we have l'^2 = 2E > 0, so every crossing is transversal. Flight times are about 2(2E)^{1/2}/a with E bounded below on finite intervals, so bounces do not accumulate.
- Theorem 2(c): every integration by parts rechecked. All leftovers are O(E) as a derivative, and the corrections are O(E^{1/2}). The time scale c1/e and the constants, uniform on N compact modulo isometries, are right. Bounded derivatives of the metric up to third order on each side are used but not stated (fix 8).
- Theorem 2(b) is correct.

## 4. Item 4 (correct)

|v|^2 + W_mu = 0, the slope 2a|l| on both sides, and the confinement argument for nearby mu' all hold. A strict minimum that is not nondegenerate is enough. Orbits meeting the axis are excluded by the hypothesis, as they must be.

## 5. Item 5 (correct; one citation to tighten)

- **Smoothness at zero transversal energy.** The return map is smooth in (theta, eta), eta = (-2h0)^{1/2}, not in z. Since z is a smooth function of (theta, eta^2), the argument is right.
- **Remainders.** Rederived: E1-E = (2/3) b eta^3/a^2 and a1-a = 2b eta/a, so log(eta^3/a) changes by O(eta^2), which gives (4.1). Replacing a by its value on the curve costs O(eta^3) in y, which is allowed.
- **Twist and area.** The twist is 2k with the right sign. The form dz1 dz2 = eta d eta d theta/lambda degenerates at eta = 0. That is harmless: the collar area is finite and P fixes the edge, so the intersection property holds.
- **Curves enclosing the layer.** They bound a collar invariant under P, for every nearby mu'. Correct.
- **Hypotheses.** Smooth data on each side suffice. The proof needs the twist theorem with a twist of size k and errors O(k^2). I could not open Moser 1962 or Siegel-Moser to confirm that exact form. Fix 5 removes the dependence.

## 6. Items 6 to 9 (my own programs: [`check_metrics.py`](programs/check_metrics.py), [`sim.c`](programs/sim.c))

- **Item 6.** k derived by integrating the Weyl equations; it equals the author's polynomial. Ricci = 0. At the tip 8 pi (sigma, P, P) = (8, -4, -4). The static form vanishes like 8R^2 (its series; the quantity 8 pi(sigma+P1+P2), up to a positive factor) and is positive for 0 < R <= 1/20 at 1,000 sample points, as are the other SEC and DEC quantities. The author's Sturm count makes this exact, and it passes. The equality Proposition is also correct.
- **Item 7.** Vacuum. Up to positive factors: sigma = 104/(q(4q+13)), sigma+P = 52(8q-13)/(q(16q^2-169)), sigma-P = 52(8q-39)/(q(16q^2-169)), sigma+2P = 416/(16q^2-169). All are positive for q >= 5, so SEC and DEC are strict. V = E^2 and V' = 0 at r = 12, V'' = -0.00336. E^2 - V has a double root at q = 13 and no larger root.
- **Item 7, "almost all".** Steps 1 to 4 checked line by line, including the exponent count 3(1+d)/2 < 2 and the null-set step. Correct. My runs to path length 1e9 show the limit itself, which the author's runs did not: starts with vertical ray speed 0.30, 0.10, 0.02 make 6, 19 and 98 bounces and then leave for good, with final vertical speeds 1.3e-2, 1.4e-3 and 6.0e-5.
- **Item 8.** 8 pi sigma = 4 kappa, 8 pi P = 2-2 kappa; SEC and DEC strict. The averaged torque is right and nonzero. An independent integrator gives node angles -0.30811, -0.30338, -0.30256 for push speeds 0.2, 0.1, 0.05; the averaged value is -0.30227.
- **Item 9.** Vacuum, 8 pi sigma = 4/3, 8 pi P = -1/3; correct.

**Author's programs**, rerun in a scratch copy: `check_certificates.py` ALL PASS, `mutation_test.py` 26 of 26 rejected, `bounce_check.py` reproduces.

**Lean** compiles with the three standard axioms only. It proves five facts of linear algebra: the kernel lemma, vanishing on an open set, and three facts on Q for a diagonal stress in dimension 4. It proves nothing about geodesics, layers or stability. RESULT.md and `faithfulness.md` say so honestly.

## 7. Prior work

- **The adiabatic invariant of item 3 is in the source.** Its Section IV has J_z proportional to g^{1/2} Z^{3/2} and envelopes Z proportional to g^{-1/3}. With E = aZ this is E^{3/2}/a. The Newtonian version is Vieira and Ramos-Caro, arXiv:1606.06349 (doi:10.1007/s10569-016-9705-0). What is new in item 3 is the error estimate, the time scale and the generality. RESULT.md and proof.md do not mention this at all.
- **Item 5 has a direct motivation there.** arXiv:1606.06349 reports KAM curves seen numerically for disk-crossing orbits and says smooth KAM theorems "cannot be applied" because of the discontinuity. Theorem 4 gets round that. The method is Lazutkin's.
- Semantic Scholar now answers: six citing papers, the same number an earlier search reported. By title (and one abstract) none treats the conjecture.

## Required fixes (exact replacement text)

**Fix 1. RESULT.md, verdict and headings.** Replace the bold paragraph under "## Verdict" with:

> **In the sense its authors most plausibly meant, the conjecture is true.** The source calls an orbit vertically stable when the force just off the disk points back to it, treats radial stability separately, and writes the energy condition with strict inequalities. With S invariant in the averaged sense, strict SEC gives exactly this for every orbit, in every dimension, by a short argument (item 1). Items 2 to 5 give stronger, dynamical forms of stability. Items 6 to 9 are not counterexamples to the conjecture so understood. They show that strictness, stability inside S, and the invariance hypothesis cannot be dropped if one asks for more. All-time closeness to S for a general orbit that is stable inside S remains open.

Replace the heading "**False**" with "**Limits: stronger or looser readings that fail**". Begin items 6, 7, 8 and 9 respectively with "*If SEC is weakened to allow equality.*", "*If the source's separate radial condition is dropped and all-time closeness is asked.*", "*If closeness to the orbit, not just to S, is asked.*" and "*If invariance is weakened.*". Delete the last bullet of "Gaps", which is now in the verdict.

In RESULT.md, "The question", replace "They did not define "transversal stability" or "invariant" in general." with "For disks they define vertical stability by the sign of the force off the disk; they define neither "transversal stability" nor "invariant" for a general S."

**Fix 2. Wrong attribution of the averaged connection.** The source never mentions Christoffel symbols, a connection or an average of the two sides; it only sets the step function to 1/2 at 0. In proof.md Section 0 replace "The source uses the mean value of the two sides." with "The source does not say which value to use on S; it sets the step function to 1/2 there, which suggests the mean of the two sides, and that is our choice." In RESULT.md, "Prior work", first bullet, replace "static axisymmetric disks, and the averaged-connection rule." with "the force criterion for static axisymmetric disks, and the approximate vertical adiabatic invariant used in item 3."

**Fix 3. Credit the adiabatic invariant.** Add to item 3 of RESULT.md: "The conserved quantity behind this, E^{3/2}/a, is the source's approximate vertical action (its Section IV; Newtonian version in Vieira and Ramos-Caro, arXiv:1606.06349). New here are the error estimate, the time scale and the generality." Add the same sentence after the statement of Theorem 2 in proof.md. Add to "Prior work": "Vieira and Ramos-Caro, arXiv:1606.06349 (doi:10.1007/s10569-016-9705-0), report KAM curves seen numerically for disk-crossing orbits and note that smooth KAM theorems do not apply directly; item 5 proves such curves exist near S."

**Fix 4. Energy condition.** After the definition of SEC in proof.md Section 0 add: "Only u tangent to S is tested, as in the source. The strong energy condition for the layer stress on all timelike vectors of M adds, for D = 4, the condition sigma >= 0. Our positive results do not need it, and sigma > 0 holds in all examples of Theorems 5 to 8."

**Fix 5. Twist theorem.** In proof.md Section 4 replace the sentence "Moser's twist theorem in its small-twist form ... in this annulus." with: "Let N = [1/k]. Since P = id + k(2Y, 0) + O(k^2) in every C^j norm, P^N maps (x,Y) to (x + 2kNY, Y) + O(k) in every C^j norm on slightly smaller annuli, with twist 2kN between 1 and 2 for small k. P^N also has the intersection property, so Moser's twist theorem in its usual form (twist of order one, small smooth perturbation) gives an invariant curve of P^N in this annulus. Between multiples of N the iterates of P change Y by at most O(k)." In "*Conclusion*" replace "The region between the curve and y = 0 is invariant under P." with "The region between the curve and y = 0 is invariant under P^N, and its first N images under P stay in y <= 3k."

**Fix 6. Item 9 is a borderline case.** After the proof of Theorem 8 add: "This example uses the words 'or zero' in (I-weak): K- = 0. If K+(u,u) < 0 < K-(u,u) for all timelike u, the force points to S on both sides whatever the stress is, and (R1) holds trivially."

**Fix 7. Scope of invariance.** Add to "Gaps": "Condition K+ = -K- holds for every reflection-symmetric layer but fails for an ordinary spherical shell, flat inside and Schwarzschild outside. Items 1 to 5 as stated do not cover such shells, although the source mentions them as motivation." ([two-sided-and-equality.md](../two-sided-and-equality.md), part A, would close this gap once refereed.)

**Fix 8. Small points.**
- proof.md, start of Section 2: add "We use bounds on the derivatives of h up to third order on each side; they are uniform on sets compact modulo isometries."
- `lean/LayerAlgebra.lean` refers to "Lemmas 1 and 3", but proof.md has no Lemma 3. Write "the kernel lemma of Section 5".
- RESULT.md, "Not checked": Semantic Scholar's citation list has now been read (six works, none on the conjecture by title).

## Not checked

- Moser 1962, Siegel-Moser section 32 and Lazutkin 1973 at source. Theorem 4 needs only the standard twist theorem after Fix 5.
- Clarke-Turaev: only their statements of assumptions and Theorems 1 and 2 were read. The Remark in Section 6 quotes them fairly. Its last claim (a lapse that makes SEC strict) I checked only in outline.
- Web search (allowance used up), OpenAlex, GitHub, Stack Exchange, zbMATH. Novelty is still provisional.

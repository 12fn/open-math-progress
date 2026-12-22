SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *Notes in square brackets were added for publication. "Author" means the AI that wrote the first draft. `EXTENSION.md` is now `../gap-bound.md`, in a rewritten form. The "first" and "second" examples are now called "unequal gains" and "low outage A". The published `check.py`, `mutation_test.py` and Lean file were extended after this report to cover the two examples that the referee suggests below. The referee has not read those additions.*

The mathematics survives every attack I made. Given the approximate equivalent SINR objective as the author reports it, outage is not quasiconvex in the source share, the every-target theorem is correct, and both safe-range conditions are correct. The fixes concern provenance and an honest statement of size. **I could not open the paper**, so whether this is the paper's objective rests on the author's reading.

## Required fixes (RESULT.md)

**Fix 1. State the size next to the low-outage claim.** The headline invites a reader to think the low-outage effect matters. The gap is 7.9e-11 on an outage of 9.95e-3, or 8 parts in a billion.

[The report gives replacement text here. It is applied in README.md.]

**Fix 2. Say plainly what the witnesses mean in practice.** "Gives no estimate of practical loss" is weaker than what is known.

[The report gives replacement text here. It says that neither example shows a practical loss and that the every-target theorem gives no lower bound on the size of the violation. It is applied in README.md, extended to four examples.]

**Fix 3. Disclose the simulation range.** RESULT.md does not say whether the witnesses lie inside the paper's plotted settings. PRIOR_WORK.md mentions only a "sample normalization in §IV".

[The report gives text to add here. It says that the printed conjecture states no restriction on the parameters, that §IV uses a particular normalization, and that nobody checked whether the values fall within the plotted range. It is applied in README.md.]

If the author can reopen §IV, they should replace this with the actual parameter ranges. If the paper does restrict the parameters, the first sentence must change and the witnesses must be rechecked against that restriction.

## What I checked

**(a) Source.** ResearchGate returned HTTP 403. [A follow-up request to other sites could not be made.] I did not look for other copies. These facts therefore rest on the author's reading:
- the quotation, its location, and the domain 0 ≤ q₁ ≤ 1
- the text of (4), (9) and (12)–(18), including that the sum constraint is met with equality
- the residual law aP_r^b with 0 ≤ b ≤ 1, and the fixed source–relay gain
- the threshold T = 2^{(L+τ)r/L} − 1, inferred from the author's L=100, τ=1 substitution
- the absence of a parameter restriction, and everything about §IV and the figures

Partial support: I derived the SINR from the physical signal chain (relay gain G² = P_r/(P_s|h_sr|²+V+N_r), a two-tap destination signal, amplified relay noise and residual). It gives [γ_sd(1+γ_sr)+γ_srγ_rd]/(1+γ_sr+γ_rd), exactly the author's (12). The threshold is also the natural one for L symbols sent in L+τ slots.

**(b) Event and integral.** Rederived. The success event mX+zY ≥ T, z = Bu(s−T)/(1+s), and all three branches of (1) are correct.

**(c) Witnesses.** `witnesses.py`, 50 digits, closed form against quadrature in the opposite order of integration (agreement better than 1e-30):

| Case | left | middle | right | gap |
|---|---:|---:|---:|---:|
| first | 0.992448919507 | 0.996937937728 | 0.995130330432 | 1.8076e-3 |
| second | 0.00995014506837 | 0.00995016643861 | 0.00995016635962 | 7.8986e-11 |

Monte Carlo on the first, simulating complex Gaussian channels and the signal chain with 10⁸ draws per share: 0.992443, 0.996933, 0.995118, with z-scores −0.68, −0.98, −1.73. The gap is about 200 standard errors. The second gap is far below Monte Carlo reach.

**(d) Theorem and safe range.** I checked each step by hand: the limit R_α, its coefficients ½k² and −(1−α)k, the t³ bound on the relay term, the order of choices (t_L, α, t_M, C, D, q_R), the derivative integral, z−qz' ≤ H, (3) ⇒ H ≤ T(1−z/m), and (2) from (3) at q₀=T/C. No gap found. `theorem_tests.py` carried out the construction for 300 random (T,A,b,p,ε,δ), with p from about 1e-6 to 1−1e-6. It then tested (2) and (3) on 1500 random systems each, many at equality. All were monotone. The control outside the conditions was non-monotone in 571 of 1500.

**(e) Certificates and Lean.** `check.py` and `mutation_test.py` pass as described. The Lean file compiles under 4.33.1 with only propext, Classical.choice and Quot.sound, and has no sorry, axiom or native_decide. Five Lean mutants of mine (two shifted bounds, wrong residual, a dropped SINR term, a wrong sign in the integral) all fail to compile. Four formula mutants of check.py are rejected. mutation_test.py also fails, as it should, against a checker that always prints PASS. Lean proves what lean/faithfulness.md says.

**(f) Practical meaning.** In this approximate model low-outage violations are always tiny. In the strong-first-hop limit, with outage level p at q=1, the largest gap I found is 1.3e-7 at p=1%, 2.9e-5 at 10%, 2.2e-3 at 50% and 4.4e-2 at 90%. EXTENSION.md proves a bound that explains this. So the conjecture is false but nearly true where relays operate, *within this approximation*. [A sentence about a numerical comparison with a finite-block model is left out here. Nobody has compared that model with the paper's equation (9), so it supports no claim.]

## Optional remarks

1. **Simpler witness with unit mean gains.** D=B=1, T=2, C=10⁴, a=b=1 gives outage 0.8912, 0.9086, 0.8714 at q=0.2, 0.5, 0.95. As C→∞ with D=B the outage is symmetric in q↔1−q, and q=1/2 is worse than either end once (1+2T)e^{−T}<1, i.e. T>1.2564. That one-line argument is easier to read than either table row.
2. **Credit.** That limit is two-antenna MISO outage, where it is known that splitting power can be worse than using one antenna. PRIOR_WORK.md cites Abbe, Huang and Telatar but only calls it "relevant". Suggested addition: "In the limit of a strong first hop with equal mean gains, failure at high outage already follows from the known behaviour of two-antenna MISO outage." I state this from memory and did not check the reference. [Checked since against Abbe, Huang and Telatar, p. 5. See PRIOR_WORK.md.]
3. "Two independent implementations" are both the author's. "Two separate implementations" is more accurate.
4. The Lean non-quasiconvexity theorems cover the first row. For the second, Lean proves the three-point inequality from the integral, and the link to the SINR event is on paper. faithfulness.md says so, and RESULT.md could too.
5. A better low-outage row is available: C=10⁴, D=100, T=1, B=0.9995·(10⁴+1)/(10⁴−1), shares 449/500, 237/250, 99999/100000. The gap is at least 9.7e-8 by exact rational enclosure, over 1000 times the present one.

## Not checked

- The paper itself, its figures and any erratum (see (a)).
- PRIOR_WORK.md: none of the searches were repeated and no cited work was opened.
- [Whether the finite-block model mentioned under (f) is the paper's (9).]
- Whether any published bisection run or figure is affected.

Programs: `witnesses.py`, `theorem_tests.py`, `extension_tests.py`, `extension_more.py`, `criterion.py`. [Two programs for the finite-block model are left out.] No author file was changed (hashes compared before and after).

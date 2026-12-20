# Research log

Times in UTC on 2026-12-20 (evening of Dec 19 in Denver at start).

## 05:58–06:00

Read the arXiv source, especially §§II, VII, then the printed paper, pp. 23–25 and 36–37, streamed through pdftotext when the journal PDF failed in web preview. Equation (47) is a journal addition. The preprint's (7.1) is a different conjecture. The local copy contains the shortlist and audit but lacks the referenced large.py and results. No use of those numbers as evidence.

Plan from scratch after reading the scout lead. Center the Gaussian moment integral for involutions at sqrt(N), avoiding a moving saddle. Try junction odds 1/N to simplify the lower expectation. For the upper bound sum binomial coefficients times squared involutions directly. Preliminary algebra gives a log involution term -7/48 and suggests a final coefficient 17/24. Need uniform remainders, independent computations, Lean feasibility, and fresh source checks.

## 06:02

Shift x = sqrt(n)+y in the positive Gaussian moment. Normalized moments at mean 1/2 and variance 1/2 give integral coefficients 7/24, -119/1152, -7933/414720. Log coefficients 7/24, -7/48, 37/1920. Odds 1/N leave a linear term of order N^(-1/2) in each normalized log, too large for the variance gap. Use r=t exp(-t/2), t=N^(-1/2), with odds r². Log weight k²t²/4 + (7k/48-k²/8)t³ cancels that term. Both comparison bounds now agree through t³ after multiplying entropy by N². Tail fix by elementary induction sqrt(m) ≤ I_m/I_{m-1} ≤ 1+sqrt(m-1) giving P(k)g(k)^2 ≤ 1/k!. Current prediction through one extra order is 17/24, then -803/960. Plan a separate upper series computation using the involution recurrence to solve for log coefficients and Poisson averaging, independent of the lower calculation.

## 06:05

Exact rational generator and separately written checker pass. Checker solves triangular recurrence for log(I) after the leading terms and evaluates the unnormalized norm upper sum by Poisson factorial moments. It also checks the integral by Gaussian pairing and interpolation. All 33 single field-entry changes plus a coordinated wrong-answer mutation and omission rejected. Lean runner works with the FC toolchain and Mathlib. Simpler boundary device for proof and Lean: pair corresponding outer corners in two copies, retaining degree N at every block and squeezing counts between the squares of forced-empty and free counts.

## 06:07

Paper proof drafted. Two-copy closure removes all boundary exceptions. Truncating at floor(log N) with separate P(k) and P(k) exp(2h(k)) bounds gives O(t^4) in both comparisons, t=1/sqrt(N). The Gaussian proof covers the higher formal precision needed by the alternate recurrence check. Best result now a proof of the expansion through N^(-7/2) with O(N^(-4)) error. Moving on to a Lean proof of the core inequalities and asymptotic assembly.

## 06:11

Lean comparisons proved for every finite regular loopless list of pairs and all positive weights, with the two-point square inequality and conditioning carried out recursively. The ratio induction and factorial bound now check for all m and k. First Lean conversion tactic was brittle about typeclass equality, replaced with explicit polynomial inequality. Working on normalizing the junction partition sum and passing to infinite stage.

## 06:15

Lean has verified raw-to-normalized partition identity, existence and entropy squeeze from explicit model hypotheses (restriction counts and pair list properties proved on paper). Binomial masses, factorial bounds for both weights, quadratic expectation and a global exp error inequality compile too. Plan to avoid cutoff inside Lean by replacing the local analytic remainder by an equivalent sufficient bound with 16^k growth for all k. Gaussian asymptotics and graph construction remain paper components.

## 06:18

Lean checks the global exponential gap, expectation bounds and odds/mean limits. To minimize analytic hypotheses, use 2 log I_n = main(n) + error(n)/n with error → 0, and m=n-k. The log(1-k/n) degree-two remainder multiplied by n*m is at most k³/n for m>0. The square root residual after scaling is bounded by k²/sqrt(n). A polynomial majorant and convergence at each k should then suffice. This would leave only the scalar Gaussian asymptotic plus graph facts outside the formal proof of the requested limit.

## 06:20

Simplified the uniform argument further. The ratio estimate 2 log R_m = log m + 1/sqrt(m) - 1/(2m) + O(m^(-3/2)) follows by taking adjacent differences in (5). Telescoping the corresponding log g increments avoids m=0 entirely. Elementary Lean change bounds pass. Using cap 64^k/k! to absorb squared geometric growth, with all checks exact.

## 06:23

Lean verdict now succeeds with only propext, Classical.choice and Quot.sound. Exact scope: given the fixed-dimension graph count and closure facts in Model and the scalar O(n^(-3/2)) error after the 1/n term of 2 log I_n, the thermodynamic comparison, all junction estimates, residual for arbitrary last coefficient and printed ratio are verified. The scalar estimate is weaker than paper (5), with its constant enlarged for finitely many small n. Extra N^(-7/2) term proved separately in the paper and checked by exact rationals. Next verify the fresh build and journal transcription and repeat prior-work audit independently.

## 06:28

All modules passed in build order. New audit: arXiv v1 only, DOI confirmed by second journal mirror. OpenAlex reverse filter rate-limited, recovered five citing records via Semantic Scholar and verified all five OpenAlex reference lists. None looks relevant beyond the 2D generalization. Searched OEIS entries, MathOverflow, claims sites, problem maps, public pull pages, and streaming repository texts. The first tar reader counted paths but skipped bodies due to an invalid assumption about TarInfo, so discarded that run and repeated with extractfile on the tar stream. Checked armchair hit on Hamiltonicity, checking remaining hits. No pre-existing solution found so far.

## 06:30

Left to Solve PR #157838 concerns rotated gaskets. The very large open-math-agents full streaming archive request hit curl timeout. No claim of complete coverage. Public pull search and Left to Solve sitemaps were separate. Independent published corroboration for the three Gaussian coefficients found via OEIS in Ekhad–Kauers–Zeilberger arXiv:2410.16334, p. 1. Lean mapping written. Preparing a standalone exposition of the alternative bound checked by Lean.

## 06:32

Added a stand-alone direct interval computation at N=4096, with no fitted inputs. Decimal proposal generated using inverse recurrence, verified independently via integer sums over transpositions and fixed-point interval logs. Rational r=127/8192 is permitted by (4) and simplifies the finite arithmetic. Residual strictly between 340937 and 341355 millionths. All five interval fields mutated separately and rejected. Sections 6 and 7 now give the proof behind the alternate Lean estimate and the enclosure, respectively. Added test for a single full rerun. Retrying the statements and physics text search via a more selective tar stream.

## 06:35

Finished fresh local build and ./test. All 36 rational entries (now including the stage-one split), the two additional invalid series certificates and five interval mutations were rejected. Both regenerated certificates match. Lean endpoint reports clean. A wildcard forced cleanup was blocked by the command runner and replaced by explicit deletion of the seven generated module outputs. The selective open-math-agents retry completed for Lean statement and physics problem patterns. PRIOR.md records search and sampling limitations. Verdict DONE with coefficient 17/24, residual 17/48, and the next coefficient -803/960. The stage-one expression has coefficient 5/24. No further evidenced conjectures.

# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`EXTENSION.md` is now [refinements.md](../refinements.md), and the checkers are in `checks/`. Passages in square brackets shorten the original.*

Every theorem in proof.md survives. Conjecture 1 is proved as the authors stated it. The fixes are one false-as-worded scope statement (F1) and one missing credit (F2). F3 is optional.

## Source check (author copy of the 2018 paper, read directly)

* **Conjecture 1 is quoted faithfully.** The source says: any NH-OLS with G groups of N servers, k = G, fresh arrivals to each group Poisson at N Erlangs, B/B^IESA bounded by sqrt(2). Load is per group. The ratio is true over estimate. Partial availability and non-Poisson input are outside the conjecture, so nothing is dropped.
* **Recursion and terminal index are right.** (19), (21), (22) are as quoted. The terminal load is A_{k-1} = A_{G-1}, evaluated before another update.
* **IESA itself was checked, without leaning on Proposition 3.** I coded the definition (1), (6)–(10) for general k. At k = G it agrees with (19), (21), (22) for G ≤ 12, N in {1,2,3,7} and five loads.
* **Pooling was checked.** I solved the Markov chain with random routing. At k = G its loss equals E(GN, Gλ) for four cases. At (G,N,k) = (3,2,2) it does not (0.3005 against 0.2649), so the exclusion of k < G is real and correctly stated.

## Proof check, by section

| Section | Verdict |
|---|---|
| 2, (1)–(3) | Correct. The Jacobian is s/t + hs. The lower bound uses (1+ht/3)^3 ≥ 1+ht. |
| 3, (4)–(6) | Correct. Log-concavity flow, factorial-moment recursion, variance monotonicity and the 98/100 contradiction all rederived. |
| 4, (7) | Correct. The displayed claim reduces exactly to t² ≥ 2. Both cases cover all h in (0,1] and all g ≥ 2, with no exceptional pair. |
| 5, (8) | Correct. Constants are absolute, so the limit is uniform in N and both iterated limits follow. Domination by (1+t)exp(-t) is valid for h ≤ 1. |
| 6–7, (10)–(12) | Correct. The step from 25 to infinity is analytic for every N, including N = 1. |
| 8, certificate | Correct. See below. |
| 9 | Correct. All decimal constants re-derived. The slope of p at h = 0.001 is about -0.2231, against the required -0.219. |
| 10–11, (13)–(15) | Correct. The tightest steps are .8692 > .865, .2407 > .24 and .0673 > .0655. All go the right way. |
| 12, (16) | Correct for N ≥ 2, which is how it is written. Polynomial identity re-derived symbolically. See F1. |
| 13–14 | Correct. Derivatives, two-sided bounds on the estimate and Stirling bounds hold. |
| 15, (17) | Correct. (17) confirmed symbolically. The crossing argument is complete, including contact at d = sqrt(N). |

## Certificate

* The rerun on a scratch copy is byte-identical to certificate.txt (12 s).
* **The infinite range is covered.** Singletons cover 1–399. Closed bands join up through 10^6 with no gap. The last band is h in [0, 1/1000], which contains every N ≥ 10^6. Group counts above 25 are handled by §7, not by computation. The one comparison the last band cannot make, R_2 > L, is §9.
* **Rounding is outward.** I read each division and root. I also compared `idle` and `Z` with 40-digit values at 1500 random inputs, and whole bands (including the last one, at N = 10^6 and 3·10^6) with true ratios at interior sizes. No violation.
* `crosscheck.py` reproduces its 792 triples. It imports `band` only for the containment test.

## Independent numerics (my own code, in audit-opus/code)

* **Critical load.** N = 1–40 and eleven larger sizes to 10^7, G up to 3000 for N ≤ 100, 300 for N ≤ 10^4, and 60 or 30 above that, plus G = 10^6 at N = 1 and 3. No violation of the upper bound, the lower bound, the sign pattern, strict monotonicity, or (4), (6), (7), (12). L = 0.993507174343472729.
* **Overload.** 14,260 triples at 60 digits, loads from 1 to 1000. No violation of the upper bound, (14), (15) or (16).
* **Underload.** The sign of log(γ/β) changes 0 times for N ≤ 4 and exactly once for each tested N ≥ 5 (5–15, 20, 40, 100, 300). Thresholds: ρ_5 = 0.0602699128, ρ_6 = 0.1298312137, ρ_20 = 0.4983232288, ρ_100 = 0.7709159889. For N = 5, 6, 8, 20 the ratio falls below and at the threshold and blows up above it. At the threshold it decays like 1/sqrt(G), as §14 predicts.
* **Open patterns.** Both are labelled open and both hold on all my overload data (N ≥ 2, loads 1 to 1000, G ≤ 40 for N ≤ 30 and G ≤ 15 above). EXTENSION.md proves them for large load at each fixed G, apart from the monotonicity half of pattern 1.

## Required fixes

**F1. The best overload constant "over both sizes" is stated without its restriction N ≥ 2, and is false without it.** At ρ = 2, R_{1,8} = 1.001232, while every N ≥ 2 stays below 1.00122 (checked for NG ≤ 820, and bounded by 1 + 1/(NG) beyond). So the §12 formula C(ρ) is not an upper bound once single-server groups are allowed. RESULT.md and CONJECTURES.md do not mention the restriction. The clean repair is to let the maximum run over N ≥ 1. The same proof works, because (16) holds for N = 1 and the witness (2,3) stays in the set.

[Replacement text, now in proof.md §12: the maximum runs over $`N\ge1`$, with a sentence on the restriction to $`N\ge2`$ and the example at $`\rho=2`$. In Theorem 3 of proof.md, $`N\ge2`$ became $`N\ge1`$; the necessity proof at N = 2 still applies.]

**F2. Credit for the single-server case.** Wong, Moran, Zalesky, Rosberg and Zukerman (https://www.ee.cityu.edu.hk/~ewong/papers/44.pdf) already have, for N = 1: ratio at least 1 at every load (their Theorem 1), equality at G = 1, 2, the factor sqrt(2), and P_OPCA = (2G)^{-1/2}(1+o(1)) at critical load (their (50)). With the classical E(G,G) ~ (2/(πG))^{1/2}, that last fact gives the limit 2/sqrt(π) for N = 1 at once. The authors do not state the constant, but it should not be presented as wholly new there.

[Replacement text for proof.md §1 and RESULT.md, crediting the single-server case to Wong and others. The published text goes further: Chan's thesis of 2016, which the referee did not consult, states the limit $`2/\sqrt\pi`$ for N = 1 and conjectures the bound. See [PRIOR_WORK.md](../PRIOR_WORK.md).]

"New here" means only that neither paper contains it. I did not run a literature search.

**F3 (optional). Open-pattern evidence.** In CONJECTURES.md, add: "For $`N=1`$, $`G=2`$ the ratio is 1 at every load (Wong et al.), which is why $`N\ge2`$ is assumed."

## Not checked

* No new literature search. PRIOR.md's search claims were not repeated.
* Corollaries 2–3 of the source and the polynomial proof in Wong et al. were read, not re-proved.
* Interval bands were compared with true values on a sample of bands, not all 1199.
* The finite maxima of §§12, 14 were not evaluated to their full cutoffs.
* Partial availability, heterogeneous groups and non-Poisson input are not claimed and were not studied.
* No Lean.

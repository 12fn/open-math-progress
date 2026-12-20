# Adversarial audit: misère 0.76, partial quotient at heap cap 12

**Verdict: SOUND.**

The central claim holds up under every attack I tried. The claim is that H1 + mH7 + kH12 is P exactly when k ≤ m, so the cap-12 partial quotient has order ℵ₀. The full outcome rule L agrees with a from-scratch brute force on all 195,962,937 positions of weight ≤ 100. It also passes the local P-set conditions on actual heap vectors with multiplicities up to 999. My own computation reproduces the published cap-11 order of 34. The issues I found are presentation-level only.

## What I did (all code in this folder, written from the octal code, not from the sweep's code)

1. **Rules from the octal code.** In 0.76, d1 = 7 = bits {0,1,2}: removing 1 token may leave 0, 1 or 2 heaps. d2 = 6 = bits {1,2}: removing 2 tokens must leave 1 or 2 heaps, so a whole H2 can't be removed. Misère: a player with no move wins. This matches proof.md "The game and a candidate predicate", Lean `Legal`, and `check_small.cpp`. The move set has 42 + 35 = 77 triples, which matches the claim.
2. **Brute-force DP (`dp.cpp`).** I ran a full misère recursion over every multiset of heaps ≤ 12 with total weight ≤ 100: 195,962,937 positions, 24,730,519 of them P. The proof.md rule L, transcribed independently from the table and not from Lean's `loses`, matched **every** position: 0 mismatches. Output is in `run12_100.txt`.
3. **Staircase and distinguishing pairs, by brute force.** P(H1+mH7+kH12) = [k ≤ m] for every (m,k) in 1..8 with weight ≤ 100. That is 41 cases, all correct. They include the separating pairs H1+mH7 vs H1+(m+1)H7 under the test (m+1)H12 for m = 1,2,3,4 (N vs P each time), plus (1,3), (2,4) and others. They also include the extra pair 3H7 vs 5H7 under H1+4H12.
4. **Unbounded local check of L (`local.cpp`).** I checked the two conditions that make L the misère P-set by induction on tokens, using real 0.76 moves on actual heap vectors:
   - L(0) is false.
   - If L(x), then no option is in L.
   - If x ≠ 0 and not L(x), then some option is in L.

   Coverage was the exhaustive box {0..3}^12 (16.8M positions), 20M random vectors with multiplicities up to 999, and 1.56M thin-slice vectors (e, j ≤ 29, i ≤ 7). There were 0 violations. Together with the token induction, this independently corroborates the Lean `outcome` theorem far outside the DP's weight range.
5. **Cap-11 order 34 (`run11_90.txt`).** A cap-11 DP to weight 90 (54.7M positions) gave **exactly 34** distinct outcome rows. Rows were all 133,782 positions of weight ≤ 40; tests were 5,527 positions of weight ≤ 50, covering all of weight ≤ 20 plus 3,000 random ones. This is a lower bound that matches Plambeck–Siegel's published 34. The proof's cap-≤11 finiteness argument holds: with j = 0, L depends only on parities and min(·,2) truncations. At cap 12 the same row experiment gives 57, consistent with the sweep's 57 for its set S.
6. **Lean replay.** `lean/run.sh` against FC's Lean 4.33.1/Mathlib: exit 0, and all five theorems report only `propext, Classical.choice, Quot.sound` (`lean_replay.txt`). There is no `sorry`, `native_decide` or extra axiom. I read the definitions:
   - `Legal`, `Move` (arbitrary rest r), `P` (needs a move and no move to P) and `indist` (all contexts in Pos = Fin 12 → ℕ) faithfully encode the game and Plambeck–Siegel's Q_12.
   - `staircase` and `distinct` give injectivity of ℕ → Q12, so the order is ℵ₀.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md, "Finite reduction" | Minor (expository) | The box-reduction argument that makes the 77,760-vector check a proof is dense and partly hand-waved. Examples are "this protects all tests for 0 and 1 in the pair after the change" and the (e,j) min/gap rebuild. I didn't find an error, and the theorem doesn't depend on it: Lean proves the two properties on unbounded counts, and my unbounded random and box checks agree. A reader relying on the paper alone would want this paragraph expanded. |
| 2 | RESULT.md / proof.md, the 56 vs 57 discussion | Minor (presentation) | Headline numbers like "56 classes" are artifacts of the arbitrary set S (≤ 5 heaps, weight ≤ 38). They're correctly qualified, but the shortlist's "≥ 56" target is trivially subsumed by ℵ₀ and shouldn't be cited as a separate result. |
| 3 | RESULT.md "Trust level" | Minor | "Kernel-checked main theorem" is accurate. The cap-11 finiteness, the "all higher caps / full game" corollary and the finite-S counts are paper and computational arguments outside Lean. The text says so, but a summary could overstate it. The higher-cap corollary is trivially correct: contexts at cap 12 stay available, and outcomes of cap-12 sums don't depend on the cap. |
| 4 | Novelty | Note | Plambeck–Siegel (Appendix A.3) already conjectured that cap 11 is the last finite partial quotient for 0.76, so this proves a stated suspicion. The order 34 is theirs. I couldn't check the literature (no network); priority is unverified. |

## Bottom line

The rule, the staircase family, the ℵ₀ order and the cap-11 cutoff are all correct. I reproduced the order 34 independently. The Lean formalization is faithful and replays cleanly.

Files: `dp.cpp`, `local.cpp`, `run12_100.txt`, `run11_90.txt`, `lean_replay.txt`. Compiled binaries were deleted.

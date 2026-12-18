# oeis-a087665.R3.H2: OEIS A087665: hypothesis H2 of reduction R3 (eventual bound on the error terms)

**Status: dead end.** Reduced to a deterministic 2-adic itinerary (the step map depends only on a_k mod 64; N_k = 33 iff a_k = 11 mod 64). Runs of N = 33 are proved finite, but excluding infinitely many re-entries is as hard as the parent conjecture.

## Source

- Left to Solve step: [`oeis-a087665.R3.H2`](https://lefttosolve.com/p/oeis-a087665.R3.H2), hypothesis H2 of reduction `oeis-a087665.R3` of [`oeis-a087665`](https://lefttosolve.com/p/oeis-a087665).
- Underlying problem: <https://oeis.org/A087665>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/261947 (by Ethant35), Lean module `OMAReductions.R_oeis_a087665_R3`.
- Statement to prove (as listed on the site, 2026-12-12):

```lean
∀ x : ℝ, 64 ≤ x → ∀ a : ℕ → ℕ,
  (∀ k, (a k % 16 = 9 ∨ a k % 16 = 11) ∧
    (a k : ℝ) ^ 2 - 64 * x ^ (2 ^ (k + 1)) ∈ Icc (8 : ℝ) 34) →
  ∃ l : ℕ, ∀ k ≥ l, (a k : ℝ) ^ 2 - 64 * x ^ (2 ^ (k + 1)) ≤ 32
```

## What was found

Equivalent to half of the parent conjecture.

Analysis. Put e_k = a_k^2 - 64 x^(2^(k+1)) in [8,34]. Then (8 a_{k+1})^2 - (a_k^2 - e_k)^2 = 64 e_{k+1}, so e_k = N_k + delta_k with N_k = a_k^2 - 8 a_{k+1} an integer and 0 < delta_k ~ 32 e_{k+1}/a_k^2 -> 0. Since a_k is odd, N_k = 1 mod 8, so N_k in {9,17,25,33} for large k, and e_k > 32 iff N_k = 33.

Mod 128 computation: the step is deterministic in a_k mod 64. a = 9 (mod 64): N = 9, next = 9 (mod 16). a = 25: N = 25, next = 11 (mod 16). a = 11: N = 33, next = 11 (mod 16). a = 27: N = 17, next = 9 (mod 16). a = 41, 57, 43, 59 (mod 64): no admissible N (orbit dies).

So H2 says: an integer orbit a_{k+1} = (a_k^2 - N(a_k mod 64))/8 that survives forever hits a_k = 11 (mod 64) only finitely often. Runs of N = 33 are finite (with u = a - 11, v_2(u') = v_2(u) - 2, so a constant run forces a = 11, contradicting growth), but nothing prevents re-entry: the surviving 2-adic starts form a full 2-shift Cantor set, and whether a natural number lies in it with infinitely many 11-states is the same kind of question as the parent conjecture (the reduction file itself says H1 and H2 together are equivalent to it). No short route.

## Verification

Paper argument only (hand calculations; no Lean, no code). Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `oeis-a087665` that avoids it.

## Files

- `README.md` (this file)

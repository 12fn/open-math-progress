# oeis-a309132.R2.H2: OEIS A309132: hypothesis H2 of reduction R2 (no squarefree composite with the two divisibility conditions)

**Status: dead end.** The forbidden n are exactly numbers that are both Carmichael (Korselt) and Giuga, so H2 is equivalent to the open Agoh–Giuga conjecture.

## Source

- Left to Solve step: [`oeis-a309132.R2.H2`](https://lefttosolve.com/p/oeis-a309132.R2.H2), hypothesis H2 of reduction `oeis-a309132.R2` of [`oeis-a309132`](https://lefttosolve.com/p/oeis-a309132).
- Underlying problem: <https://oeis.org/A309132>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/117137 (by perturbedmuffin), Lean module `OMAReductions.R_oeis_a309132_R2`.
- Statement to prove (as listed on the site, 2026-12-07):

```lean
∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)
```

## What was found

A squarefree composite n with (p-1) | (n-1) and p | (n/p - 1) for all primes p | n is exactly a number that is both a Carmichael number (Korselt) and a Giuga number; non-existence of such n is equivalent to the Agoh-Giuga conjecture, which is open.

## Verification

Paper argument only (hand calculations; no Lean, no code). Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `oeis-a309132` that avoids it.

## Files

- `README.md` (this file)

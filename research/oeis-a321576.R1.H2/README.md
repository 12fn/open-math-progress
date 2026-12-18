# oeis-a321576.R1.H2: OEIS A321576: hypothesis H2 of reduction R1 (inconsistency of the Mersenne-divisor hypotheses)

**Status: dead end.** The conclusion contradicts hypothesis 2, so H2 means the hypotheses are inconsistent. For n = p*r with both 2^p-1, 2^r-1 Mersenne primes this needs that r | 2^(p-1)-1 and p | 2^(r-1)-1 never happen together; nothing known excludes it (hand check of exponents up to 521 finds no such pair).

## Source

- Left to Solve step: [`oeis-a321576.R1.H2`](https://lefttosolve.com/p/oeis-a321576.R1.H2), hypothesis H2 of reduction `oeis-a321576.R1` of [`oeis-a321576`](https://lefttosolve.com/p/oeis-a321576).
- Underlying problem: <https://oeis.org/A321576>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/68359 (by Value-DD), Lean module `OMAReductions.R_oeis_a321576_R1`.
- Statement to prove (as listed on the site, 2026-11-30):

```lean
∀ n : ℕ, 1 < n → ¬ Nat.Prime n → ¬ IsPrimePow n →
    (∀ a : ℕ, a ∣ n → 1 < a → n ∣ 2 ^ a - 2) →
    (∀ a : ℕ, a ∣ n → 1 < a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a - 1 → q ≡ 1 [MOD n]) →
    ∃ d : ℕ, d ∣ 2 ^ n - 1 ∧ ¬ (d ≡ 1 [MOD n])
```

## What was found

The conclusion contradicts hypothesis 2 at a = n (every divisor of 2^n-1 is a product of primes = 1 mod n), so one must show the hypotheses are inconsistent. For n = p*r this needs: no primes p<r with all prime factors of 2^p-1 = 1 mod r and all prime factors of 2^r-1 = 1 mod p. When 2^p-1 and 2^r-1 are both Mersenne primes this is r | 2^(p-1)-1 and p | 2^(r-1)-1, which no known result excludes (hand check of exponents up to 521 finds no such pair, so no counterexample either).

## Verification

Paper argument; a small hand check (no code kept). Not a proof. Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `oeis-a321576` that avoids it.

## Files

- `README.md` (this file)

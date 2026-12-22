# oeis-a401168.R1.H2: OEIS A401168: hypothesis H2 of reduction R1 (lower bound for the members of a set defined by x(n)^k)

**Status: dead end.** Equivalent to frac(L(2n+1)^2/2) > ~L/(24n(n+1)) for every n, with L = log(2+sqrt 3): an effective irrationality-measure statement far beyond known results.

## Source

- Left to Solve step: [`oeis-a401168.R1.H2`](https://lefttosolve.com/p/oeis-a401168.R1.H2), hypothesis H2 of reduction `oeis-a401168.R1` of [`oeis-a401168`](https://lefttosolve.com/p/oeis-a401168).
- Underlying problem: <https://oeis.org/A401168>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/103432 (by Ciphore), Lean module `OMAReductions.R_oeis_a401168_R1`.
- Statement to prove (as listed on the site, 2026-12-07):

```lean
∀ n : ℕ, 0 < n → ∀ m ∈ {k : ℕ | 2 * x n ^ k / (1 + x n ^ (2 * k)) < 1 / 2}, (⌊Real.log (2 + Real.sqrt 3) * (2 * (n : ℝ) ^ 2 + 2 * n + 1 / 2)⌋₊ + 1) ≤ m
```

## What was found

Equivalent to a Diophantine-approximation statement about log(2+sqrt 3) that is only verified numerically.

With u = 2n(n+1), L = log(2+sqrt 3): k is in the set iff x^k < 2 - sqrt 3 iff k > L / log(1+1/u), and 1/log(1+1/u) = u + 1/2 - 1/(12u) + O(u^-2).

H2 holds iff no integer lies in ( L/log(1+1/u), L(u+1/2) ], an interval of length about L/(12u) ending at L(2n+1)^2/2.

So H2 says the fractional part of L(2n+1)^2/2 exceeds about L/(24 n(n+1)) for every n >= 1: an effective irrationality-type bound |L - 2m/(2n+1)^2| >> (2n+1)^-4 for all n, far beyond known irrationality measures for logarithms of algebraic numbers. (H1, membership, is the routine half.)

## Verification

Paper argument only (hand calculations; no Lean, no code). Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## Earlier work

Malcolm McBratney, [*OEIS A401168: the conjectured floor formula checked for n < 2^999997, and the missing step for a full proof*](https://doi.org/10.5281/zenodo.25107935) (11 December 2026, made with AI tools), came before this note and goes much further. It reports a computer check of the floor formula for all n < 2^999997, and explains why a full proof seems out of reach, also through continued fractions of log(2+sqrt 3)/2. It does not prove the conjecture. We have read only its description.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `oeis-a401168` that avoids it.

## Files

- `README.md` (this file)

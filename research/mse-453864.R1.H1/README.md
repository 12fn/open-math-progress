# mse-453864.R1.H1: Math.SE 453864: hypothesis H1 of reduction R1 (sign of a Lucas number mod p from 2p = x^2 + 5y^2)

**Status: dead end.** A quartic/octic reciprocity statement with no short route. Numerically confirmed for all primes p < 20000 in the class (576 cases, 0 failures; check.py).

## Source

- Left to Solve step: [`mse-453864.R1.H1`](https://lefttosolve.com/p/mse-453864.R1.H1), hypothesis H1 of reduction `mse-453864.R1` of [`mse-453864`](https://lefttosolve.com/p/mse-453864).
- Underlying problem: <https://math.stackexchange.com/questions/453864>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/136131 (by TunaTuskW), Lean module `OMAReductions.R_mse_453864_R1`.
- Statement to prove (as listed on the site, 2026-12-02):

```lean
∀ (p : ℕ), p.Prime → (p % 20 = 3 ∨ p % 20 = 7) → p % 8 = 3 →
    ∀ (x y : ℤ), 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      (IsSquare ((lucas ((p + 1) / 4) : ℤ) : ZMod p) ↔
        (y ≡ ((p : ℤ) - 1) / 2 [ZMOD 8] ∨ y ≡ -(((p : ℤ) - 1) / 2) [ZMOD 8]))
```

## What was found

Determining the sign of L_{(p+1)/4} = +-sqrt(-2) mod p from y mod 8 in 2p = x^2+5y^2 is a quartic/octic reciprocity statement (class field theory of Q(sqrt 5, sqrt -2, ...)); no short route.

Numerical check (check.py): the equivalence holds for all primes p < 20000 with p = 3 (mod 8), p = 3,7 (mod 20) and every representation (576 cases, 0 failures), so no counterexample.

Easy part already in the reduction: with k=(p+1)/4 odd, L_k^2 = L_{2k} - 2 = -2 (mod p).

## Verification

Paper argument for the obstruction; numerical check (`check.py`) only, not a proof. Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `mse-453864` that avoids it.

## Files

- `README.md` (this file)
- `check.py`: the numerical check (`python3 check.py`, pure Python 3; prints `cases failures`)

# mo-191889.R2.H2: MathOverflow 191889: hypothesis H2 of reduction R2 (no coprime x^4 + y^4 = d^3 m^2 below the Elkies number)

**Status: dead end.** All the congruence side conditions are satisfiable, so no structural obstruction; what remains is a search over ~1e18 pairs, outside kernel range without native_decide.

## Source

- Left to Solve step: [`mo-191889.R2.H2`](https://lefttosolve.com/p/mo-191889.R2.H2), hypothesis H2 of reduction `mo-191889.R2` of [`mo-191889`](https://lefttosolve.com/p/mo-191889).
- Underlying problem: <https://mathoverflow.net/questions/191889>
- Reduction (not ours): https://github.com/lefttosolve2/open-math-agents/pull/250675 (by bigdegenenergy), Lean module `OMAReductions.R_mo_191889_R2`.
- Statement to prove (as listed on the site, 2026-12-11):

```lean
∀ d m x y : ℕ, 17 ≤ d → d ≤ 1456256357804 → Squarefree d → d % 16 = 1 →
    0 < m → m ≤ 25071676161582496 →
    (∀ p : ℕ, p.Prime → p ∣ d → p % 8 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1) →
    ((d ^ 3 * m ^ 2) % 5 = 1 ∨ (d ^ 3 * m ^ 2) % 5 = 2) →
    10 ^ 7 ≤ d ^ 3 * m ^ 2 →
    d ^ 3 * m ^ 2 < 3088257489493360278725196965477359217 →
    0 < x → x < y → x ≤ 1114733048 → y ≤ 1325648472 →
    x % 2 ≠ y % 2 → x.Coprime y →
    x ^ 4 + y ^ 4 ≠ d ^ 3 * m ^ 2
```

## What was found

The step is the bounded search itself (no coprime x<y of opposite parity with x^4+y^4 = d^3 m^2 below the Elkies number, x,y up to ~1.3e9).

No structural obstruction: the congruence side conditions (d = 1 mod 16, prime factors = 1 mod 8, value mod 5) are all satisfiable, so the content is a search over ~1e18 pairs, far outside kernel-checkable range without native_decide.

## Verification

Paper argument only (hand calculations; no Lean, no code). Nothing here was filed or kernel-checked. The analysis is one agent's reasoning from a single automated pass over Left to Solve steps (December 2026) and has not been reviewed; treat it as a map of the obstruction, not as a theorem.

## What would unblock it

A proof of the obstruction named above, or a different reduction of `mo-191889` that avoids it.

## Files

- `README.md` (this file)

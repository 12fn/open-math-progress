# The Lean proof

[CopulaMixtures.lean](CopulaMixtures.lean) proves in Lean 4 with Mathlib one part of the paper: the inequality of Theorem 6 for Archimedean copulas, and that the EFGM copulas with θ < −3/4 are not uniform limits of finite mixtures of Archimedean copulas.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

These definitions are in Section 1 of the file. Whoever wants to know what is proved has to read only them.

| Definition | Meaning |
|---|---|
| `IsGenerator ψ φ` | `ψ` is convex and continuous on [0, ∞), `ψ 0 = 1`, and `ψ` tends to 0; `φ ≥ 0` and `ψ (φ u) = u` for 0 < u ≤ 1. So `φ` is a generator, which may be infinite at 0 |
| `IsArchimedean C` | For some such `ψ`, `φ`: `C u v = ψ (φ u + φ v)` on the unit square, and 0 if `u = 0` or `v = 0` |
| `efgm θ` | The function uv + θuv(1 − u)(1 − v) |
| `J C h` | The integral of C(u, 1 − h) over u from 0 to 1 |
| `Lam h C` | J(2h) − 2J(h) + 1/2 + (1 + h)(C(1 − h, 1 − h) − 1 + 2h) − h²/2 |

## The theorems

| Theorem | Statement |
|---|---|
| `lam_nonneg` | `0 ≤ Lam h C` for every Archimedean `C` and 0 < h < 1/2 |
| `lam_efgm` | The formula for `Lam h (efgm θ)` in Corollary 8 |
| `efgm_far` | For θ < −3/4 there is an ε > 0 such that every finite mixture of Archimedean copulas differs from `efgm θ` by at least ε at some point of the unit square |
| `isArchimedean_prod` | The product copula uv is Archimedean. This is a test of the definition |

The proof follows the paper. The integrals are taken over u and changed to the variable t only once, on a bounded interval (`X_lower`).

## Not in the file

- **The step from Archimedean copulas to all associative copulas.** The paper has it as Lemma 7 (the Archimedean copulas are dense, a result of E. P. Klement, R. Mesiar and E. Pap), and it uses that associative copulas are ordinal sums. With it, `efgm_far` gives Corollary 8 as printed.
- The value h = 1/2 in Theorem 6. It follows by continuity.
- Everything else: the ordinal sums of W and the table, EFGM for θ ≥ −1/7, and Question 2.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.

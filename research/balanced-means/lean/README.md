# The Lean proof

[BalancedMeans.lean](BalancedMeans.lean) proves in Lean 4 with Mathlib that there is a continuous, symmetric, strict mean on the real line that solves Aumann's equation and is not quasi-arithmetic. It also has a continuously differentiable example, the homogeneous form, and the theorem that twice continuously differentiable examples do not exist.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the statements of the four theorems below and three short definitions at the beginning of the file. Everything else in the statements is from Mathlib.

| In Lean | Meaning |
|---|---|
| `IsQuasiArithmetic M` | There is a continuous injective function f on the real line with f(M(x, y)) = (f(x) + f(y))/2 for all x, y |
| `Balanced M` | M(M(x, z), M(z, y)) = z with z = M(x, y), for all x, y |
| `IsStrictMean M` | M(x, x) = x, and min(x, y) < M(x, y) < max(x, y) for x ≠ y |

A continuous injective function on the real line is strictly monotone, so the first definition is the usual one.

## The theorems

| Theorem | Statement |
|---|---|
| `exists_balanced_not_quasiArithmetic` | There is a continuous, symmetric, strict, balanced mean on the real line that is not quasi-arithmetic (Theorem 1 of the page) |
| `exists_homogeneous_not_cross` | On the positive numbers there is a symmetric, homogeneous, increasing, continuous mean that is stable and not a cross mean (Problem 1 of Raïssouli). "Increasing" means: never decreasing |
| `exists_contDiff_balanced_not_quasiArithmetic` | There is a continuously differentiable, symmetric, strict, balanced mean that is strictly increasing in each variable and not quasi-arithmetic (Theorem 3) |
| `isQuasiArithmetic_of_contDiff_two` | A symmetric, strict, balanced mean on the real line that is twice continuously differentiable on the whole plane is quasi-arithmetic (Theorem 4 of the page asks for this only near the diagonal, and allows other open intervals) |

## How the proof goes

It follows [PROOF.md](../PROOF.md), with these differences.

* **The example with fractions** (`E`). The largest power of two comes from `Int.log 2`. Continuity follows from the bounds 0 ≤ g(b) − g(a) ≤ b − a (`g_mono_lip`).
* **The smooth example** (`S`). The derivatives of θ are bounded with K < 9.1 only. The derivative of the mean at the diagonal comes from |g′ − 1/2| ≤ 125/s (`ρ_near`).
* **Not quasi-arithmetic** (`S_not_quasiArithmetic`). Only one shift is used, by half a period, t = (log 2)/2. The page treats all shifts.
* **The smooth case** (`core`, `isQuasiArithmetic_of_contDiff_two`). As on the page. The function f is an integral of the exponential of an integral.

## Not in the file

The general form of Theorem 2, the Lipschitz condition and the missing second derivative in Theorem 3 (the second one follows from Theorem 4 in the form "not twice continuously differentiable"), Theorem 4 for other intervals and for means that are smooth only near the diagonal, and Section 6 of the proofs.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.

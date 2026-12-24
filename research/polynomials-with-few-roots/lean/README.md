# The Lean proof

[FewRoots.lean](FewRoots.lean) proves in Lean 4 with Mathlib **Conjecture 1 of S. V. Konyagin and V. F. Lev** for every complex polynomial, and that the bound is reached.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The theorems

```lean
theorem konyagin_lev (P : ℂ[X]) (hP : 0 < P.natDegree) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      √(‖P.coeff 0‖ * ‖P.leadingCoeff‖) * (2:ℝ) ^ ((P.natDegree : ℝ) / P.roots.toFinset.card) ≤ ‖P.eval z‖
```

`P.natDegree` is the degree n, `P.roots.toFinset.card` is the number r of distinct roots, `P.coeff 0` is a_0 and `P.leadingCoeff` is a_n. Everything in this statement is from Mathlib.

| Theorem | Statement |
|---|---|
| `konyagin_lev` | Conjecture 1, see above |
| `weighted` | For a finite set S of points on the unit circle and positive weights with sum 1, some z on the circle has ∏ ‖z − s‖^(W s) ≥ 2^(1/\|S\|) |
| `Cfg.mean` | The inequality of Theorem 2 on the page. `Cfg r a w` says that a_0 < a_1 < … < a_r = a_0 + 2π are angles and w_0, …, w_(r−1) positive weights with sum 1. `pot` is 2U on the circle, and m k is an upper bound of U on the arc number k, for example the maximum |
| `sharp` | (X^r − 1)^m has degree rm, exactly r distinct roots, first and last coefficient of absolute value 1, and is at most 2^(rm/r) on the unit circle |

## Where the proof differs from the page

* **No maximum on an arc is needed.** The lemma `arc` works with any upper bound of the potential. It compares it with the integral of the slope, first on compact pieces and then up to the ends.
* **The set on an arc where the slope is above t** is an interval on the page. The file only uses that for every set E in (a, b) the integral of s − a over E is at least |E|²/2 (`sq_le`).
* **The lemma about lengths** (`Cfg.length_up`, `Cfg.length_dn`) is proved as on the page, with the mean value property on smaller circles and dominated convergence.
* **The constant** is calculated: `int_cot` is the integral of 2s·cot(s/2) from 0 to π, which is 4π log 2. The page reads it off from the case r = 1.
* **The mean value 0** of the logarithm of the distance comes from Mathlib.

## Not in the file

The uniqueness in Theorems 1 and 2, Theorem 3, and Section 7 of the page. These are proved by hand on the page.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

FC is a Lean 4.33.1 project with a built Mathlib in `.lake/packages`. Nothing is built or changed there. The check takes about five seconds.

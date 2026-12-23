# The Lean proof

[LogSineIntegrals.lean](LogSineIntegrals.lean) proves in Lean 4 with Mathlib the conjecture of the [page](../README.md) (Theorem 1).

Source of the conjecture: J.-L. Li, C.-Y. He, F. Qi, J. Math. Inequal. 20 (2026), no. 3, 967–978, Remark 3, p. 974.

## What I_j means in the file

```lean
def integrand (j : ℕ) (t : ℝ) : ℝ := log t ^ j * (sin t / t)
def partialIntegral (j : ℕ) (R : ℝ) : ℝ := ∫ t in (0 : ℝ)..R, integrand j t
def I (j : ℕ) : ℝ := limUnder atTop (partialIntegral j)
```

The integral over (0, ∞) does not converge absolutely. Mathlib's integral over (0, ∞) would then be 0 by convention, so it is not used. `I j` is the limit of the integrals over (0, R). In Lean `∫` and `limUnder` have a value even if the integral or the limit does not exist. The first two theorems below show that this does not happen here.

## What is proved

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `intervalIntegrable_integrand` | The integrand is (Lebesgue) integrable on (0, R) for every R ≥ 0. |
| `tendsto_partialIntegral` | The integrals over (0, R) converge to `I j` for R → ∞. |
| `sign_conjecture` | 0 < (−1)^j · `I j` for every natural number j, also j = 0. |
| `lower_bound` | 0.24 · j! < (−1)^j · `I j` for j ≥ 1. |
| `bounds` | j! − j!/(6·3^(j+1)) − 2(j/e)^j ≤ (−1)^j · `I j` ≤ j! + 2(j/e)^j for j ≥ 1. |

## Differences from the proof on the page

* For j = 0 the value π/2 is not used or proved. The file shows I₀ ≥ 0.4: the part on (0, 1) is at least 17/18, and the rest is at least cos 1 − 1 ≥ −1/2.

## What is not proved

* The limit in Remark 1 and the formula in Remark 2 of the page.
* Nothing is said about complex exponents, and nothing about whether the result is new.

## How to check it

The file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
./check.sh                   # about 5 seconds, should end with LEAN CHECK PASSED
```

The Lean proof was written by a Claude model (Anthropic). Another AI session compared its definitions and statements with the paper and the page.

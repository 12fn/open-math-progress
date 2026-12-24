# The Lean proof

[SomosEnvelope.lean](SomosEnvelope.lean) proves in Lean 4 with Mathlib the theorem of [PROOF.md](../PROOF.md) and its consequences for both conjectures. It follows Section 2, the elementary proof.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `summable_R` | The series that defines R converges. |
| `coeff_sign` | (−1)^j a_j > 0 for all j ≥ M. |
| `envelope` | For 0 < z < 1, M ≥ 2, real x > 0 and J ≥ M − 1: (−1)^(J+1) (R(x) − S_J(x)) > 0 and \|R(x) − S_J(x)\| < \|a_{J+1}\|/x^(J+1). |
| `isCoeff_coeff`, `isCoeff_unique` | The recursion (1) has exactly one solution. |
| `ma_chen_all` | The order that is right for all m ≥ 2, if 2N ≥ m − 1. |
| `printed_of_odd` | Conjecture 3.1 of Ma and Chen as printed, for odd m and 2N ≥ m − 1. |
| `not_printed_of_even` | For even m the printed inequality is false, for all n and all N ≥ m/2. |
| `xu_all` | Both inequalities in Theorem 3.1 of Xu for all z in (0, 1) and all p, q, N ≥ 1. |
| `coefficients_exist` | There are sequences that satisfy the recursions of the two papers. |

## Definitions

* `phi M y` and `R z M x` are φ(y) and R(x), the second one as an infinite sum (`tsum`). `S a M J x` is S_J(x).
* `IsCoeff z M a` is the recursion (1). `IsMaChen m a` is (2.3) of Ma and Chen, `IsXu z c` is (3.22), (3.23) of Xu. The file proves that both are special cases of (1).
* `gammaFn z` is γ(z), `gammaPart n z` is γ_n(z), and `braces m n` is the expression in braces in (3.12).
* `Printed a m n N` is (3.12) as printed.

## Not in the file

The integral formula and the closed form for the coefficients (Section 4 of PROOF.md). Xu defines the numbers c_k with Eulerian fractions and proves the recursion in Theorem 3.2 of the paper. The file starts from the recursion.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1. The check takes about ten seconds and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). Another Claude session compared all definitions and statements with the two papers and ran the check again. No human expert has checked it.

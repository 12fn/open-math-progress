# The Lean proof

[NestedLogMean.lean](NestedLogMean.lean) proves in Lean 4 with Mathlib the theorem and the sharper chains of [PROOF.md](../PROOF.md), Sections 1 to 3.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `conjecture36` | Conjecture (36) as printed: L(a,b) ≤ L(L_v(a,b), L_{1−v}(a,b)) for all a, b > 0 and 0 ≤ v ≤ 1. |
| `strict` | The inequality is strict if a ≠ b, 0 < v < 1 and v ≠ 1/2. |
| `equality` | Both sides are equal if a = b or v is 0, 1/2 or 1. |
| `sharper24` | L(a,b) ≤ L(L_v, L_{1−v}) ≤ (L_v + L_{1−v})/2. |
| `sharper25` | L(a,b) ≤ L(L_v, L_{1−v}) ≤ L((1−v)a + vb, va + (1−v)b). |
| `L_eq_integral`, `Lw_eq_integral` | L and L_v as integrals of a^t b^{1−t}. |
| `Lw_tendsto_zero`, `Lw_tendsto_one` | Formula (5) tends to a for v → 0 and to b for v → 1. |
| `L_le_A`, `L_mono`, `Lw_le_Aw` | The three known facts in Section 3 of PROOF.md. |

## Definitions

* `L a b` is (1) of the paper: `a` if a = b, otherwise (a − b)/(ln a − ln b).
* `Lw v a b` is L_v(a,b), formula (5) of the paper. The limits are written as cases: `a` if a = b, `a` if v = 0, `b` if v = 1. For v = 0 and v = 1 the file proves that they are the limits. For a = b, the integral formula `Lw_eq_integral` holds with the chosen value.
* `S`, `D`, `K1`, `K2`, `k` and `Phi` are the functions in the proof.

## Not in the file

The size of the gap (Section 4 of PROOF.md), and the inequality (29) of the paper with the geometric mean.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1. The check takes a few seconds and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). A second session compared the definitions and the statements with the paper and found them faithful. No human expert has checked them.

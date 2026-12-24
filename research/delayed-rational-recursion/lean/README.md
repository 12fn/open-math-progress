# The Lean proof

[DelayedRational.lean](DelayedRational.lean) proves in Lean 4 with Mathlib the algebraic part of the odd case (Section 2 of [PROOF.md](../PROOF.md)) and the example m = 6 (Section 4).

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `odd_root` | For odd m and b > 1/3 the polynomial z^{m+1} + 2b z^m − b has a real root below −1. |
| `alternating` | For odd m the sequence u, v, u, v, … solves the recursion if and only if u = 1 + pu/v² and v = 1 + pv/u². |
| `two_cycle` | For 3/4 < p < 1 and positive u ≠ v these two equations hold if and only if u and v are the numbers p(1 ± √(4p−3))/(2(1−p)), in one of the two orders. |
| `multipliers` | For 3/4 < p < 1 and every h, equation (4) of PROOF.md has no solution w with modulus at most 1. |
| `root_near` | A polynomial of degree d with d · \|f(a)\| < ρ · \|f′(a)\| has a root within ρ of a. |
| `six` | For p = 1155/1156, L = 55/34 satisfies L = 1 + pL/L², b = p/L² = 21/55, and z⁷ + 2b z⁶ − b has a complex root with modulus greater than 1. |

## Not in the file

- The theorem that links the roots of the linear recursion with stability and instability of the nonlinear one. It is standard.
- The derivation of the polynomial and of equation (4) from the recursion.
- The threshold for even m (Theorem 2 and Theorem 3). So `six` is the only statement about even delays.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1. The check takes a few seconds and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). Another AI session compared the definitions and the statements with the page and with the paper of Karakostas.

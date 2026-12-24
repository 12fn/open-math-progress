# The Lean proof

[TaylorNonreal.lean](TaylorNonreal.lean) proves the results of the [page](../README.md) in Lean 4 with Mathlib, except Conjecture 1 for odd r ≥ 5. The proof follows [PROOF.md](../PROOF.md).

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `eval_D` | The integral formula for P_b − P_a at real points. |
| `conjecture1_even` | Conjecture 1 for even r > 0: let f be r + 1 times continuously differentiable on (0, ∞), 0 < a < b, and f^(r+1) without zeros on [a, b]. Then P_b − P_a has no real root, and there is a pair of conjugate nonreal roots with real part strictly between a and b. |
| `log_concave_case` | Let r be 2, 3 or 4, and let log \|f^(r+1)\| also be concave on [a, b]. Then every nonreal root has real part strictly between a and b. |
| `conjecture2_le_four` | Conjecture 2 for r = 2, 3, 4: f(x) = xⁿ, n ≥ r + 1. |
| `root_beyond` | Let r ≥ 7 and n ≥ r + 9, or r = 5, 6 and n ≥ 25. For f(x) = xⁿ, b = 1 and all small enough a > 0 there is a pair of nonreal roots with real part > 1. |
| `conjecture2_false` | For every r ≥ 5 there are n ≥ r + 1 and 0 < a < b such that for f(x) = xⁿ some pair of nonreal roots has real part > b. |
| `example_12` | The example f(x) = x¹², r = 7, a = 1, b = 10. |

## Definitions

* `P f r c` is the Taylor polynomial of order r of f at c, as a real polynomial: the sum of f^(k)(c)/k! · (X − c)^k for k ≤ r. The derivatives are `iteratedDeriv` in Mathlib.
* `D f r a b` is P_b − P_a.
* `aeval z p = 0` says that the complex number z is a root of p.

## Not in the file

* Conjecture 1 for odd r ≥ 5 (section 2.2 of [PROOF.md](../PROOF.md)).
* The examples other than n = 12, r = 7, and the decimals.
* The scaling remark (b = 1 is enough), and the remark on the exponential series.
* The examples from the paper (x^(3/2) and 1/x).
* That no failure was found for n ≤ 11.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`). The check takes a few seconds and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). No human expert has checked it.

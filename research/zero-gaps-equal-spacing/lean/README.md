# The Lean proof

[ZeroGapsEqualSpacing.lean](ZeroGapsEqualSpacing.lean) proves the theorem of the page in Lean 4 with Mathlib, for every number of zeros, every real k and every spacing d > 0, together with the case of equality.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read one definition and the statement of `main`. Everything else in the statement is from Mathlib.

| In Lean | Meaning |
|---|---|
| `poly a` | The polynomial (x − a₀)(x − a₁)⋯(x − a₍ₙ₋₁₎) |
| hypothesis `hgap` | a_i + d ≤ a_j for i < j: the zeros are in increasing order and all gaps are at least d |
| `(derivative (poly a) - C k * poly a).eval b = 0` | b is a zero of f′ − kf |
| `poly fun i => i * d` | The polynomial g with the equally spaced zeros 0, d, …, (n − 1)d |

`main` says: if b < b′ are two zeros of f′ − kf, then there are two zeros c < c′ of g′ − kg with c′ − c ≤ b′ − b. Either c′ − c < b′ − b, or a_i = s + i·d for some s and all i. So the smallest gap for g is at most the smallest gap for f, and equality needs equal spacing.

For n = 0 both polynomials are 1 and the statement says nothing. If f′ − kf has fewer than two zeros, there is no pair b < b′.

## How the proof goes

It follows [PROOF.md](../PROOF.md). The zero between b and b′ is put at 0, and every other zero a is replaced by w = 1/a, so that a zero at infinity is w = 0.

| Lemma | In PROOF.md |
|---|---|
| `key_ineq`, with `T₀_ge`, `T₀_lt` | Lemma 1 |
| `expand`, `move_down` | Lemma 2. Here one formula covers finite zeros and zeros at infinity |
| `exists_min` | Section 4. The compact set contains the zeros at infinity from the start |
| `feasible`, `low_struct`, `consecutive` | Section 5 |
| `root_iff`, `main` | Section 2, and back to polynomials |

## Not in the file

The corollary that c_n(k) decreases with n, and the values in the table.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.

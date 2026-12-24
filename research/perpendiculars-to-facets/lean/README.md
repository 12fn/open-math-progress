# The Lean proof

[Perpendiculars.lean](Perpendiculars.lean) proves in Lean 4 with Mathlib that the conjecture of the page is false in every dimension n ≥ 3.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

`theorem not_buchmanValentine (n : ℕ) (hn : 3 ≤ n) : ¬ BuchmanValentine n`

Whoever wants to know what is proved has to read this line and the four definitions at the top of the file:

| In Lean | Meaning |
|---|---|
| `IsPolytope P` | P is a bounded intersection of finitely many closed half-spaces, with interior points |
| `facets P` | The nonempty exposed faces of P of dimension n − 1, as a set of sets |
| `HasFoot x F` | Some point y of F is the foot of x: x − y is orthogonal to z − y for all z in F |
| `BuchmanValentine n` | The conjecture in dimension n: for every polytope P in ℝⁿ with at most n + 2 facets, if every set of exactly n facets has a point x in P with `HasFoot x F` for all of them, then some x in P has this for all facets |

`encard` is the number of elements of a set. The definitions use the polytope only as a set of points. So the proof also has to show which facets the examples have.

## The theorems

| Theorem | Statement |
|---|---|
| `not_buchmanValentine` | The conjecture is false for every n ≥ 3 |
| `buchmanValentine_theorem_one` | With "at most n + 1 facets" in place of "n facets" the statement is true, for every polytope with finitely many facets. This is Theorem 1 of the paper of Buchman and Valentine. We added it as a test of the definitions |
| `bad_three` | The five half-spaces in dimension 3 (Section 3 of [PROOF.md](../PROOF.md)) |
| `tower` | The step from dimension n to n + 1 (Section 4) |
| `not_BV` | From the half-spaces to the polytope and its facets |

The case n = 2, which the paper proves, is not in Lean. The two small examples in dimensions 4 and 5 are not in Lean either.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.

# The Lean proof

[PentagonRatio.lean](PentagonRatio.lean) proves in Lean 4 with Mathlib that the inequality of Conjecture 1 fails for every real k ≥ 6 (point 2 of the theorem on the [page](../README.md)).

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read `not_conjectureFor` and the definitions before it.

| In Lean | Meaning |
|---|---|
| `IsConvexPentagon P` | P 0, …, P 4 are the corners A, B, C, D, E of a strictly convex pentagon, counterclockwise: for every side the other three corners are strictly on its left |
| `area P` | The area, by the shoelace formula |
| `divPoint k P i` | The point on the side from P (i+1) to P (i+2) that divides it in the ratio k : 1. For i = 0 this is B₁ |
| `IsInnerPentagon k P Q` | Q i lies on the line from P i to `divPoint k P i` and on the next one of these lines. For i = 0 these are AB₁ and BC₁ |
| `poly7 k x` | The polynomial (7) of the paper |
| `IsLargestRoot k M` | M is the largest real root of `poly7 k`, so M = M(k) |
| `ConjectureFor k` | For all convex pentagons P with inner pentagon Q: area Q ≤ M(k) · area P |

## The theorems

| Theorem | Statement |
|---|---|
| `not_conjectureFor` | For every real k ≥ 6, `ConjectureFor k` is false |
| `conjecture_false` | It is false that `ConjectureFor k` holds for all k > 0 |
| `counterexample` | For every k ≥ 6 there are a convex pentagon P and its inner pentagon Q with M(k) · area P < area Q |
| `exists_largestRoot` | For k ≥ 6 the largest root exists, so the statement is not empty |

The proof follows Section 3 of [PROOF.md](../PROOF.md): one pentagon with integer corners, and the simple function (7k + 17)/(50k) between M(k) and the ratio.

## Not in the file

The largest value for every k (point 1 of the theorem, proved with a computer in [MAXIMUM.md](../MAXIMUM.md)), the regular pentagon, the numbers k₀ and k₁, and the example for k = 5.4. The second sentence of Conjecture 1, on equality, is not part of `ConjectureFor`.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes about a minute and ends with `LEAN CHECK PASSED`.

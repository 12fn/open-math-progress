# The Lean file

[Splitting.lean](Splitting.lean) proves in Lean 4 with Mathlib **one lemma of the paper, Lemma 5**, the splitting of the normal density. It is the main step for normal pairs. **The theorem on the earth mover's correlation itself is not proved in Lean**, and neither are the other results.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Name in the file | In the paper |
|---|---|
| `dens t x y` | p(x, y), the density of the normal law with unit variances and correlation t |
| `theta t g` | θ |
| `phi t g x y`, `chi t g x y` | φ and χ |
| `splitting` | Lemma 5: for 0 < g ≤ 1, 0 ≤ t < 1, t ≤ g we have p = φ + χ with φ, χ ≥ 0. For x ≤ gy, φ does not increase in y, and χ does not decrease in x. On the line x = gy the parts are θp and (1 − θ)p |

The proof of the monotonicity is a little different from the paper. It uses derivatives only where p is at least D₁, and puts the pieces together with intermediate points. The statement for χ follows from the one for φ by the reflection (x, y) → (−y, −x), which replaces g by 1/g.

**Not in Lean:** the integration by parts (Lemma 6), the duality and Plackett's identity (Proposition 7), the vertical moves (Lemma 3), Theorems 1 and 4, and Sections 5 and 6.

```sh
FC=/path/to/project sh check.sh   # Lean 4.33.1 with a built Mathlib, should end with LEAN CHECK PASSED
```

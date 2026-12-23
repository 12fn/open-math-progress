# The Lean proof

[Benzenoid.lean](Benzenoid.lean) proves in Lean 4 with Mathlib the theorem of the page, for every finite set S of hexagons of the honeycomb, and the counterexamples to no. 3 and no. 5. It has no `sorry`, and it uses only the three standard axioms of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The definitions that one needs to read the statements come first in the file.

| Name in the file | Statement |
|---|---|
| `six_mul_dominationNumber_le` | 6γ ≤ 3m − 6h − e |
| `dominationNumber_le_strong` | γ ≤ m/2 − h − e/6 |
| `dominationNumber_le`, `benzenoid_dominationNumber_le` | γ ≤ m/2 − h, for every finite set of hexagons and for benzenoids (the question as asked in 2018) |
| `comb_ten` | the piece with 22 hexagons is a catacondensed benzenoid with γ = 26, while m/2 − e = 25.5 and max(h, n₂₃) + 1 = 25 |
| `comb_counterexample` | the pieces B(s) are counterexamples to no. 3 and no. 5 for every s ≥ 9 |
| `number_three_false`, `number_five_false` | no. 3 and no. 5 do not hold for all benzenoids |

**How the words are made precise.** A hexagon is a pair of whole numbers. The graph is a `SimpleGraph` of Mathlib on the corners of the chosen hexagons. "Connected" means connected by common sides. "Without holes" means that the hexagons outside the set are connected by common sides. The set S may be empty; then all numbers are 0.

**Not in the file:** the bound no. 4, no. 1 and no. 2, the cases of equality, and everything that rests on the census of all benzenoids with at most 12 hexagons.

**How to check it.** The file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
lake env lean Benzenoid.lean   # in a project with this version of Mathlib, about 10 seconds
```

The Lean proof was written by a Claude model (Anthropic) from a text version of the proof on this page. It prints the axioms of the nine main theorems at the end. `check.sh` of the page does not run Lean. A second session compiled it again and compared the definitions with the geometry of the lattice.

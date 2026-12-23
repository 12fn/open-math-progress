# What the Lean files say, and how that matches the paper

Lean 4.33.1 with Mathlib. The paper is Çamkıran, Parsch and Hibbard, [arXiv:2602.10779](https://arxiv.org/abs/2602.10779), version 1.

## Definitions (`Main.lean`, `Unique.lean`)

| Lean | Meaning | In the paper |
|---|---|---|
| `V = EuclideanSpace ℝ (Fin 3)` | R^3 with the usual inner product | D = 3 |
| `X : Finset V` with `∀ x ∈ X, ‖x‖ = ρ`, `0 < ρ` | finitely many vectors of one positive length | spherical bond set, Definition 9 |
| `#X ≤ 12` | at most 12 bonds | k ≤ 12 |
| `angles X` | the set of angles `InnerProductGeometry.angle x y` for x ≠ y in X | the distinct bond angles |
| `mult X θ` | number of 2-element subsets of X at angle θ | n_i |
| `E X` | Σ over `angles X` of `mult · log2 mult`, divided by C(#X, 2) | equation (15) |
| `Eico` | (60 log2 30 + 6 log2 6)/66 | Example 8, 4.6958 |
| `icosahedron` | the 12 points (0, ±1, ±φ) and their cyclic shifts | the regular icosahedron |
| `IsRegularIcosahedron X` | X = {v 0, …, v 11} for a labelling v that is `Similar` (Mathlib) to the labelling of `icosahedron`: every distance is multiplied by one positive constant | regular icosahedral geometry, any size and orientation |

## Theorems

- `Ico.extracopularity_le`: X with one positive length and `#X ≤ 12` has `E X ≤ Eico`.
- `Ico.icosahedron_attains`: `icosahedron` has 12 points, all of length √(2+φ), and `E icosahedron = Eico`.
- `Ico.icosahedron_maximises`: the two combined, `E X ≤ E icosahedron`.
- `Ico.eq_of_max`: if moreover `E X = E icosahedron`, then `IsRegularIcosahedron X`.

Together these are Theorem 1 of [proof.md](../proof.md). The uniqueness proof in Lean follows the second proof (Section 8, Lemma 10), not the planar one.

## Differences to be aware of

- The paper requires k > 2. Lean also allows k ≤ 2. There `E X = 0`: for k ≤ 1 because Lean sets 0/0 = 0, which agrees with equation (17), and for k = 2 because log2 1 = 0. So the Lean statement is slightly stronger, not weaker.
- The converse of `eq_of_max` (every regular icosahedron centred at the origin attains the maximum) is proved in Lean only for the coordinates above. It holds for all others because E depends only on angles.
- `IsRegularIcosahedron` is a statement about mutual distances. Because all points of X have the same length and do not lie in a plane, the centre of the icosahedron is then the origin. That remark is not formalised.
- Not formalised: Theorems 2 to 5 of [proof.md](../proof.md).

## Building

Run `bash run.sh` in this folder. It needs Lean 4.33.1 and a built Mathlib, whose project is read from the variable `FC`. It compiles `Comb`, `Weight`, `Geom`, `Main`, `Struct` and `Unique` in this order in a temporary folder, and compares the printed axioms.

`Main.lean` and `Unique.lean` end with `#print axioms`. The output is `[propext, Classical.choice, Quot.sound]` for all four theorems. The finite steps use `decide +kernel`. There is no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern`.

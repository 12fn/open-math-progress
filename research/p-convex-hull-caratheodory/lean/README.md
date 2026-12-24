# The Lean proof

[PConvexHull.lean](PConvexHull.lean) proves in Lean 4 with Mathlib **Theorem 1** of the page with its corollary, the description of the hull (Lemmas 1 and 2), and **Theorems 2, 3 and 4**. So the answer to the question, the sharpness and the need for the condition on 0 are all in the file.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read two definitions and the statement of `exists_affineIndependent`, and compare them with the page.

| In Lean | Meaning |
|---|---|
| `IsPConvex p B` | `a • x + b • y ∈ B` for all `x, y ∈ B` and `a, b ≥ 0` with `a ^ p + b ^ p = 1` |
| `pConvexHull p A` | The intersection of all p-convex sets that contain `A` |
| `hp0`, `hp1` | 0 < p < 1 |
| `h0` | 0 lies in the p-convex hull of `A` |
| `t : Finset E`, `t ⊆ A` | Finitely many different points of `A`. `A` itself may be infinite |
| `AffineIndependent ℝ ((↑) : t → E)` | These points are affinely independent |
| `w` with `∑ a ∈ t, w a ^ p = 1` and `∑ a ∈ t, w a • a = x` | x is the p-convex combination of the points with the coefficients `w a > 0` |

The space `E` is any real vector space. Its dimension is used only in the corollary, where it is `Module.finrank ℝ E`.

## The theorems

| Theorem | Statement |
|---|---|
| `exists_affineIndependent` | **Theorem 1** |
| `mem_pConvexHull_iff_card_le` | The corollary: at most n + 1 points. With the converse: such combinations lie in the hull |
| `mem_pConvexHull_iff` | Lemma 1, the hull by coefficients |
| `zero_mem_pConvexHull_iff` | Lemma 2: 0 is in the p-convex hull exactly if it is in Mathlib's `convexHull ℝ A` |
| `sharp` | Theorem 2, also for n = 0 |
| `no_bound` | Theorem 3 |
| `all_needed` | Theorem 4 |

The proof is the one of [PROOF.md](../PROOF.md). `push` is the step (S), `reduce` is Step 1, `direction` is Step 3, and `exists_indep` has Steps 2 and 4.

## Not in the file

The remarks in Section 6 of the proof, among them the bound n for sums at most 1, and the sentence on compact sets after Theorem 3.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.

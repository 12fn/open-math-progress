# The Lean proof

[BisectorSemigroup.lean](BisectorSemigroup.lean) proves in Lean 4 with Mathlib both theorems of the paper and the three open problems of the source. The definitions and the statements are at the top of the file, the theorems are at the end.

Source: G. Zbăganu, *On the Semi-Group Property of the Perpendicular Bisector in a Normed Space*, Axioms 11 (2022), 125, Section 4.

## What is proved

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. X is any real normed space, complete or not, of finite or infinite dimension.

| Theorem | Statement |
|---|---|
| `theorem1` | Theorem 1: if dim X ≥ 3 and L_a + L_a ⊆ L_a for every a ≠ 0, then the norm comes from an inner product. |
| `theorem2` | Theorem 2: (A), (B), (C), (M) and (M') are equivalent. They hold if dim X ≤ 1, exactly for the strictly convex norms if dim X = 2, and exactly for the norms from an inner product if dim X ≥ 3. |
| `problem1`, `problem2`, `problem3` | The three problems of the source, all with the answer "true". |
| `propC_of_finrank_eq_two` | Theorem 2 of the source: in the plane strict convexity implies (C). |
| `PropM.propMOpen` | (M) implies (M°), in every dimension. |
| `not_propMOpen_l1`, `not_propMOpen_max` | The example of the paper: (M°) fails for the taxi norm and the maximum norm on ℝ³. |

## How the words are made precise

| Words | Lean |
|---|---|
| L_a, M_a, H_a, S_a | `L a`, `M a`, `H a`, `S a`: the same definitions as in the paper |
| (M), (M°), (M'), (A), (B), (C) | `PropM`, `PropMOpen`, `PropM0`, `PropA`, `PropB`, `PropC`, each for all a ≠ 0 |
| dimension | `Module.rank ℝ X`, a cardinal number, so infinite dimension is included |
| the norm comes from an inner product | `IsInner X`: there is a symmetric bilinear B with B(x, x) = ‖x‖². `IsInner.exists_innerProductSpace` turns it into Mathlib's `InnerProductSpace ℝ X` over the same normed space |
| strictly convex | Mathlib's `StrictConvexSpace ℝ X` |

## The steps of Section 2 of the paper

| Paper | Lean |
|---|---|
| x ↗ c (the norm grows from x in the direction c) | `Inc x c` |
| Lemma 3 | `PropMOpen.inc_add` |
| Proposition 4 | `PropMOpen.strictConvexSpace` |
| x ⊥ a | `Perp x a` |
| Lemma 5 | `PropMOpen.perp_add` |
| Lemma 6 | `mono_step`, with `exists_right_subgradient` and `perp_of_local`. It is stated as an inequality, for one direction of the segment. The other direction gives the equality of the paper |
| f is a reflection functional of w | `Refl w f` |
| Proposition 7 | `exists_refl`, `Refl.unique`, `Refl.smul` |
| Lemma 8 | `Refl.symm_unit` |
| End of the proof | `exists_bilin`, `PropMOpen.isInner` |

The proof of Theorem 2 follows Section 3 of the paper, with small differences: (M) ⇒ (M°) is shown with the lemma `S_up_strict`, the plane case works with a linear functional in place of the function m, and (M) ⇒ inner product does not go through (M°), because `PropM.perp_add` gives Lemma 5 directly from (M).

## What is not in Lean

- Theorem 1(i) of the source: in the plane (M°) holds for every norm.
- Proposition 5 of the source: examples for the other ℓₚ norms.
- The remarks of the paper on complex spaces, on the way through Kakutani's theorem and on a detail in the source.
- Section 4 of the paper: the comparison with the theorems of James and Mann, and the example of a set L_a that is not convex.
- Whether anything here is new.

## How to check it

The file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`). **It needs about 7 GB of memory.**

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
./check.sh                   # about 15 seconds, should end with LEAN CHECK PASSED
```

[axioms.txt](axioms.txt) is the stored output. The script fails on any error, any warning and any other axiom.

The Lean proof was written by a Claude model (Anthropic). A second session compared the definitions, the statements and each step of the proof of Theorem 1 with the paper, changed the proof of Lemma 5 to the shorter one of the paper, and compiled the file again.

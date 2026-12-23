# Faithfulness note: `ExtraLeaks.lean` against [proof.md](../proof.md)

> Written by the AI agent (Claude) that wrote the Lean file. The second AI referee read the definitions and statements, compared them with proof.md and compiled the file. No referee has compared them with the paper.

Lean 4.33.1 with Mathlib. The file compiles with no errors or warnings, no `sorry` and no `native_decide`. Every theorem listed below depends only on `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

The file proves Theorem A, Part 2 (the exact equality c(S₊) = c(Λ_L⁺)), in two versions.

| Lean name | Statement |
|---|---|
| `theoremA_general` | V finite, E loopless, In ∪ Out ⊆ L, nothing else assumed: `ioDataGen E In Out '' Params E univ = ioDataGen E In Out '' Params E L`. Determinants for output j are taken on H_j. This is Theorem A, Part 2. |
| `theoremA` | The same with determinants on all of V, assuming every vertex has a directed path to L. |
| `theoremA_pointwise` | `theoremA` spelled out: for each full parameter choice there is a reduced one, and for each reduced one a full one, with equal characteristic polynomial and equal (i, j) coefficient polynomials. |
| `theoremA_minor`, `theoremA_general_minor` | The two set equalities with literal minors (row i and column j removed). |
| `theoremA_two_leak_sets` | Any two leak sets containing In ∪ Out give the same set of data (determinants on H_j). |
| `coeffPoly_eq_minor` | Adjugate entry = (−1)^(i+j) times the literal minor. |

## Dictionary

| Paper | Lean |
|---|---|
| edge j → i | `E j i`, with `∀ v, ¬ E v v` as the no-loops hypothesis |
| a_ij, leak a_0j | `a i j`, `l j`. Values of `a` at non-edges exist but are ignored by the matrix. |
| matrix A | `compMatrix E a l` |
| S₊ | `Params E Set.univ` (all rates and all leaks positive) |
| Λ_L⁺ | `Params E L` (rates positive, leaks positive on L and equal to 0 off L) |
| H_j | `reaches E j`, vertices with a directed path to j, including j |
| A_H | `compMatrixOn`, the submatrix of A. Its diagonal still counts edges that leave H_j, as in the paper. |
| c | `ioDataGen`: for each j ∈ Out, the characteristic polynomial on H_j and one polynomial for each i ∈ In ∩ H_j |

Points a reader should check:

- **Polynomials, not coefficient lists.** The data are elements of ℝ[X]. Equality of polynomials is the same as equality of all coefficients.
- **Minors and signs.** On an abstract finite type "remove row i and column j" needs a listing of the indices, so the main theorems use the adjugate entry (j, i) of X·1 − A. `coeffPoly_eq_minor` shows that this is the literal minor up to a sign that depends only on the listing. The `_minor` theorems hold for every listing. One always exists for a nonempty V, and each H_j contains j.
- **In and Out may be empty** in Lean, which is slightly more general than the paper.
- **Real parameters only.**

## Proof route

As in Section 3, with one change. Instead of Lemma 1 (Neumann series) the file proves a maximum principle: if d > 0 off R, dA ≤ 0 on R, and every vertex has a path out of R, then d > 0. This gives existence of d (injective implies surjective), 0 < d ≤ 1, and v ≥ 0 for the reverse direction with e = 1 + εv. Vertices that do not reach L get leak 0 (forward) or 1 (reverse).

## What is left out

- Theorem A, Part 1: Zariski closures and dimension. So Conjecture 5.7 as stated in the paper, which is about dimension, is **not** formalised. The Lean theorem is the exact equality over positive parameters. To get Part 1 from it one would still need that the positive parameters are Zariski dense in S and in Λ_L.
- Theorem B, Theorem C, and the remark on fibres.
- The link from the differential equations to c (Theorem 2.9 of the source). The data are defined directly by the determinants.
- Any claim that a leak set not containing In ∪ Out fails.

## The hypotheses can be met

`params_nonempty` shows that `Params E L` is never empty, so the set equalities are never ∅ = ∅.

Example checked in the file: V = {0, 1}, edges 0 → 1 and 1 → 0, In = Out = L = {0}. Both vertices reach L, and L ≠ V.

- Full model, all rates and leaks 1: A = [[−2, 1], [1, −2]].
- Reduced model, a_10 = 1/2, a_01 = 2, leaks 3/2 and 0: A' = [[−2, 2], [1/2, −2]].

A' = DAD⁻¹ with D = diag(1, 1/2). The file proves that both parameter choices are admissible and have the same data. By hand, the data are x² + 4x + 3 and x + 2.

## Check it

    FC=/path/to/a/project/with/Mathlib bash run.sh

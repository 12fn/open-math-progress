import Mathlib

/-!
# OEIS A053617: Permutations avoiding 1234 and 1324

Source: https://oeis.org/A053617
Credit: Sudharsan Rajendiran

A053617(n) is the number of permutations of length `n` that avoid the patterns 1234 and
1324. Jay Pantone (Oct 2015, see Albert et al.) conjectured that the generating function is not
D-finite.

A power series is D-finite exactly when its coefficient sequence is P-recursive, i.e. satisfies
`Sum_{i=0..r} p_i(n) a(n+i) = 0` for all `n ≥ 0`, with polynomials `p_i ∈ ℚ[n]` and `p_r ≠ 0`.
We state the conjecture as: no such recurrence exists for this sequence.

Conventions: a permutation of length `n` is `σ : Equiv.Perm (Fin n)`; an occurrence of a pattern
`q : Fin 4 → ℕ` is a strictly increasing choice of 4 positions `idx : Fin 4 → Fin n` with
`σ (idx i) < σ (idx j) ↔ q i < q j` for all `i, j`. Offset 0 (`a(0) = 1`, the empty permutation).
The definition reproduces the listed terms for `n ≤ 8` (checked numerically).
-/

namespace OMA.S_oeis_a053617

/-- The number of occurrences of the pattern `q` (given by its values on `Fin 4`) in `σ`. -/
def occ {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter (fun idx : Fin 4 → Fin n =>
    (∀ i j : Fin 4, i < j → idx i < idx j) ∧
      ∀ i j : Fin 4, (σ (idx i) < σ (idx j) ↔ q i < q j))).card

/-- A053617(n): permutations of length `n` avoiding 1234 and 1324. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    occ σ ![1, 2, 3, 4] = 0 ∧ occ σ ![1, 3, 2, 4] = 0)).card

/-- A sequence is P-recursive: it satisfies a linear recurrence with polynomial coefficients
`Sum_{i=0..r} p_i(n) u(n+i) = 0` for all `n`, with nonzero leading coefficient `p_r`. -/
def IsPRecursive (u : ℕ → ℚ) : Prop :=
  ∃ (r : ℕ) (p : ℕ → Polynomial ℚ), p r ≠ 0 ∧
    ∀ n : ℕ, ∑ i ∈ Finset.range (r + 1), (p i).eval (n : ℚ) * u (n + i) = 0

/-- Complementing values reverses every comparison. -/
def complement {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ.trans Fin.revPerm

lemma complement_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    complement σ i < complement σ j ↔ σ j < σ i := by
  simp [complement, Fin.revPerm]

lemma occ_complement {n : ℕ} (σ : Equiv.Perm (Fin n))
    (q q' : Fin 4 → ℕ)
    (hq : ∀ i j, q' i < q' j ↔ q j < q i) :
    occ (complement σ) q' = occ σ q := by
  unfold occ
  congr 1
  apply Finset.filter_congr
  intro idx _
  constructor
  · intro ⟨hinc, hpat⟩
    refine ⟨hinc, ?_⟩
    intro i j
    simpa only [complement_lt, hq] using hpat j i
  · intro ⟨hinc, hpat⟩
    refine ⟨hinc, ?_⟩
    intro i j
    simpa only [complement_lt, hq] using hpat j i

lemma occ_complement_4321 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    occ (complement σ) ![4, 3, 2, 1] = occ σ ![1, 2, 3, 4] := by
  apply occ_complement
  intro i j
  fin_cases i <;> fin_cases j <;> decide

lemma occ_complement_4231 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    occ (complement σ) ![4, 2, 3, 1] = occ σ ![1, 3, 2, 4] := by
  apply occ_complement
  intro i j
  fin_cases i <;> fin_cases j <;> decide

lemma complement_involutive {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    complement (complement σ) = σ := by
  ext i
  simp [complement, Fin.revPerm]

lemma a_eq_complement_count (n : ℕ) :
    a n = (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      occ σ ![4, 3, 2, 1] = 0 ∧ occ σ ![4, 2, 3, 1] = 0)).card := by
  unfold a
  apply Finset.card_bij (fun σ _ => complement σ)
  · intro σ hσ
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      occ_complement_4321, occ_complement_4231] using hσ
  · intro σ hσ τ hτ heq
    have h := congrArg complement heq
    simpa only [complement_involutive] using h
  · intro τ hτ
    refine ⟨complement τ, ?_, complement_involutive τ⟩
    have h1 := occ_complement_4321 (complement τ)
    have h2 := occ_complement_4231 (complement τ)
    simp only [complement_involutive] at h1 h2
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← h1, ← h2] using hτ

end OMA.S_oeis_a053617

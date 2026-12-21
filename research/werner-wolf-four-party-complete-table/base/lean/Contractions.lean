import Operator
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

namespace Bell
noncomputable section
open scoped CStarAlgebra
variable {A : Type*} [CStarAlgebra A]

private def patch (X : Fin 4 → ℕ → A) (i : Fin 4) (f : A → A) (k : Fin 4) (j : ℕ) :=
  if k=i then f (X k j) else X k j

private lemma addOp (X : Fin 4 → ℕ → A) (i : Fin 4) (L : List ℤ)
    (f g : A → A) (h : ∀ a, f a + g a = a+a) :
    op L (patch X i f) + op L (patch X i g) = op L X + op L X := by
  unfold op
  rw [←Finset.sum_add_distrib, ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←mul_add, ←mul_add]
  congr 1
  fin_cases i <;> simp [patch] <;>
    simp only [← add_mul, ← mul_add,h] <;> simp only [mul_add,add_mul]

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

private def liftU (b : Bool) (a : A) :=
  if b then a + Complex.I • CFC.sqrt (1 - a^2)
  else a - Complex.I • CFC.sqrt (1 - a^2)

private lemma lift_mem (b : Bool) (x : A) (hx : IsSelfAdjoint x) (hn : ‖x‖ ≤ 1) :
    liftU b x ∈ unitary A := by
  have h := hx.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary x hn
  cases b
  · have e : star (x+Complex.I • CFC.sqrt (1-x^2)) = x-Complex.I • CFC.sqrt (1-x^2) := by
      simp [hx.star_eq, ← sub_eq_add_neg,(CFC.sqrt_nonneg (1-x^2)).isSelfAdjoint.star_eq]
    rw [liftU, if_neg (by decide), ←e]
    exact Unitary.star_mem h
  · exact h

private lemma preserved (b : Bool) {x y : A} (h : Commute x y) : Commute (liftU b x) y := by
  have he := (((Commute.one_left y).sub_left (h.pow_left 2)).cfcₙ_nnreal NNReal.sqrt).smul_left Complex.I
  cases b
  · exact h.sub_left he
  · exact h.add_left he

private lemma improve (X : Fin 4 → ℕ → A) (i : Fin 4) (L : List ℤ) :
    ∃ b, ‖op L X‖ ≤ ‖op L (patch X i (liftU b))‖ := by
  have h := norm_add_le (op L (patch X i (liftU true))) (op L (patch X i (liftU false)))
  rw [addOp X i L _ _ (by intro a; simp [liftU]),
      ← two_smul ℂ, norm_smul] at h
  norm_num at h
  by_contra! g
  linarith [g true,g false]

private def Apart (X : Fin 4 → ℕ → A) :=
  ∀ i k, i ≠ k → ∀ j l, j < 2 → l < 2 → Commute (X i j) (X k l)

private lemma remain {X : Fin 4 → ℕ → A} (c : Apart X) (i : Fin 4) (b : Bool) :
    Apart (patch X i (liftU b)) := by
  intro u v h j l hj hl
  have k := c u v h j l hj hl
  unfold patch
  split_ifs with h1 h2 h3
  · exact (h (h1.trans h2.symm)).elim
  · exact preserved _ k
  · exact (preserved _ k.symm).symm
  · exact k

private lemma extendBound {n : ℕ} {s : ℝ} (h : Optimum (poly n) s) (D : Finset (Fin 4))
    (X : Fin 4 → ℕ → A) (c : Apart X)
    (un : ∀ i ∉ D, ∀ j, j < 2 → X i j ∈ unitary A)
    (sa : ∀ i ∈ D, ∀ j, j < 2 → IsSelfAdjoint (X i j) ∧ ‖X i j‖ ≤ 1) :
    ‖op (table n) X‖ / 16 ≤ s := by
  induction D using Finset.induction_on generalizing X with
  | empty => exact upper h X (fun i => un i (by simp)) c
  | @insert i D hi ih =>
    obtain ⟨b,hb⟩ := improve X i (table n)
    apply (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 16)).trans
    apply ih _ (remain c i b)
    · intro k hk j hj
      by_cases e : k = i
      · subst k
        obtain ⟨hs,hn⟩ := sa i (by simp) j hj
        simp only [patch,if_true]
        exact lift_mem _ _ hs hn
      · simpa [patch,e] using un k (by simp [e,hk]) j hj
    · intro k hk j hj
      have e : k ≠ i := by rintro rfl; contradiction
      simpa [patch,e] using sa k (by simp [hk]) j hj

theorem contractionBound {n : ℕ} {s : ℝ} (h : Optimum (poly n) s) (X : Fin 4 → ℕ → A)
    (sa : ∀ i j, j < 2 → IsSelfAdjoint (X i j) ∧ ‖X i j‖ ≤ 1)
    (com : ∀ i k, i ≠ k → ∀ j l, j < 2 → l < 2 → Commute (X i j) (X k l)) :
    ‖op (table n) X‖ / 16 ≤ s :=
  extendBound h Finset.univ X com (by simp) (fun i _ => sa i)

#print axioms contractionBound
end
end Bell

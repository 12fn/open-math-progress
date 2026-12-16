import Btail
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def sqMass (A : Finset ℕ) := ∑ p ∈ A, (1/(p:ℝ))^2

noncomputable def discrepancy (a : ℝ) (A D H : Finset ℕ) :=
  mass (D ∩ H) - a * mass (A ∩ H)

lemma disc_step {a : ℝ} (_ha : 0 ≤ a) (ha' : a ≤ 1)
    {p : ℕ} {A D : Finset ℕ} (hp : p ∉ A) (hs : D ⊆ A) (H : Finset ℕ) :
    a * discrepancy a (insert p A) (insert p D) H ^ 2 +
      (1-a) * discrepancy a (insert p A) D H ^ 2 ≤
    discrepancy a A D H ^ 2 + (1/(p:ℝ))^2 := by
  by_cases h : p ∈ H
  · have hn : p ∉ D := fun h => hp (hs h)
    have he (S : Finset ℕ) (hn : p ∉ S) :
        mass (insert p S ∩ H) = 1/(p:ℝ) + mass (S ∩ H) := by
      rw [insert_inter_of_mem h,mass,sum_insert (by simp [hn])]; rfl
    unfold discrepancy
    rw [he A hp,he D hn]
    have hb := mul_nonneg (show 0 ≤ 1-a+a^2 by nlinarith) (sq_nonneg (1/(p:ℝ)))
    linarith only [hb]
  · unfold discrepancy
    rw [insert_inter_of_notMem h,insert_inter_of_notMem h]
    linarith only [sq_nonneg (1/(p:ℝ))]

lemma thin_aux (A : Finset ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (C : Finset (Finset ℕ)) :
    ∃ D ⊆ A, (∑ H ∈ C, discrepancy a A D H ^ 2) ≤ C.card * sqMass A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,Subset.refl _,by simp [discrepancy,mass,sqMass]⟩
  | @insert p A hp ih =>
    obtain ⟨D,hs,hb⟩ := ih
    have h1 := sum_le_sum (fun H (_ : H ∈ C) => disc_step ha ha' hp hs H)
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h1
    have he : sqMass (insert p A) = (1/(p:ℝ))^2 + sqMass A := by
      rw [sqMass,sum_insert hp]; rfl
    by_cases h : (∑ H ∈ C, discrepancy a (insert p A) (insert p D) H ^ 2) ≤
        C.card * sqMass (insert p A)
    · exact ⟨insert p D,insert_subset_insert _ hs,h⟩
    refine ⟨D,hs.trans (subset_insert ..),?_⟩
    by_contra! hh
    rw [he] at h hh
    rcases ha.eq_or_lt with he'|ha
    · subst a
      linarith
    · have h2 := mul_lt_mul_of_pos_left (lt_of_not_ge h) ha
      have h3 := mul_le_mul_of_nonneg_left hh.le (sub_nonneg.mpr ha')
      linarith only [h2,h3,h1,hb]

lemma thin_one {A : Finset ℕ} {a ε : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (he : 0 ≤ ε)
    {C : Finset (Finset ℕ)} (h : C.card * sqMass A ≤ ε^2) :
    ∃ D ⊆ A, ∀ H ∈ C, |mass (D ∩ H) - a * mass (A ∩ H)| ≤ ε := by
  obtain ⟨D,hs,hb⟩ := thin_aux A ha ha' C
  refine ⟨D,hs,fun H hH => ?_⟩
  have hh : discrepancy a A D H ^ 2 ≤ ε^2 :=
    (single_le_sum (f:=fun U => discrepancy a A D U ^ 2) (fun _ _ => sq_nonneg _) hH).trans
      (hb.trans h)
  change |discrepancy a A D H| ≤ ε
  nlinarith [sq_abs (discrepancy a A D H)]

#print axioms thin_one

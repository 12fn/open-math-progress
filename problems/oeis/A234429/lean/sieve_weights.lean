import bonferroni

open Finset
namespace A234429

lemma euler_products (z : ℕ) (S : Finset ℕ) (hs : ∀ p∈S, 2≤p ∧ p≤z+1) :
    (1:ℝ)/(z+1) ≤ ∏ p∈S, (1-(p:ℝ)⁻¹) ∧
    (∏ p∈S, (1+2*(p:ℝ)⁻¹)) ≤ (z+2:ℝ)^2 := by
  induction z generalizing S with
  | zero =>
    have he : S=∅ := eq_empty_iff_forall_notMem.mpr (by intro p hp; have := hs p hp; omega)
    norm_num [he]
  | succ z ih =>
    by_cases h : z+2∈S
    · let T := S.erase (z+2)
      have hT : ∀ p∈T, 2≤p ∧ p≤z+1 := by
        intro p hp
        obtain ⟨hne,hmem⟩ := mem_erase.mp hp
        have := hs p hmem
        omega
      obtain ⟨hl,hu⟩ := ih T hT
      have hs' : S=insert (z+2) T := (insert_erase h).symm
      have hne : z+2∉T := by simp [T]
      rw [hs',prod_insert hne,prod_insert hne]
      push_cast
      have hpos : (0:ℝ)<z+1 := by positivity
      have hpos' : (0:ℝ)<z+2 := by positivity
      constructor
      · calc
          _ = (1-((z:ℝ)+2)⁻¹)*(1/(z+1)) := by field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hl (by
            have h1 := (inv_le_one₀ hpos').2 (show 1≤(z:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) z])
            linarith)
      · calc
          _ ≤ (1+2*((z:ℝ)+2)⁻¹)*(z+2)^2 := by gcongr
          _ ≤ _ := by field_simp; nlinarith
    · obtain ⟨hl,hu⟩ := ih S (by
        intro p hp
        have := hs p hp
        have hh : p≠z+2 := by rintro rfl; exact h hp
        omega)
      push_cast
      constructor
      · exact (by gcongr <;> linarith : (1:ℝ)/(z+1+1)≤1/(z+1)) |>.trans hl
      · exact hu.trans (by gcongr <;> linarith)

noncomputable def inverseWeight (T : Finset ℕ) : ℝ := ∏ p∈T, (p:ℝ)⁻¹
noncomputable def signedWeight (T : Finset ℕ) : ℝ := (-1:ℝ)^T.card * inverseWeight T

lemma full_weight (S : Finset ℕ) :
    (∑ T∈S.powerset, signedWeight T) = ∏ p∈S, (1-(p:ℝ)⁻¹) := by
  simp only [sub_eq_add_neg,prod_one_add]
  apply sum_congr rfl
  intro T _
  simp [signedWeight,inverseWeight,Finset.prod_neg]

lemma weighted_abs (T : Finset ℕ) :
    |signedWeight T| = inverseWeight T := by
  rw [signedWeight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg]
  unfold inverseWeight
  positivity

lemma scale_weight (T : Finset ℕ) :
    2^T.card*inverseWeight T = ∏ p∈T, (2*(p:ℝ)⁻¹) := by
  simp [inverseWeight,Finset.prod_mul_distrib]

lemma sieve_tail (z r : ℕ) (S : Finset ℕ) (hS : ∀ p∈S, 2≤p ∧ p≤z+1) :
    (1:ℝ)/(z+1) - (z+2)^2/2^r ≤ ∑ T∈smallSets S r, signedWeight T := by
  let V := S.powerset.filter (fun T => ¬T.card≤r)
  have he : (∑ T∈V, signedWeight T)+(∑ T∈smallSets S r, signedWeight T) =
      ∑ T∈S.powerset, signedWeight T := sum_filter_not_add_sum_filter ..
  have htail : (∑ T∈V, signedWeight T) * 2^r ≤ (z+2:ℝ)^2 := calc
    _ = ∑ T∈V, signedWeight T * 2^r := by rw [sum_mul]
    _ ≤ ∑ T∈V, (∏ p∈T, (2*(p:ℝ)⁻¹)) := by
      apply sum_le_sum
      intro T hT
      have hh : r≤T.card := by have := (mem_filter.mp hT).2; omega
      rw [← scale_weight,mul_comm (2^T.card:ℝ)]
      apply mul_le_mul (le_abs_self _ |>.trans_eq (weighted_abs T)) (pow_le_pow_right₀ (by norm_num) hh) (by positivity)
      unfold inverseWeight
      positivity
    _ ≤ ∑ T∈S.powerset, (∏ p∈T, (2*(p:ℝ)⁻¹)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
    _ = ∏ p∈S, (1+2*(p:ℝ)⁻¹) := (prod_one_add _).symm
    _ ≤ _ := (euler_products z S hS).2
  have hlo := (euler_products z S hS).1
  have htail' := (le_div_iff₀ (by positivity)).2 htail
  rw [full_weight] at he
  linarith
end A234429

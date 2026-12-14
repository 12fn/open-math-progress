import R40
namespace A239428.Collision
open A239428.Sift
open Finset

theorem mean {K Y : ℕ} (hk : 1 ≤ K) (hy : K ≤ Y) (n : ℕ) :
    (∑ j ∈ range n, weight K Y (j+1)) ≤ n * (3:ℝ) := by
  apply le_trans (sum_le_sum fun _ _ => expand K Y _)
  rw [sum_comm]
  apply le_trans (sum_le_sum fun D h => component (n := n) (mem_powerset.mp h))
  rw [← mul_sum,← prod_one_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ p ∈ primes K Y, Real.exp ((K:ℝ)/p^2) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp ((K:ℝ)*∑ p ∈ primes K Y, 1/(p:ℝ)^2) := by
      rw [← Real.exp_sum,mul_sum]
      simp only [← mul_div_assoc,mul_one]
    _ ≤ Real.exp 1 := by
      rw [Real.exp_le_exp]
      have ht := mul_le_mul_of_nonneg_left (inverse_square hk hy) (Nat.cast_nonneg (α := ℝ) K)
      exact ht.trans (by have : (0:ℝ)<K := by positivity
                         field_simp;exact le_rfl)
    _ ≤ _ := by linarith only [Real.exp_one_lt_d9]

open scoped Classical in
noncomputable def bad (K Y n s : ℕ) :=
  ((range n).filter fun j => (2:ℝ)^(16*s) < weight K Y (j+1)).image (·+1)

theorem bad_count {K Y : ℕ} (hk : 1 ≤ K) (hy : K ≤ Y) (n s : ℕ) :
    (bad K Y n s).card * 2^(16*s) ≤ n*3 := by
  classical
  let D := (range n).filter fun j => (2:ℝ)^(16*s) < weight K Y (j+1)
  have h : (bad K Y n s).card ≤ D.card := card_image_le
  apply le_trans (Nat.mul_le_mul_right _ h)
  have hh := sum_le_sum (s := D) (fun j hj => (mem_filter.mp hj).2.le)
  rw [sum_const,nsmul_eq_mul] at hh
  have ht := hh.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun j _ _ => (positive _ _ _).le)).trans (mean hk hy n))
  exact_mod_cast ht

theorem not_bad {K Y n s d : ℕ} (hd : d ≤ n) (h : d ∉ bad K Y n s) :
    weight K Y d ≤ (2:ℝ)^(16*s) := by
  classical
  cases d with
  | zero =>
    simp only [weight,Nat.primeFactors_zero,inter_empty,prod_empty]
    exact one_le_pow₀ (by norm_num)
  | succ d =>
    by_contra! he
    exact h (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_range.mpr hd,he⟩,rfl⟩)
end A239428.Collision

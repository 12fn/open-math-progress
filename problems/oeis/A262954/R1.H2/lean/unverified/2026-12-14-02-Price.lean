import Product
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

open ArithmeticFunction SplitSieve

def price (p : ℕ) : ℝ := if p%8=5 then 3 else 1
def score (p : ℕ) := price p / p
def loss (p : ℕ) := score p * Real.log p
def main (p : ℕ) := 1.5*(Λ p/p)+0.5*(sign4 p*Λ p/p) -
  0.5*(Eight.symb true p*Λ p/p) - 0.5*(Eight.symb false p*Λ p/p)

theorem price_nn (p : ℕ) : 0 ≤ price p := by unfold price;split <;> norm_num

theorem main_ge (p : ℕ) : price p * Λ p / p ≤ main p := by
  have he : price p ≤ 1.5+0.5*sign4 p-0.5*Eight.symb true p-0.5*Eight.symb false p := by
    have h₁ : p%4=p%8%4 := by omega
    have h₂ := Nat.mod_lt p (by decide : 0 < 8)
    unfold price Eight.symb sign4
    rw [h₁]
    interval_cases (p%8) <;> norm_num
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he vonMangoldt_nonneg)
    (Nat.cast_nonneg p)).trans_eq (by unfold main;ring)

theorem log_upper (hn : 0<n) :
    ∑ p ∈ allP n, loss p ≤ 1.5 * Real.log n + 140 := by
  have hu : (∑ p ∈ allP n, loss p) ≤ ∑ p ∈ Icc 1 n, main p := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show allP n ⊆ Icc 1 n from filter_subset ..)
      (fun p _ _ => (div_nonneg (mul_nonneg (price_nn p) vonMangoldt_nonneg)
        (Nat.cast_nonneg _)).trans (main_ge p)))
    apply sum_le_sum
    intro p hp
    have h := main_ge p
    rw [vonMangoldt_apply_prime (mem_allP.mp hp).1] at h
    rwa [loss,score,div_mul_eq_mul_div]
  apply hu.trans
  unfold main
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum]
  have h₁ := abs_le.mp (Eight.twisted_le true hn)
  have h₂ := abs_le.mp (Eight.twisted_le false hn)
  have h₃ := abs_le.mp (twisted_le hn)
  unfold Eight.twisted at h₁ h₂
  unfold twisted at h₃
  linarith only [mertens_le hn,h₁,h₂,h₃]

theorem change (hx : 0<x) (h : x≤y) (ht : t ≤ 1.5*x+140) :
    t*(1/x - 1/y) ≤ 1.5*(Real.log y - Real.log x)+140*(1/x-1/y) := by
  have hy := hx.trans_le h
  have hv := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hv
  have he : x*(1/x - 1/y) = 1 - x/y := by field_simp
  have hm := mul_le_mul_of_nonneg_right ht
    (sub_nonneg.mpr (one_div_le_one_div_of_le hx h))
  linarith only [hm,he,hv]

theorem jump (f : ℕ → ℝ) (hn : 1≤n) :
    ∑ p ∈ allP (n+1), f p = (∑ p ∈ allP n, f p) + if (n+1).Prime then f (n+1) else 0 := by
  by_cases h : (n+1).Prime
  · have hh : allP (n+1) = insert (n+1) (allP n) := by
      ext p
      simp only [mem_allP,mem_insert]
      have : p=n+1 → p.Prime := fun e => e.symm ▸ h
      by_cases ht : p.Prime <;> simp [ht] at this ⊢ <;> omega
    rw [hh,sum_insert (by simp [mem_allP]),if_pos h,add_comm]
  · have hh : allP (n+1) = allP n := by
      ext p
      simp only [mem_allP]
      have : p.Prime → p≠n+1 := fun hp e => h (e ▸ hp)
      by_cases ht : p.Prime <;> simp [ht] at this ⊢ <;> omega
    rw [hh,if_neg h,add_zero]
end
end A262954.Typical

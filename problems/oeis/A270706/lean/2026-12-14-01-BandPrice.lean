import Comparing
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def price (L : ℝ) (p : ℕ) := 1-log p/L

lemma log_price {L : ℝ} (hL : 0 < L) {s : Finset ℕ} (hs : ∀ p ∈ s, Inert p) :
    2*∑ p ∈ s, price L p/p ≤ log (U L s / V L s) := by
  have hw (p) (hp : p ∈ s) : w L p < 1 := by
    have h1 := (hs p hp).1
    exact (w_le hL h1.pos).trans_lt
      ((div_lt_one (by exact_mod_cast h1.pos)).mpr (by exact_mod_cast h1.one_lt))
  rw [U,V,←Finset.prod_div_distrib,Real.log_prod (fun p hp =>
    div_ne_zero (by have := w_nn L p;linarith) (by linarith [hw p hp])),mul_sum]
  apply sum_le_sum
  intro p hp
  have h1 := Real.sum_range_le_log_div (w_nn L p) (hw p hp) 1
  norm_num at h1
  have h2 : price L p / p ≤ w L p := by
    unfold price w taper
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(log p/L))]
  linarith

lemma exp_small {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1/2) :
    exp x ≤ 1+2*x := by
  apply (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith

lemma normalize_ratio {L u : ℝ} (hL : 9 ≤ L) (hu : 1 ≤ u) (hl : u ≤ L/2) :
    (400/297) * (L+2) * exp (u/L) / u ≤ (400/297)*(L/u+2+2+4/9) := by
  have hu0 : 0 < u := by linarith
  have hl0 : 0 < L := by linarith
  have h1 := exp_small (show 0 ≤ u/L by positivity)
    ((div_le_iff₀ hl0).mpr (by linarith))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ (400/297)*(L+2))) hu0.le).trans
  have h2 : 2/u ≤ 2 := (div_le_iff₀ hu0).mpr (by linarith)
  have h3 : 4/L ≤ 4/9 := (div_le_iff₀ hl0).mpr (by linarith)
  rw [show (400/297)*(L+2)*(1+2*(u/L))/u = (400/297)*(L/u+2/u+2+4/L) by field_simp;ring]
  linarith

lemma exp_full : (400/297:ℝ)*(280+2+2+4/9) ≤ exp (119/20) := by
  rw [show (119/20:ℝ)=↑(6:ℕ)*1+(-(1/20)) by norm_num,exp_add,exp_nat_mul]
  have he : (271828/100000:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by norm_num) he 6)
    (Real.add_one_le_exp _) (by norm_num) (by positivity))
  norm_num

lemma exp_short : (400/297:ℝ)*(40+2+2+4/9) ≤ exp (9/2) := by
  rw [show (9/2:ℝ)=↑(4:ℕ)*1+1/2 by norm_num,exp_add,exp_nat_mul]
  have he : (27/10:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by norm_num) he 4)
    (Real.add_one_le_exp _) (by norm_num) (by positivity))
  norm_num


theorem annulus {L : ℝ} (hL : 9 ≤ L) {z : ℕ} (hz : 7 ≤ z)
    (hl : L/280 ≤ log z) (hu : log z ≤ L/2)
    {s : Finset ℕ} (hs : ∀ p ∈ s, Inert p ∧ z ≤ p) :
    2*∑ p ∈ s, price L p/p ≤ if L < 40 then 9/2 else 119/20 := by
  have hl0 : 0 < L := by linarith
  have h1 := log_large hz
  have ha (p : ℕ) (h : p ∈ s) := (hs p h).1
  have h := (ratio hl0 (by omega : 1 < z) hs).trans (normalize_ratio hL h1 hu)
  apply (log_price hl0 ha).trans
  rw [Real.log_le_iff_le_exp (div_pos (U_pos ..) (V_pos hl0 ha))]
  apply h.trans
  split
  · apply le_trans _ exp_short
    have : L/log z ≤ 40 := (div_le_iff₀ (by linarith : 0 < log z)).mpr (by linarith)
    linarith
  · apply le_trans _ exp_full
    have : L/log z ≤ 280 := (div_le_iff₀ (by linarith : 0 < log z)).mpr (by linarith)
    linarith

end
end A270706.Interval

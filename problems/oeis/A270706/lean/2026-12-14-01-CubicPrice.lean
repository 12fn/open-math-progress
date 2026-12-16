import TwinSieve
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma price_late {u : ℝ} (hu : 72/100 ≤ u) (h1 : u ≤ 1) :
    (2*((693/1000)/(1.48-u))^3)*(1-u) ≤ exp (-u) := by
  let v := 1-u
  have hv : 0 ≤ v := by unfold v;linarith
  have hv1 : v ≤ 1 := by unfold v;linarith
  have hp : 0 < 1.48-u := by linarith
  have h2 : 2*(693/1000)^3*v*2.72 ≤ (v+0.48)^3*(1+v) := by
    nlinarith [sq_nonneg (v^2),sq_nonneg (v-0.18),mul_nonneg (sq_nonneg (v-0.18)) hv]
  have h3 : 1+v ≤ exp (-u)*2.72 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9] :
      exp 1 ≤ 2.72) (exp_pos (-u)).le)
    rw [←exp_add,show -u+1=v by unfold v;ring,add_comm]
    exact add_one_le_exp v
  rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [show 1.48-u = v+0.48 by unfold v;ring]
  change 2*(693/1000)^3*v ≤ _
  linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (v+0.48)^3)]

lemma early_power {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (h : u ≤ 72/100)
    (he : x ≤ (693/1000)/(1.48-u)) :
    x^15*(1-u) ≤ 3/4000 + u^2/4 := by
  have ha {a : ℝ} (hl : u ≤ a) (hh : a < 1.48) :
      x^15 ≤ ((693/1000)/(1.48-a))^15 :=
    pow_le_pow_left₀ hx (he.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith)
      (by linarith))) _
  by_cases h1 : u ≤ 0.34
  · have h2 := ha h1 (by norm_num)
    norm_num at h2
    nlinarith [pow_nonneg hx 15]
  by_cases h2 : u ≤ 0.57
  · have h3 := ha h2 (by norm_num)
    norm_num at h3
    nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1-u by linarith)]
  by_cases h3 : u ≤ 0.67
  · have h4 := ha h3 (by norm_num)
    norm_num at h4
    nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1-u by linarith)]
  have h4 := ha h (by norm_num)
  norm_num at h4
  nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1-u by linarith)]


lemma price_combined {a T x u : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (h1 : u ≤ 1) (he : x ≤ (693/1000)/(1.48-u)) (ha : Ready a T x) :
    a*(1-u) ≤ T*(1.002*exp (-u)) := by
  by_cases h : u ≤ 72/100
  · have h2 : (1-u/2)^2 ≤ exp (-u) := by
      rw [show -u = ↑(2:ℕ)*(-(u/2)) by push_cast;ring,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(u/2))]) _
    have h3 : (1+x^15)*(1-u) ≤ 1.002*exp (-u) := by
      nlinarith [early_power hx hu h he,show 0.4 ≤ (1-u/2)^2 by nlinarith]
    have h4 := mul_le_mul_of_nonneg_left h3 hT
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp ha.1).2 (by linarith : 0 ≤ 1-u)]
  have h9 : 9/10 ≤ (693/1000)/(1.48-u) := by
    rw [le_div_iff₀ (by linarith : 0 < 1.48-u)]
    linarith
  apply (mul_le_mul_of_nonneg_right (upper hT hx h9 he ha) (sub_nonneg.mpr h1)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((price_late (le_of_not_ge h) h1).trans
    (le_mul_of_one_le_left (exp_pos _).le (by norm_num))) hT

end
end A270706.Refine

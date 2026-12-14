import SRRange
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set
noncomputable def taK (T u : ℝ) : ℝ :=
  ∫ s in Ioc (0:ℝ) T, (T-s)*Real.cos (s*u)

lemma taK_eq {T : ℝ} (h : 0≤T) (u : ℝ) :
    taK T u*u^2 = 1-Real.cos (T*u) := by
  rw [taK,← intervalIntegral.integral_of_le h,← intervalIntegral.integral_mul_const]
  let F := fun s => (T-s)*Real.sin (s*u)*u-Real.cos (s*u)
  have hd : ∀ s ∈ uIcc 0 T, HasDerivAt F ((T-s)*Real.cos (s*u)*u^2) s := by
    intro s _
    have h1 := (hasDerivAt_id' s).mul_const u
    have h2 := (hasDerivAt_const s T).sub (hasDerivAt_id' s)
    convert! ((h2.mul h1.sin).mul_const u).sub h1.cos using 1
    simp only [Pi.sub_apply];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable;fun_prop)]
  simp [F];ring

lemma taK_zero {T : ℝ} (h : 0≤T) : taK T 0=T^2/2 := by
  rw [taK,← intervalIntegral.integral_of_le h]
  simp only [mul_zero,Real.cos_zero,mul_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun s : ℝ => s) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id]
  simp;ring

lemma taK_nonneg {T : ℝ} (h : 0≤T) (u : ℝ) : 0 ≤ taK T u := by
  by_cases hu : u=0
  · rw [hu,taK_zero h];positivity
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero hu)
  rw [taK_eq h]; exact sub_nonneg.mpr (Real.cos_le_one _)

lemma taK_le {T : ℝ} (h : 0≤T) (u : ℝ) : taK T u ≤ T^2 := by
  by_cases hu : u=0
  · rw [hu,taK_zero h];nlinarith
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hu)).mp
  rw [taK_eq h]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x:=T*u),sq_nonneg (T*u)]

lemma taK_ge {T u : ℝ} (ht : 0<T) (h : |u|≤1/T) : T^2/4 ≤ taK T u := by
  by_cases hu : u=0
  · rw [hu,taK_zero ht.le];nlinarith
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hu)).mp
  rw [taK_eq ht.le]
  have h1 : |T*u|≤1 := by
    rw [abs_mul,abs_of_pos ht,mul_comm]
    exact (le_div_iff₀ ht).mp h
  have h2 : |T*u|^4 ≤ |T*u|^2 := pow_le_pow_of_le_one (abs_nonneg _) h1 (by decide)
  rw [sq_abs] at h2
  linarith only [h2,(abs_le.mp (Real.cos_bound h1)).2,sq_nonneg (T*u)]

lemma taK_one (u : ℝ) : taK 1 u ≤ 4*(1+u^2)⁻¹ := by
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add,mul_one,taK_eq (by norm_num)]
  simp only [one_mul]
  linarith [Real.neg_one_le_cos u,taK_le (by norm_num : (0:ℝ) ≤ 1) u]

lemma taK_tail {T d u : ℝ} (ht : 0≤T) (hd : 0<d) (hu : d≤|u|) :
    taK T u ≤ (1+Real.pi/d)^2*(taK 1 u+taK 1 (u+Real.pi)) := by
  have h1 : |u+Real.pi| ≤ (1+Real.pi/d)*|u| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos Real.pi_pos,add_mul,one_mul]
    exact add_le_add_right (by rw [div_mul_eq_mul_div,le_div_iff₀ hd];gcongr) _
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs,mul_pow,sq_abs] at h2
  have h3 : u^2 ≤ (1+Real.pi/d)^2*u^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by simp [div_nonneg Real.pi_pos.le hd.le]))
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (abs_pos.mp (hd.trans_le hu)))).mp
  rw [taK_eq ht]
  have h4 := mul_le_mul_of_nonneg_left h2 (taK_nonneg (by norm_num : (0:ℝ)≤1) (u+Real.pi))
  have h5 := mul_le_mul_of_nonneg_left h3 (taK_nonneg (by norm_num : (0:ℝ)≤1) u)
  rw [taK_eq (by norm_num),one_mul,Real.cos_add_pi] at h4
  rw [taK_eq (by norm_num),one_mul] at h5
  linarith only [h4,h5,Real.neg_one_le_cos (T*u)]

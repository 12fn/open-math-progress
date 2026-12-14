import SRCompare
open Finset OMA.S_oeis_a268298
namespace A268298

lemma sr_slope {p z : ℝ} (hp : 256 ≤ p) (hz : p-3 ≤ z) (hz' : z<p) :
    4 ≤ entSlope 1 p 1 z := by
  have hz0 : 0<z := by linarith
  have h1 := Real.log_le_log (show 0 < p*z-1 by nlinarith) (show p*z-1 ≤ p*z by linarith)
  have h2 := mul_nonneg (by linarith : 0 ≤ p) (sub_nonneg.mpr h1)
  have h3 := Real.log_le_log (show 0 < (2:ℝ)^6*(p-z) by exact mul_pos (by norm_num) (sub_pos.mpr hz'))
    (show (2:ℝ)^6*(p-z) ≤ z by linarith)
  rw [Real.log_mul (by norm_num) (sub_pos.mpr hz').ne',Real.log_pow] at h3
  simp only [entSlope,one_mul,mul_one]
  norm_num at h3
  linarith only [h2,h3,Real.log_two_gt_d9]

lemma sr_slope_diff {p x y : ℝ} (hp : 256 ≤ p) (hx : p-3 ≤ x) (hxy : x<y)
    (hy : y<p) : 4*(y-x) ≤ entDiff 1 p 1 y - entDiff 1 p 1 x := by
  have hd : ∀ z ∈ Set.Icc x y, HasDerivAt (entDiff 1 p 1) (entSlope 1 p 1 z) z := by
    rintro z ⟨hu,hv⟩
    apply entDiff_deriv (by norm_num) (by norm_num) (by linarith)
    linarith
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (entDiff 1 p 1) hxy
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  rw [(hd z (Set.Ioo_subset_Icc_self hz)).deriv] at he
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp
    ((sr_slope hp (hx.trans hz.1.le) (hz.2.trans hy)).trans_eq he)

lemma sr_slope_abs {p x y : ℝ} (hp : 256 ≤ p) (hx : p-3 ≤ x) (hx' : x<p)
    (hy : p-3 ≤ y) (hy' : y<p) :
    4*|y-x| ≤ |entDiff 1 p 1 y| + |entDiff 1 p 1 x| := by
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact (sr_slope_diff hp hx h hy').trans ((le_abs_self _).trans (abs_sub _ _))
  · rw [sub_self,abs_zero,mul_zero];positivity
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h),add_comm]
    exact (sr_slope_diff hp hy h hx').trans ((le_abs_self _).trans (abs_sub _ _))

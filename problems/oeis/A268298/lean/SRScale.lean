import SRSlope
open Finset OMA.S_oeis_a268298
namespace A268298

lemma sr_ent_div {p x y : ℝ} (hx : 0<x) (hy : x<y) (hp : y<p*x) :
    x*|entDiff 1 p 1 (y/x)| = |entDiff 1 p x y| := by
  have h := ent_diff_scale (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
    (show 1<y/x by exact (lt_div_iff₀ hx).mpr (by simpa))
    (show 1*(y/x)<p*1 by simpa using (div_lt_iff₀ hx).mpr hp) hx
  rw [mul_one,mul_div_cancel₀ y hx.ne'] at h
  rw [h,abs_mul,abs_of_pos hx]

lemma sr_scale {p t q x y : ℝ} (hp : 256 ≤ p) (hx : 0<x)
    (hy : (p-3)*x ≤ y) (hy' : y<p*x) (ht : 0<t)
    (hq : (p-3)*t ≤ q) (hq' : q<p*t) :
    4*|x*q-t*y| ≤ x*|entDiff 1 p t q| + t*|entDiff 1 p x y| := by
  have h := sr_slope_abs hp ((le_div_iff₀ hx).mpr hy) ((div_lt_iff₀ hx).mpr hy')
    ((le_div_iff₀ ht).mpr hq) ((div_lt_iff₀ ht).mpr hq')
  rw [← sr_ent_div ht (by nlinarith) hq',← sr_ent_div hx (by nlinarith) hy']
  have he : x*q-t*y=x*t*(q/t-y/x) := by field_simp
  rw [he,abs_mul,abs_of_pos (mul_pos hx ht)]
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos hx ht).le]

lemma sr_log_small {p t q : ℕ} (hp : p ≤ 347) (hp' : 256 ≤ p) (ht : 0<t)
    (hq : 0<q) (hq' : q<p*t) (hu : t ≤ 177147) :
    Real.log (2*(t*p*q:ℕ):ℝ) ≤ 38 := by
  have h : 2*(t*p*q) ≤ (2:ℕ)^54 := by
    calc
      _ ≤ 2*(177147*347*(347*177147)) := by gcongr;exact hq'.le.trans (by gcongr)
      _ ≤ _ := by decide
  have h' : 2*(t*p*q:ℕ) ≤ (2:ℝ)^54 := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hl
  norm_num at hl ⊢
  linarith [Real.log_two_lt_d9]

lemma sr_log_large {p t q : ℕ} (hp : p ≤ 347) (hp' : 256 ≤ p)
    (hq : 0<q) (hq' : q<p*t) (hu : 177147 ≤ t) :
    4000*Real.log (2*(t*p*q:ℕ):ℝ) ≤ t := by
  have ht : (177147:ℝ) ≤ t := by exact_mod_cast hu
  have h : 2*(t*p*q:ℕ) ≤ (2:ℝ)^54*((t:ℝ)/177147)^2 := by
    have hk : (2:ℕ)*(t*p*q) ≤ 2*(t*347*(347*t)) := by gcongr;exact hq'.le.trans (by gcongr)
    have hv : (2:ℝ)*(t*p*q:ℕ) ≤ 2*((t:ℝ)*347*(347*t)) := by exact_mod_cast hk
    exact hv.trans (by nlinarith [sq_nonneg (t:ℝ)])
  have hl := Real.log_le_log (by positivity) h
  conv_rhs at hl => rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num at hl ⊢
  linarith [Real.log_two_lt_d9,Real.log_le_sub_one_of_pos (by positivity : 0<(t:ℝ)/177147)]

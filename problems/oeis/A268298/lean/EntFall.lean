import EntWidth
open Finset OMA.S_oeis_a268298
namespace A268298


lemma ent_log_drop {x y u v : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hu : 0 < u) (hv : 0 < v)
    (hv1 : v ≤ 1) (hne : 0 ≤ x*(1-u)-y*(1-v)) :
    x*Real.log u - y*Real.log v ≤ -(x*(1-u)-y*(1-v)) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have h2 := Real.log_le_sub_one_of_pos (div_pos one_pos hv)
  rw [Real.log_div hu.ne' hv.ne'] at h1
  rw [Real.log_div one_ne_zero hv.ne',Real.log_one] at h2
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 hx.le)
    (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hxy))
  have hh : x*(u/v-1)+(y-x)*(1/v-1) ≤ -(x*(1-u)-y*(1-v)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hv1 hne]
  linarith

lemma ent_fall {g h x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x < y)
    (hgy : g*y < h*x) (hs : h ≤ 36*g*(y-x)) :
    ∃ d : ℝ, HasDerivAt (fun z => entDiff g z x y) d h ∧ d ≤ -(1/36:ℝ) := by
  have hy := hx.trans hxy
  have hh : 0 < h := pos_of_mul_pos_left ((mul_pos hg hy).trans hgy) hx.le
  have h' := (mul_le_mul_of_nonneg_left hxy.le hg.le).trans_lt
    (hgy.trans_le (mul_le_mul_of_nonneg_left hxy.le hh.le))
  have h1 := binEntropy_deriv (hasDerivAt_const h (g*x)) ((hasDerivAt_id' h).mul_const y) (mul_pos hg hx) h'
  have h2 := binEntropy_deriv (hasDerivAt_const h (g*y)) ((hasDerivAt_id' h).mul_const x) (mul_pos hg hy) hgy
  refine ⟨_,h1.sub h2,?_⟩
  have he : x*(1-(h*x-g*y)/(h*x))-y*(1-(h*y-g*x)/(h*y)) = g*(y-x)/h := by
    field_simp;ring
  have hd : (1:ℝ)/36 ≤ g*(y-x)/h := by rw [div_le_div_iff₀ (by norm_num) hh];linarith
  have hl := ent_log_drop hx hxy.le (div_pos (sub_pos.mpr hgy) (mul_pos hh hx))
    (div_pos (sub_pos.mpr h') (mul_pos hh hy))
    ((div_le_one (mul_pos hh hy)).mpr (by nlinarith)) (by rw [he];linarith)
  rw [he,Real.log_div (sub_pos.mpr hgy).ne' (mul_pos hh hx).ne',
    Real.log_div (sub_pos.mpr h').ne' (mul_pos hh hy).ne'] at hl
  linarith


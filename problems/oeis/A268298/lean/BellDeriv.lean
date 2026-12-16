import TriNeed
open Finset OMA.S_oeis_a268298
namespace A268298


noncomputable def bell (P z : ℝ) := binEntropy z (P/z)
noncomputable def bellSlope (u : ℝ) := u*(Real.log (u-1)-Real.log u)+Real.log (u-1)

lemma bell_slope_deriv {u : ℝ} (hu : 1<u) :
    ∃ d, HasDerivAt bellSlope d u ∧ 1/u ≤ d := by
  have hu' : 0 < u := by linarith
  have hv : 0 < u-1 := by linarith
  have hid := hasDerivAt_id' u
  have h1 := (hid.sub_const 1).log hv.ne'
  have h2 := hid.log hu'.ne'
  refine ⟨_,(hid.mul (h1.sub h2)).add h1,?_⟩
  simp only [Pi.sub_apply]
  have h := Real.log_le_sub_one_of_pos (div_pos hu' hv)
  rw [Real.log_div hu'.ne' hv.ne'] at h
  have h3 : 1/u ≤ 1/(u-1) := one_div_le_one_div_of_le hv (by linarith)
  have h4 : u*(1/(u-1)-1/u)=u/(u-1)-1 := by field_simp
  linarith

lemma bell_deriv {P z : ℝ} (hz : 0 < z) (hp : z^2 < P) :
    HasDerivAt (bell P) (bellSlope (P/z^2)) z := by
  have hP : 0 < P := by nlinarith
  have hu : 0 < P/z^2-1 := sub_pos.mpr ((one_lt_div (by positivity : 0<z^2)).mpr hp)
  have h1 := (hasDerivAt_const z P).div (hasDerivAt_id' z) hz.ne'
  have hh := binEntropy_deriv (hasDerivAt_id' z) h1 hz ((lt_div_iff₀ hz).mpr (by nlinarith))
  have hr : P/z = P/z^2*z := by field_simp
  have hs : P/z-z = (P/z^2-1)*z := by field_simp
  convert! hh using 1
  unfold bellSlope
  simp only [Pi.div_apply]
  rw [hs,hr,Real.log_mul (by positivity) hz.ne',Real.log_mul hu.ne' hz.ne']
  ring


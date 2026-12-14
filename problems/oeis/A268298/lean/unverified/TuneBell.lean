import BellMain
open Finset OMA.S_oeis_a268298
namespace A268298


lemma bell_gap {u v : ℝ} (hu : 1<u) (huv : u ≤ v) (hv : v ≤ 36) :
    v-u ≤ 36*(bellSlope v - bellSlope u) := by
  by_cases he : u=v
  · subst v; simp
  have h (z : ℝ) (hz : z ∈ Set.Icc u v) := bell_slope_deriv (hu.trans_le hz.1)
  have hc : ContinuousOn bellSlope (Set.Icc u v) := fun z hz => by
    obtain ⟨_,hd,_⟩ := h z hz
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hd⟩ := exists_deriv_eq_slope _ (lt_of_le_of_ne huv he) hc (by
    intro z hz
    obtain ⟨_,hh,_⟩ := h z (Set.Ioo_subset_Icc_self hz)
    exact hh.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hh,hd'⟩ := h z (Set.Ioo_subset_Icc_self hz)
  rw [hh.deriv] at hd
  have hz' := hu.trans hz.1
  have hd'' := (one_div_le_one_div_of_le (by linarith : 0<z) (hz.2.le.trans hv)).trans hd'
  rw [hd,le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne huv he) : 0<v-u)] at hd''
  linarith

lemma bell_negative {u : ℝ} (hu : 1<u) (hu' : u ≤ 2) : bellSlope u ≤ -1 := by
  have hp : 0<u := by linarith
  have hm : 0<u-1 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hm hp)
  rw [Real.log_div hm.ne' hp.ne'] at h1
  have hh := mul_le_mul_of_nonneg_left h1 hp.le
  rw [mul_sub _ (_/_) _,mul_div_cancel₀ _ hp.ne'] at hh
  unfold bellSlope
  linarith [Real.log_le_sub_one_of_pos hm]

lemma tune_start {g h x : ℝ} (hg : 0<g) (hh : g<h) (hx : 0<x) :
    entSlope g h x x = -(g * bellSlope (h/g)) := by
  have hh' := hg.trans hh
  have hp := sub_pos.mpr hh
  unfold entSlope bellSlope
  rw [← sub_mul,show h/g-1=(h-g)/g by field_simp,Real.log_mul hh'.ne' hx.ne',Real.log_mul hp.ne' hx.ne',
    Real.log_mul hg.ne' hx.ne', Real.log_div hp.ne' hg.ne',Real.log_div hh'.ne' hg.ne']
  field_simp
  ring


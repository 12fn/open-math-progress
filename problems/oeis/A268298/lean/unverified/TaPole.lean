import TaAux
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

noncomputable def taPole (T X σ : ℝ) : ℂ :=
  ∫ s in Set.Ioc (0:ℝ) T, taWave T X s * (1/((σ:ℂ)+s*Complex.I))

noncomputable def taTwo (T X σ s x : ℝ) : ℂ :=
  taWave T X s * Complex.exp (-((σ:ℂ)+s*Complex.I)*x)

lemma taTwo_norm (T X σ s x : ℝ) :
    ‖taTwo T X σ s x‖ = |T-s| * Real.exp (-σ*x) := by
  rw [taTwo,norm_mul,taWave_norm,Complex.norm_exp]
  simp

lemma taTwo_re (T X σ s x : ℝ) :
    (taTwo T X σ s x).re = Real.exp (-σ*x) * ((T-s)*Real.cos (s*(X-x))) := by
  have he : taTwo T X σ s x = ↑(Real.exp (-σ*x))*taWave T (X-x) s := by
    rw [taTwo,taWave,taWave,Complex.ofReal_exp]
    rw [mul_right_comm,←Complex.exp_add,← mul_assoc,←Complex.exp_add]
    push_cast
    ring_nf
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,taWave_re]

lemma taTwo_int (T X : ℝ) {σ : ℝ} (hs : 0<σ) :
    Integrable (Function.uncurry (taTwo T X σ))
      ((volume.restrict (Set.Ioc (0:ℝ) T)).prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
  have hi : IntegrableOn (fun s => |T-s|) (Set.Ioc (0:ℝ) T) :=
    (show Continuous (fun s => |T-s|) by fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  apply (hi.mul_prod (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0)).mono'
    (show Continuous (Function.uncurry (taTwo T X σ)) by unfold Function.uncurry taTwo taWave;fun_prop).aestronglyMeasurable
  filter_upwards with z
  exact (taTwo_norm T X σ z.1 z.2).le

lemma taTwo_inner (T X s : ℝ) {σ : ℝ} (hs : 0<σ) :
    (∫ x in Set.Ioi (0:ℝ), taTwo T X σ s x) =
      taWave T X s * (1/((σ:ℂ)+s*Complex.I)) := by
  have hh : (-((σ:ℂ)+s*Complex.I)).re < 0 := by simpa
  unfold taTwo
  rw [integral_const_mul,integral_exp_mul_complex_Ioi hh]
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq]

lemma taPole_eq (T X : ℝ) {σ : ℝ} (hs : 0<σ) :
    (taPole T X σ).re = ∫ x in Set.Ioi (0:ℝ), Real.exp (-σ*x)*taK T (X-x) := by
  have hi := taTwo_int T X hs
  have h : taPole T X σ = ∫ s in Set.Ioc (0:ℝ) T, ∫ x in Set.Ioi (0:ℝ), taTwo T X σ s x := by
    simp only [taTwo_inner T X _ hs,taPole]
  rw [h,integral_integral_swap (f:=taTwo T X σ) hi]
  change Complex.reCLM _ = _
  have hswap := hi.integral_prod_right
  simp only [Function.uncurry_apply_pair] at hswap
  rw [←Complex.reCLM.integral_comp_comm hswap]
  apply integral_congr_ae
  filter_upwards with x
  have hj : IntegrableOn (fun s => taTwo T X σ s x) (Set.Ioc (0:ℝ) T) :=
    (show Continuous (fun s => taTwo T X σ s x) by unfold taTwo taWave;fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  change Complex.reCLM (∫ s in Set.Ioc (0:ℝ) T, taTwo T X σ s x) = _
  rw [←Complex.reCLM.integral_comp_comm hj,taK,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s using taTwo_re T X σ s x

import TaKernel
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

noncomputable def taWave (T X s : ℝ) : ℂ :=
  Complex.exp (↑(s*X)*Complex.I) * ↑(T-s)

lemma taWave_cont (T X : ℝ) : Continuous (taWave T X) := by unfold taWave;fun_prop

lemma taWave_norm (T X s : ℝ) : ‖taWave T X s‖ = |T-s| := by
  rw [taWave,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

lemma taWave_re (T X s : ℝ) : (taWave T X s).re = (T-s)*Real.cos (s*X) := by
  rw [taWave,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im, mul_zero,sub_zero,
    Complex.exp_ofReal_mul_I_re,mul_comm]

lemma taWave_RL (T : ℝ) (f : ℝ → ℂ) :
    Tendsto (fun X => ∫ s in Set.Ioc (0:ℝ) T, taWave T X s * f s) atTop (𝓝 0) := by
  let g : ℝ → ℂ := (Set.Ioc (0:ℝ) T).indicator (fun s => ↑(T-s)*f s)
  have h1 : Tendsto (fun X : ℝ => -(X/(2*Real.pi))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity : (0:ℝ)<2*Real.pi))).mono_right
      atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp h1).congr' ?_
  filter_upwards with X
  simp only [Function.comp_apply]
  rw [←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with s
  simp only [g,Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,taWave]
  rw [show 2*Real.pi*-(s*-(X/(2*Real.pi))) = s*X by field_simp]
  by_cases hs : s ∈ Set.Ioc 0 T <;> simp [hs,mul_assoc]

lemma taK_cont (T : ℝ) : Continuous (taK T) := by
  change Continuous (fun u : ℝ => ∫ s in Set.Ioc (0:ℝ) T, (T-s)*Real.cos (s*u))
  simp only [←integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous
    (f:=fun u s : ℝ => (T-s)*Real.cos (s*u)) (by unfold Function.uncurry;fun_prop) isCompact_Icc

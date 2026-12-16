import TaSeries
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma taAux_cont_s (σ : ℝ) : Continuous (taAux σ) := by
  have h := ta_cont_aux.comp (continuous_const.prodMk continuous_id' : Continuous (fun s : ℝ => (σ,s)))
  simp only [Function.comp_def, Function.uncurry_apply_pair] at h
  exact h

lemma taPole_cont (T X : ℝ) {σ : ℝ} (hs : 0<σ) :
    Continuous (fun s : ℝ => taWave T X s * (1/((σ:ℂ)+s*Complex.I))) := by
  apply (taWave_cont T X).mul
  apply continuous_const.div (by fun_prop)
  intro s he
  have h := congrArg Complex.re he
  simp [hs.ne'] at h

lemma ta_wave_sum (T X : ℝ) {σ : ℝ} (hs : 0<σ) :
    HasSum (fun n : ℕ => (taCoef σ n:ℂ) *
       (∫ s in Set.Ioc (0:ℝ) T, taWave T (X-Real.log n) s))
      (taErr T X σ + taPole T X σ) := by
  let f := fun (n : ℕ) (s : ℝ) => (taCoef σ n:ℂ) * taWave T (X-Real.log n) s
  have hi : ∀ n, IntegrableOn (f n) (Set.Ioc 0 T) := fun n =>
    (continuous_const.mul (taWave_cont _ _)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hj : Summable (fun n => ∫ s in Set.Ioc (0:ℝ) T, ‖f n s‖) := by
    refine ((ta_sum_coef hs).mul_right (∫ s in Set.Ioc (0:ℝ) T, |T-s|)).congr ?_
    intro n
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (taCoef_nonneg σ n),
      taWave_norm,integral_const_mul]
  have h := hasSum_integral_of_summable_integral_norm (F:=f) hi hj
  simp only [f,integral_const_mul] at h
  convert! h using 1
  rw [taErr,taPole,←integral_add
    ((show Continuous (fun s => taWave T X s * taAux σ s) from (taWave_cont T X).mul (taAux_cont_s σ)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((taPole_cont _ _ hs).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
  apply integral_congr_ae
  filter_upwards with s
  rw [←mul_add,←ta_series_aux hs, LSeries,←tsum_mul_left]
  exact tsum_congr (ta_term_wave T X σ s)

lemma ta_mass (T X : ℝ) {σ : ℝ} (hs : 0<σ) :
    HasSum (fun n : ℕ => taCoef σ n * taK T (X-Real.log n))
      ((taErr T X σ).re+(taPole T X σ).re) := by
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ta_wave_integral,Complex.add_re] using Complex.hasSum_re (ta_wave_sum T X hs)

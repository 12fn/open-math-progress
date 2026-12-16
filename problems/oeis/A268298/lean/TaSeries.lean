import TaBounds
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

noncomputable def taL (n : ℕ) : ℂ := ↑(vonMangoldt.residueClass (1 : ZMod 1) n)

noncomputable def taCoef (σ : ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else vonMangoldt.residueClass (1 : ZMod 1) n/(n:ℝ)^(1+σ)

lemma taCoef_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ taCoef σ n := by
  unfold taCoef
  split
  · exact le_rfl
  exact div_nonneg (vonMangoldt.residueClass_nonneg _ _) (by positivity)

lemma ta_sum {σ : ℝ} (hs : 0<σ) (s : ℝ) :
    Summable (LSeries.term taL (taArg σ s)) := by
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  apply lt_of_le_of_lt (vonMangoldt.abscissaOfAbsConv_residueClass_le_one (1:ZMod 1))
  norm_cast
  simpa [taArg] using hs

lemma ta_sum_coef {σ : ℝ} (hs : 0<σ) : Summable (taCoef σ) := by
  refine (ta_sum hs 0).norm.congr ?_
  intro n
  rw [LSeries.norm_term_eq,taCoef,taL,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (vonMangoldt.residueClass_nonneg _ _)]
  simp [taArg]

lemma ta_term (σ s : ℝ) (n : ℕ) : LSeries.term taL (taArg σ s) n =
    (taCoef σ n:ℂ) * Complex.exp (-(↑(s*Real.log n)*Complex.I)) := by
  by_cases hn : n=0
  · simp [hn,taCoef]
  have hn0 : (n:ℂ)≠0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn,taL,taCoef,if_neg hn,Complex.ofReal_div,
    Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast,
    Complex.cpow_def_of_ne_zero hn0,Complex.cpow_def_of_ne_zero hn0,
    div_eq_mul_inv,div_eq_mul_inv,←Complex.exp_neg,←Complex.exp_neg,mul_assoc,←Complex.exp_add,
    Complex.ofReal_mul,Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast]
  unfold taArg
  push_cast
  ring_nf

lemma ta_term_wave (T X σ s : ℝ) (n : ℕ) :
    taWave T X s * LSeries.term taL (taArg σ s) n =
      ↑(taCoef σ n)*taWave T (X-Real.log n) s := by
  rw [ta_term,taWave,taWave,show s*(X-Real.log n)=s*X-s*Real.log n by ring,
    Complex.ofReal_sub,Complex.ofReal_sub,sub_mul,sub_eq_add_neg,sub_eq_add_neg,Complex.exp_add]
  ring

lemma ta_series_aux {σ : ℝ} (hs : 0<σ) (s : ℝ) :
    LSeries taL (taArg σ s) = taAux σ s + 1/((σ:ℂ)+s*Complex.I) := by
  rw [taAux,max_eq_left hs.le,
    vonMangoldt.eqOn_LFunctionResidueClassAux (isUnit_one (M:=ZMod 1))
      (show taArg σ s ∈ {z : ℂ | 1 < z.re} by simp [taArg,hs])]
  simp only [Nat.totient_one,Nat.cast_one,inv_one,show taArg σ s-1=(σ:ℂ)+s*Complex.I by unfold taArg;ring]
  rw [sub_add_cancel]
  rfl

lemma ta_wave_integral (T X : ℝ) : (∫ s in Set.Ioc (0:ℝ) T, taWave T X s).re = taK T X := by
  have hi : IntegrableOn (taWave T X) (Set.Ioc 0 T) :=
    (taWave_cont T X).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  change Complex.reCLM _ = _
  rw [←Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with s using taWave_re T X s

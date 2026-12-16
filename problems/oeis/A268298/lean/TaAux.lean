import TaWave
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

noncomputable def taArg (σ s : ℝ) : ℂ := 1 + (σ:ℂ) + (s:ℂ)*Complex.I

noncomputable def taAux (σ s : ℝ) : ℂ :=
  vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) (taArg (max σ 0) s)

lemma ta_cont_aux : Continuous (Function.uncurry taAux) := by
  apply (vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).comp_continuous
    (f:=fun x : ℝ × ℝ => taArg (max x.1 0) x.2) (by unfold taArg;fun_prop)
  intro x
  simp [taArg]

noncomputable def taErr (T X σ : ℝ) : ℂ :=
  ∫ s in Set.Ioc (0:ℝ) T, taWave T X s * taAux σ s

lemma taErr_cont (T X : ℝ) : Continuous (taErr T X) := by
  change Continuous (fun σ => ∫ s in Set.Ioc (0:ℝ) T, taWave T X s * taAux σ s)
  simp only [←integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous
    (f:=fun σ s : ℝ => taWave T X s * taAux σ s)
    (((taWave_cont T X).comp continuous_snd).mul ta_cont_aux) isCompact_Icc

lemma taErr_small (T : ℝ) : ∀ᶠ X : ℝ in atTop, ∀ᶠ σ in 𝓝[>] (0:ℝ), ‖taErr T X σ‖<1 := by
  have hh : Tendsto (fun X => taErr T X 0) atTop (𝓝 0) := taWave_RL T (taAux 0)
  filter_upwards [hh.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖<1 by simp))] with X hX
  exact ((taErr_cont T X).norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds hX)

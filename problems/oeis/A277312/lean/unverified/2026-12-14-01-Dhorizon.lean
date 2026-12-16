import Dlabel
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma horizon_large : ∀ᶠ T : ℕ in atTop, Horizon (T/16) T (((T/16:ℕ):ℝ) / Real.log T) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ready_top
  have htol := tolerance_pos debit_pos
  have hcap := overlapCap_pos
  have hc := stepCost_pos
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlim : Tendsto (fun T : ℕ => Real.log T ^ 2 / T) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp ht
  filter_upwards [eventually_ge_atTop (16*(M+3000)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (1 / tolerance debit)),
    hlim.eventually (gt_mem_nhds (show 0 < overlapCap / (1024 * stepCost) by positivity))]
    with T hT hl he hs
  let n := T / 16
  change 1 ≤ Real.log T at hl
  change 1 / tolerance debit ≤ (T:ℝ) at he
  change Real.log T ^ 2 / T < overlapCap / (1024 * stepCost) at hs
  have hn : M+3000 ≤ n := by unfold n; omega
  have hn' : (3000:ℝ) ≤ n := by exact_mod_cast (show 3000 ≤ n by omega)
  have hnt : n ≤ T := Nat.div_le_self .. 
  have ht32 : (T:ℝ) ≤ 32 * n := by exact_mod_cast (show T ≤ 32 * n by unfold n; omega)
  have ht0 : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 0 < Real.log T := by linarith
  have hb : (n:ℝ) / Real.log T ≤ n := div_le_self (Nat.cast_nonneg _) hl
  change Horizon n T ((n:ℝ) / Real.log T)
  refine ⟨by omega,hnt,fun R hr => hM R (by omega),div_pos (by linarith) hh,hb,?_,?_,?_,?_⟩
  · rw [div_lt_div_iff₀ ht0 (by positivity)] at hs
    have ha : (T:ℝ)^2 ≤ 1024 * (n:ℝ)^2 := by
      nlinarith only [pow_le_pow_left₀ ht0.le ht32 2]
    have hn0 : 0 < (n:ℝ) := by linarith
    rw [div_pow,one_div,inv_div]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hs.le ht0.le,
      mul_le_mul_of_nonneg_left ha hcap.le]
  · rw [div_le_iff₀ htol,mul_comm] at he
    exact he
  · nlinarith only [hn',ht32,hb]
  · rw [div_mul_cancel₀ _ hh.ne']
    exact Nat.cast_le.mpr hnt
#print axioms horizon_large
end OMA.A277312

import FCSlice
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_log_le {U T : ℕ} (hu : 0<U) (ht : U ≤ T) :
    fcLog U ≤ 150*(1+Real.log T) := by
  have ht' := hu.trans_le ht
  have h1 := Real.log_le_log (by positivity : 0 < (U:ℝ)) (by exact_mod_cast ht : (U:ℝ) ≤ T)
  have h2 := Real.log_nonneg (by exact_mod_cast ht' : (1:ℝ) ≤ T)
  unfold fcLog
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<36)]

lemma fc_large_count {C T : ℕ} {R : ℝ} {S : Finset ℕ}
    (hr : fixedScale C R) (ht : 0<T)
    (hc : ∀ n ∈ S, ∃ U ∈ Icc 1 T, fcMatch U C n) :
    (S.card:ℝ) ≤ (3*(18*(C:ℝ))^2*(4*(150*fcCost R+2)))*T*(1+Real.log T)^2 := by
  let A := 3*(18*(C:ℝ))^2*(4*(150*fcCost R+2))
  have hh : 0 < fcCost R := by linarith [fc_cost_base hr.1]
  have ha : 0 ≤ A := by unfold A;positivity
  have hL := Real.log_nonneg (by exact_mod_cast ht : (1:ℝ) ≤ T)
  apply (ent_cover (Icc 1 T) (fun U n => fcMatch U C n)
    (fun U => A*(1+Real.log T)*U.divisors.card) hc ?_).trans
  · rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (fc_div_sum T) (by positivity : 0 ≤ A*(1+Real.log T))).trans
    change _ ≤ A*T*(1+Real.log T)^2
    exact le_of_eq (by ring)
  intro U hu V hv
  obtain ⟨hu0,huT⟩ := mem_Icc.mp hu
  apply (fc_slice hu0 hr hv).trans
  have hx := mul_le_mul_of_nonneg_left (fc_log_le hu0 huT) hh.le
  calc
    _ ≤ (3*(18*(C:ℝ))^2*U.divisors.card)*(4*((150*fcCost R+2)*(1+Real.log T))) := by
      gcongr;linarith
    _ = _ := by unfold A;ring

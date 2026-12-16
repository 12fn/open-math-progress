import Lsum
import Lexp
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma isolated_light : Light isolated := by
  intro C hc
  filter_upwards [tag_estimates,light_factor hc,eventually_ge_atTop 1] with R hh hf hr Y hy hY
  have h0 : 1 ≤ Y := by have := block_lower hr; have := level_ge R; omega
  obtain ⟨hu,hm,hn⟩ := hh Y h0 hY
  have hM : 0 ≤ ∑ a ∈ roomTags R Y, tagWeight Y a := sum_nonneg fun _ _ => tagWeight_nn _ _
  have hN : 0 ≤ ∑ a ∈ roomTags R Y, invTag a := sum_nonneg fun _ _ => invTag_nn _
  have he := grid_budget (show (1:ℝ) ≤ R by exact_mod_cast hr)
  refine (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (isolated_sum R Y (Real.exp_pos (31*R)))
    (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (le_of_eq (mul_one (Y:ℝ)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [mul_assoc (Y:ℝ),mul_left_comm (Real.exp _)]
  gcongr
#print axioms isolated_light
end OMA.A277312

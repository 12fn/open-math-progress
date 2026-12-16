import Lweights
import Ltotal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma row_ratio {Y u : ℕ} {a b : ℕ × ℕ} (hu : 0 < u)
    (hn : (loneOutputs Y u a b).Nonempty) :
    1 ≤ (Y:ℝ) * (u:ℝ)⁻¹ * invTag a * invTag b := by
  classical
  obtain ⟨p,hp⟩ := hn
  obtain ⟨v,hv,hp⟩ := mem_biUnion.mp hp
  obtain ⟨w,hw,_⟩ := mem_image.mp hp
  obtain ⟨hw,hy,_⟩ := mem_filter.mp hw
  obtain ⟨hvv,hve⟩ := mem_filter.mp hv
  obtain ⟨hww,hwe⟩ := mem_filter.mp hw
  have hv' := Nat.totient_pos.mpr (show 1 ≤ v from (mem_Icc.mp hvv).1)
  have hw' := Nat.totient_pos.mpr (show 1 ≤ w from (mem_Icc.mp hww).1)
  simp only [← hve,← hwe,invTag,volume_tag,← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  have hh : u * v.totient * w.totient ≤ Y :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.totient_le v)) (Nat.totient_le w)).trans hy
  rw [one_mul,mul_comm _ (u:ℝ),mul_comm (w.totient:ℝ),← mul_assoc]
  exact_mod_cast hh

lemma row_bound {Y u : ℕ} (a b : ℕ × ℕ) (hu : 0 < u) {B : ℝ} (hb : 0 < B) :
    ((loneOutputs Y u a b).card:ℝ) ≤ (Y:ℝ)* (u:ℝ)⁻¹ *
      (2 * tagWeight Y a * invTag b + B * invTag a * tagWeight Y b +
      tagWeight Y a * tagWeight Y b/B) := by
  have hi := invTag_nn a
  have hj := invTag_nn b
  have hi' := tagWeight_nn Y a
  have hj' := tagWeight_nn Y b
  rcases (loneOutputs Y u a b).eq_empty_or_nonempty with hn|hn
  · rw [hn,card_empty,Nat.cast_zero]
    positivity
  refine (le_mul_of_one_le_left (Nat.cast_nonneg _) (row_ratio hu hn)).trans
    ((mul_le_mul_of_nonneg_left (lone_bound _ _ _ _ hb) (by positivity)).trans ?_)
  unfold tagWeight
  exact le_of_eq (by ring)
#print axioms row_bound
end OMA.A277312

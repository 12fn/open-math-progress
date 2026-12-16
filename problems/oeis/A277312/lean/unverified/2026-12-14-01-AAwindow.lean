import Zcriterion
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def holeWindow (Z : ℕ) := Nat.primesLE (256*Z) \ Nat.primesLE Z

lemma holeWindow_spec {q Z : ℕ} :
    q ∈ holeWindow Z ↔ Z < q ∧ q ≤ 256*Z ∧ q.Prime := by
  rw [holeWindow,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  exact ⟨fun h => ⟨lt_of_not_ge (fun hq => h.2 ⟨hq,h.1.2⟩),h.1⟩,fun h =>
    ⟨h.2,fun hn => h.1.not_ge hn.1⟩⟩

lemma primes_eventual_upper :
    ∀ᶠ Z : ℕ in atTop, ((Nat.primesLE Z).card:ℝ) * Real.log Z ≤ 4 * Z := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) one_pos),eventually_ge_atTop 2] with Z h hz
  have h1 : (1:ℝ) < Z := by exact_mod_cast hz
  rw [Nat.floor_natCast] at h
  rw [Nat.primesLE_card_eq_primeCounting]
  refine ((le_div_iff₀ (Real.log_pos h1)).mp h).trans ?_
  exact mul_le_mul_of_nonneg_right (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (by positivity)

lemma window_upper :
    ∀ᶠ Z : ℕ in atTop, mass (holeWindow Z) ≤ 1/4 ∧
      ((Nat.primesLE Z).card:ℝ)*Real.log Z ≤ 4*Z := by
  have ht : Tendsto (fun Z : ℕ => 256*Z) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => Nat.le_mul_of_pos_left _ (by decide)) tendsto_id
  filter_upwards [primes_eventual_upper,ht.eventually primes_eventual_upper,
    ht.eventually ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4096))),
    eventually_ge_atTop 1] with Z h h1 h2 hz
  refine ⟨?_,h⟩
  have hc : ((Nat.primesLE (256*Z)).card:ℝ) ≤ Z/4 := by
    change (4096:ℝ) ≤ Real.log (↑(256*Z:ℕ):ℝ) at h2
    rw [Nat.cast_mul,Nat.cast_ofNat] at h1 h2
    linarith only [h1,mul_le_mul_of_nonneg_left h2
      (Nat.cast_nonneg (α:=ℝ) (Nat.primesLE (256*Z)).card)]
  have hh : ((holeWindow Z).card:ℝ) ≤ Z/4 :=
    (Nat.cast_le.mpr (card_le_card (sdiff_subset ..))).trans hc
  refine le_trans (b:=∑ _ ∈ holeWindow Z, 1/(Z:ℝ)) ?_ ?_
  · exact sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr (holeWindow_spec.mp hq).1.le)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith
#print axioms window_upper
end OMA.A277312

import ABlower
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma price_quad (b : ℕ) (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, 688 * holePrice (b*R) ≤ ((R:ℝ)+1)^2 := by
  have ht : Tendsto (fun R : ℕ => b*R) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => Nat.le_mul_of_pos_left _ hb) tendsto_id
  filter_upwards [ht.eventually
    (log_error (c:=1/(688*2*256^2*(b:ℝ)^2)) (by positivity) 0)] with R hh
  change 10*Real.log ↑(b*R)+0 ≤ 1/(688*2*256^2*(b:ℝ)^2) * ↑(b*R:ℕ) at hh
  rw [div_mul_eq_mul_div] at hh
  rw [le_div_iff₀ (by positivity)] at hh
  unfold holePrice
  rw [Nat.cast_mul] at hh ⊢
  have hl := log_nat_nonneg (b*R)
  rw [Nat.cast_mul] at hl
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<b by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) R),
    mul_nonneg hl (mul_nonneg (sq_nonneg (b:ℝ)) (Nat.cast_nonneg (α:=ℝ) R)),
    Nat.cast_nonneg (α:=ℝ) b, mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (Nat.cast_nonneg (α:=ℝ) R)]

lemma blockUnit_small :
    ∀ᶠ R : ℕ in atTop, 688 * scalePrice R * blockUnit R ≤ Real.log (sizeR R) := by
  filter_upwards [price_quad boostMod boostMod_pos] with R h
  rw [blockUnit,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_right h (log_nat_nonneg _)
#print axioms blockUnit_small

end OMA.A277312

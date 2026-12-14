import D56
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

theorem phase_difference (z x y : ZMod P) :
    ‖stdAddChar (z*(y-x))-1‖ = dist (stdAddChar (z*y)) (stdAddChar (z*x)) := by
  rw [dist_eq_norm]
  calc
    _ = ‖(stdAddChar (z*(y-x))-1)*stdAddChar (z*x)‖ := by
      rw [norm_mul,AddChar.norm_apply,mul_one]
    _ = _ := by rw [sub_mul,one_mul,← map_add_eq_mul,← mul_add,sub_add_cancel]

theorem period_bound {D s H : ℕ} {ρ ε : ℝ} 
    (hb : ∑ z : ZMod P, power A Y z^2 ≤ budget H)
    (hs : ∑ z ∈ (univ : Finset (ZMod P)).filter (fun z => (s:ℝ)*power A Y z^2 ≤ ε),
      power A Y z ^ 2 < 2*ε)
    {x y : ZMod P}
    (hxy : ∀ z ∈ heavy A Y s ε P, dist (stdAddChar (z*y)) (stdAddChar (z*x)) ≤ ρ)
    {j : ℕ} (hj : j ≤ D) :
    err A Y ((j:ZMod P)*(y-x)) ≤ P*(budget H * ((D:ℝ)*ρ)^2 + 8*ε) := by
  rw [difference_energy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let small := fun z : ZMod P => if (s:ℝ)*power A Y z^2 ≤ ε then power A Y z^2 else 0
  apply le_trans (b := ∑ z : ZMod P, (power A Y z^2*((D:ℝ)*ρ)^2 + small z*4))
  · apply sum_le_sum
    intro z _
    unfold small
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      have h := phase_bound z ((j:ZMod P)*(y-x))
      have ha := pow_le_pow_left₀ (norm_nonneg _) h 2
      norm_num at ha
      exact mul_le_mul_of_nonneg_left ha (by positivity)
    · rename_i ht
      rw [zero_mul,add_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      apply (repeated z (y-x) j).trans
      rw [phase_difference]
      exact mul_le_mul (by exact_mod_cast hj)
        (hxy z (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ht⟩)) dist_nonneg (by positivity)
  · rw [sum_add_distrib,← sum_mul,← sum_mul]
    apply add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
    rw [sum_filter] at hs
    change (∑ z : ZMod P, small z) < 2*ε at hs
    linarith

end

end A239428.Spectrum

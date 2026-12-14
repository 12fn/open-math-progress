import J116
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

open Harmonic

set_option exponentiation.threshold 400 in
theorem divergence (M : ℕ) :
    ¬Summable (fun t : ℕ =>
      if M ≤ a t ∧ order (order t) ≤ 2^130*a t then 1/((t:ℝ)*rank t) else 0) := by
  intro h
  change Summable (mass M) at h
  have hs := sum_zones (fun i => by unfold mass;split <;> positivity) h
  apply third
  apply Summable.of_norm_bounded_eventually_nat (hs.mul_left (2^306*15))
  filter_upwards [abundant,zone_lower M,eventually_gt_atTop 0] with j hc hl hj
  have hw : 0 < weight j := by
    have h₁ := rank_pos j
    have h₂ := rank_pos (rank j)
    have h₃ := rank_pos (rank (rank j))
    unfold weight
    positivity
  have hp := step_pos j
  have h' : (Harmonic.step j:ℝ) ≤ 2^306*weight j*((zone j).card:ℝ) := by exact_mod_cast hc
  have ht := h'.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<Harmonic.step j by positivity)
  linarith only [ht]

end
end A239428.Thin

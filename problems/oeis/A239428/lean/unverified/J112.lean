import J111
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

open Harmonic

theorem rank_sixteen {i : ℕ} (hi : 0 < i) : rank (16*i) ≤ 5*rank i := by
  unfold rank order
  rw [show 16*i = i*2*2*2*2 by ring]
  have hi₁ : i*2 ≠ 0 := by positivity
  have hi₂ : i*2*2 ≠ 0 := by positivity
  have hi₃ : i*2*2*2 ≠ 0 := by positivity
  rw [Nat.log_mul_base (by decide) hi₃,Nat.log_mul_base (by decide) hi₂,
    Nat.log_mul_base (by decide) hi₁,Nat.log_mul_base (by decide) hi.ne']
  omega

theorem small_step (j : ℕ) : order (segment (Harmonic.step j)) ≤ 16*rank j := by
  have h : 2*j+1 ≤ 2^(rank j+1) := by
    rw [pow_succ]
    have : j < 2^rank j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    omega
  have ht := Nat.pow_le_pow_left h 8
  rw [← pow_mul] at ht
  have he : order (Harmonic.step j) = 2*j := Nat.log_pow (by decide) _
  rw [segment,width,he,← pow_mul]
  apply (Nat.log_mono_right ht).trans
  rw [Nat.log_pow (by decide)]
  have := rank_pos j
  omega

def weight (j : ℕ) := rank j*(rank (rank j)*rank (rank (rank j)))

theorem step_factor (j : ℕ) : factor (segment (Harmonic.step j)) ≤ 2^52*weight j := by
  have h := small_step j
  have h₁ := (rank_mono h).trans (rank_sixteen (rank_pos j))
  have h₂ := (rank_mono (h₁.trans (Nat.mul_le_mul_right _ (by decide : 5 ≤ 16)))).trans
    (rank_sixteen (rank_pos (rank j)))
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2^40) h) h₁) h₂).trans
    (by unfold weight;ring_nf;gcongr;norm_num)

end
end A239428.Thin

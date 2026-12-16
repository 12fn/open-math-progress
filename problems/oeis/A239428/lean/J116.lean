import J115
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

open Harmonic

theorem third : ¬Summable (fun j : ℕ => 1/((j:ℝ)*(weight j:ℝ))) := by
  let f : ℕ → ℝ := fun i => (i:ℝ)*((rank i:ℝ)*(rank (rank i):ℝ))
  have hf : ∀ i, 0 < i → 0 < f i := by
    intro i hi
    have h₁ := rank_pos i
    have h₂ := rank_pos (rank i)
    unfold f
    positivity
  have hm : Monotone f := by
    intro i j h
    exact mul_le_mul (Nat.cast_le.mpr h) (mul_le_mul (Nat.cast_le.mpr (rank_mono h))
      (Nat.cast_le.mpr (rank_mono (rank_mono h))) (by positivity) (by positivity))
      (by positivity) (by positivity)
  intro hs
  have ht : Summable (fun j : ℕ => 1/((j:ℝ)*f (rank j))) := by
    simpa only [weight,f,Nat.cast_mul] using hs
  apply Harmonic.second
  change Summable (fun i => Harmonic.term i)
  simpa only [Harmonic.term,f,Nat.cast_mul] using condense f hf hm ht

end
end A239428.Thin

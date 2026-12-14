import Mass
namespace A262954.Pack
open Finset
variable {A L n K : ℕ} {f : ℕ → ℕ}

theorem carry (K L c : ℕ) (f : ℕ → ℕ) :
    mass L (c + encode 10 K f) ≤ c + ∑ i ∈ range K, f i ∧
    (c + (∑ i ∈ range K, f i) ≤ mass L (c + encode 10 K f) →
      ∀ i < K, f i < 1024) := by
  induction K generalizing L c f with
  | zero => simp [encode,mass_le]
  | succ K ih =>
    rw [sum_range_succ']
    cases L with
    | zero =>
      rw [mass]
      refine ⟨Nat.zero_le _,fun h i hi => ?_⟩
      rw [← sum_range_succ'] at h
      have : f i ≤ ∑ j ∈ range (K+1), f j :=
        single_le_sum (f := f) (fun j _ => Nat.zero_le _) (mem_range.mpr hi)
      omega
    | succ L =>
      rw [encode_step, ← add_assoc c, mass, show (2:ℕ)^10=1024 by decide, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ (by decide)]
      obtain ⟨h₁,h₂⟩ := ih L ((c+f 0)/1024) (fun i => f (i+1))
      refine ⟨by omega,fun h i hi => ?_⟩
      cases i with
      | zero => omega
      | succ i => exact h₂ (by omega) i (by omega)

theorem no_carry (hs : (∑ i ∈ range K, f i) ≤ score L (encode 10 K f)) :
    ∀ i < K, f i < 1024 := by
  have h := (carry K (4*L) 0 f).2
  simp only [zero_add] at h
  exact h (hs.trans (score_le L _))

end A262954.Pack

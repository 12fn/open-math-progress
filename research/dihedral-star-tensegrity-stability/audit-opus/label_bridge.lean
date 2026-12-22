import Mathlib
open Real
-- physical-label bridge missing from the statement: circuit angle i*2φ is the angle of label v*i
example (n v : ℕ) [NeZero n] (i : ZMod n) : ∃ k : ℕ, (i.val:ℝ)*(2*((v:ℝ)*π/n)) = 2*π*(((v:ZMod n)*i).val)/n + k*(2*π) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨(v*i.val)/n, ?_⟩
  have h : ((v:ZMod n)*i).val = (v*i.val)%n := by
    rw [← ZMod.val_natCast]; simp
  have e : (((v*i.val)%n : ℕ):ℝ) + n*((v*i.val)/n : ℕ) = v*i.val := by exact_mod_cast Nat.mod_add_div _ _
  rw [h]; field_simp; linear_combination -e

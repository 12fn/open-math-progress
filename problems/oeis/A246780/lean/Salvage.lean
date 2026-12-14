import Mathlib

/-! Salvage for OEIS A246780. The definitions are copied verbatim from the statement file so that
this file checks on its own. The claim forces `b` to attain every value from 21 on, so the integer
parts `⌊p_n ^ (1 + 1/n)⌋ - p_n` can never skip a value: this is where a prime gap bound of
strength `p / log² p` is unavoidable. -/

namespace OMA.S_oeis_a246780
noncomputable def b (n : ℕ) : ℕ :=
  ⌊((Nat.nth Nat.Prime (n - 1) : ℕ) : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊ - Nat.nth Nat.Prime (n - 1)
noncomputable def firstPos (v : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ b m = v}
noncomputable def nextVal (v : ℕ) : ℕ := b (sInf {m : ℕ | firstPos v < m ∧ v < b m})
noncomputable def seq : ℕ → ℕ
  | 0 => b 1
  | k + 1 => nextVal (seq k)
noncomputable def a (n : ℕ) : ℕ := seq (n - 1)
end OMA.S_oeis_a246780

namespace RecordSurjective
open OMA.S_oeis_a246780

theorem seq_is_value (k : ℕ) : ∃ m, seq k = b m := by
  cases k with
  | zero => exact ⟨1, rfl⟩
  | succ k => exact ⟨_, rfl⟩

/-- The claim implies that every integer from 21 on is a value of `b`. -/
theorem every_value_attained (main : ∀ n : ℕ, 15 < n → a n = n + 5) (v : ℕ) (hv : 21 ≤ v) :
    ∃ m, b m = v := by
  obtain ⟨m, hm⟩ := seq_is_value (v - 5 - 1)
  refine ⟨m, ?_⟩
  have h := main (v - 5) (by omega)
  unfold a at h
  omega

end RecordSurjective

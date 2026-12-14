import OMAReductions.R_oeis_a338024_R1
set_option maxHeartbeats 0
namespace Lower

def predicted : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | 3 => 15
  | 4 => 28
  | 5 => 57
  | 6 => 98
  | 7 => 179
  | 8 => 304
  | 9 => 521
  | 10 => 894
  | n+11 => predicted (n+9) + 2*predicted (n+8) + 2*predicted (n+7) + 32

theorem predicted_posrec (n : ℕ) (hn : 11 ≤ n) :
    predicted n = predicted (n-2) + 2*predicted (n-3) + 2*predicted (n-4) + 32 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+11 := ⟨n-11, by omega⟩
  simp [predicted]

theorem predicted_base : ∀ n < 12, (predicted n : ℤ) =
    ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0 := by
  intro n hn
  interval_cases n <;> decide

theorem predicted_tail (n : ℕ) (hn : 11 < n) :
    (predicted n : ℤ) = predicted (n-1) + predicted (n-2) + predicted (n-3) - 2*predicted (n-5) := by
  have h₁ := predicted_posrec n (by omega)
  have h₂ := predicted_posrec (n-1) (by omega)
  have h₁' : (predicted n : ℤ) = predicted (n-2) + 2*predicted (n-3) + 2*predicted (n-4) + 32 := by
    exact_mod_cast h₁
  have h₂' : (predicted (n-1) : ℤ) = predicted (n-3) + 2*predicted (n-4) + 2*predicted (n-5) + 32 := by
    simpa [Nat.sub_sub] using (show (predicted (n-1) : ℤ) = predicted ((n-1)-2) + 2*predicted ((n-1)-3) + 2*predicted ((n-1)-4) + 32 by exact_mod_cast h₂)
  linarith

end Lower

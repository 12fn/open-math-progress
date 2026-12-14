
theorem prefix_65536 {n : ℕ} (hn : 0 < n) (hup : n ≤ 65536)
    (h : ¬∃ p : ℕ, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  by_cases h0 : n ≤ 32768
  · exact prefix_32768 hn h0 h
  exact checked_upper_aux c32 c49 c57 (by omega) hup h

theorem of_oddCount_le_31 {n : ℕ} (hn : 0 < n)
    (hr : oddCount (2^n-n) ≤ 31) (h : ¬∃ p : ℕ, Prim n p) :
    n ∈ ({1,5,16} : Finset ℕ) := by
  rcases le_or_gt n 65536 with hle|hgt
  · exact prefix_65536 hn hle h
  have := odd_factors_32 relations_test hgt h
  omega

theorem reduced_tail (hs : ∀ n : ℕ, 65536 < n → ¬TailObstruction n) :
    ∀ n : ℕ, 0 < n → (¬∃ p : ℕ, Prim n p) → n ∈ ({1,5,16} : Finset ℕ) := by
  intro n hn h
  rcases le_or_gt n 65536 with hle|hgt
  · exact prefix_65536 hn hle h
  · exact (hs n hgt (tail_obstruction relations_test hgt h)).elim


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sweep_test : sweep 1 15 1 = true := by decide +kernel

theorem prefix_32768 {n : ℕ} (hn : 0 < n) (hup : n ≤ 32768)
    (h : ¬∃ p : ℕ, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) :=
  prefix_by_sweep sweep_test hn hup h

/-- A sufficient condition referring only to the factorization of the current term. -/
theorem of_small_part
    (hs : ∀ n : ℕ, 32768 < n → ∃ T D : ℕ, T ≤ n ∧ 3 ≤ D ∧ n ≤ T*D ∧
      2^(n/2)*smallPart (2^n-n) (2^D*n^T) < 2^n-n) :
    ∀ n : ℕ, 0 < n → (¬∃ p : ℕ, Prim n p) → n ∈ ({1,5,16} : Finset ℕ) := by
  intro n hn h
  rcases le_or_gt n 32768 with hle|hgt
  · exact prefix_32768 hn hle h
  obtain ⟨T,D,hT,hD,hN,hsize⟩ := hs n hgt
  exact (hsize.not_ge (uniform_part relations_test hn hN hD hT h)).elim

theorem of_small_count
    (hs : ∀ n : ℕ, 32768 < n → ∃ T D L : ℕ, T ≤ n ∧ 3 ≤ D ∧ n ≤ T*D ∧
      n ≤ 2^L ∧ n/2 + (D+L*T)*smallCount (2^n-n) (2^D*n^T) + 1 < n) :
    ∀ n : ℕ, 0 < n → (¬∃ p : ℕ, Prim n p) → n ∈ ({1,5,16} : Finset ℕ) := by
  intro n hn h
  rcases le_or_gt n 32768 with hle|hgt
  · exact prefix_32768 hn hle h
  obtain ⟨T,D,L,hT,hD,hN,hL,hsize⟩ := hs n hgt
  exact (hsize.not_ge (uniform_count relations_test hn hL hN hD hT h)).elim

end PrimeCollision

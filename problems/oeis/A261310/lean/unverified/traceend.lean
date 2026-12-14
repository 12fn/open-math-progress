
theorem unavoidable {n : ℕ} (hn : 1 ≤ n) (hz : a n = 0) (hc : ¬ (X n).Prime) :
    N₁ < n ∧ Trace (X n) 0 293 := by
  obtain ⟨b,hb,h,hk,_⟩ := tail_necessary hn hz hc
  exact ⟨hb.trans_lt h.lt,h.zero_trace (by omega)⟩

theorem exclude_seven_family (m : ℕ) (hp : Nat.Prime (1020*m+917)) :
    a (714*m+642) ≠ 0 := by
  intro hz
  have hc : ¬ (X (714*m+642)).Prime :=
    Nat.not_prime_of_dvd_of_lt (by unfold X; omega : 3 ∣ X (714*m+642))
      (by decide) (by unfold X; omega)
  exact exclude_trace m 291 hp (unavoidable (by omega) hz hc).2

theorem reduction (sieve : ∀ n, N₁ < n → ¬ (X n).Prime → ¬ Trace (X n) 0 293) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨ht,hh⟩ := unavoidable hn hz hc
  exact sieve n ht hc hh

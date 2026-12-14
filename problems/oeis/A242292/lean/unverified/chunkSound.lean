theorem mergeRem_dvd {p P A B : ℕ} (hp : p ∣ P) (h : p ∣ A ∨ p ∣ B) :
    p ∣ mergeRem P A B := by
  apply (Nat.dvd_mod_iff hp).mpr
  rcases h with h|h
  · exact dvd_mul_of_dvd_left ((Nat.dvd_mod_iff hp).mpr h) _
  · exact dvd_mul_of_dvd_right ((Nat.dvd_mod_iff hp).mpr h) _

theorem checked_upper_aux
    (h32 : fastSweep 32769 14 (blockProd 1 15) = true)
    (h49 : fastSweep 49153 13 w49 = true)
    (h57 : fastSweep 57345 13 w57 = true)
    {n : ℕ} (hn : 32769 ≤ n) (hup : n ≤ 65536)
    (h : ¬∃ p : ℕ, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  by_cases h1 : n < 49153
  · refine sweep_sound hn (by omega : n < 32769+2^14) ?_ (fast_implies_sweep h32) h
    intro p k _ hk hks hd
    exact hd.trans (term_dvd_block hk (by omega))
  by_cases h2 : n < 57345
  · have hn' : 49153 ≤ n := by omega
    have hhi : n < 49153+2^13 := by omega
    refine sweep_sound hn' hhi ?_ (fast_implies_sweep h49) h
    intro p k hpn hk hks hd
    apply mergeRem_dvd (hpn.trans (term_dvd_block hn' hhi))
    by_cases hlow : k < 32769
    · exact Or.inl (hd.trans (term_dvd_block hk (by omega)))
    · exact Or.inr (hd.trans (term_dvd_block (by omega) (by omega)))
  · have hn' : 57345 ≤ n := by omega
    have hhi : n < 57345+2^13 := by omega
    refine sweep_sound hn' hhi ?_ (fast_implies_sweep h57) h
    intro p k hpn hk hks hd
    have hp := hpn.trans (term_dvd_block hn' hhi)
    apply mergeRem_dvd hp
    by_cases hlow : k < 49153
    · left
      apply mergeRem_dvd hp
      by_cases h0 : k < 32769
      · exact Or.inl (hd.trans (term_dvd_block hk (by omega)))
      · exact Or.inr (hd.trans (term_dvd_block (by omega) (by omega)))
    · exact Or.inr (hd.trans (term_dvd_block (by omega) (by omega)))

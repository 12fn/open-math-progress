import Finite

namespace FourPositiveCubes
open scoped Classical

theorem count_through_2000 (k : ℕ) (hk : 72 ≤ k) (hK : k ≤ 2001) :
    Nat.count IsTerm k = k - 22 := by
  classical
  have hf : (Finset.range k).filter IsTerm = Finset.range k \ exceptions := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    constructor
    · rintro ⟨hj, ht⟩
      exact ⟨hj, fun he => exceptions_not_terms j he ht⟩
    · rintro ⟨hj, he⟩
      exact ⟨hj, terms_through_2000 j (by omega) he⟩
  have he : exceptions ⊆ Finset.range k := by
    intro j hj
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_range]
    omega
  rw [Nat.count_eq_card_filter_range, hf, Finset.card_sdiff_of_subset he,
    Finset.card_range]
  have hec : exceptions.card = 22 := by decide
  rw [hec]

theorem enumeration_through_1979 (n : ℕ) (hn : 50 < n) (hN : n ≤ 1979) :
    a n = n + 21 := by
  have he : n + 21 ∉ exceptions := by
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have ht := terms_through_2000 (n + 21) (by omega) he
  have h := Nat.nth_count (p := IsTerm) ht
  rw [count_through_2000 (n+21) (by omega) (by omega)] at h
  have hn' : n+21-22=n-1 := by omega
  rw [hn'] at h
  exact h

end FourPositiveCubes

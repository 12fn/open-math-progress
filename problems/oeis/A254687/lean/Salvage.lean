import Mathlib

namespace OMA.S_oeis_a254687

-- The defining expression from statements/oeis-a254687.lean.
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * n)).filter fun p₁ =>
    p₁.Prime ∧ p₁ < 2 * n - p₁ ∧ (2 * n - p₁).Prime ∧ (2 * n - p₁ - p₁ - 1).Prime).card

lemma witness_of_nonzero {n : ℕ} (h : a n ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n ∧
      (q - p - 1).Prime := by
  have hn : ((Finset.range (2 * n)).filter fun p₁ =>
    p₁.Prime ∧ p₁ < 2 * n - p₁ ∧ (2 * n - p₁).Prime ∧
      (2 * n - p₁ - p₁ - 1).Prime).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨p, hp⟩ := hn
  obtain ⟨hr, hp, hlt, hq, hgap⟩ := Finset.mem_filter.mp hp
  have hr' : p < 2 * n := Finset.mem_range.mp hr
  exact ⟨p, 2 * n - p, hp, hq, hlt, by omega, hgap⟩


lemma exceptional_goldbach {n : ℕ} (hn : 2 ≤ n)
    (he : n ∈ ({1, 2, 3, 4, 6, 18, 79} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with h | h | h | h | h | h | h
  · omega
  · subst n
    exact ⟨2, 2, by norm_num⟩
  · subst n
    exact ⟨3, 3, by norm_num⟩
  · subst n
    exact ⟨3, 5, by norm_num⟩
  · subst n
    exact ⟨5, 7, by norm_num⟩
  · subst n
    exact ⟨17, 19, by norm_num⟩
  · subst n
    exact ⟨7, 151, by norm_num⟩


/-- The exact zero-set conjecture implies binary Goldbach for every n >= 2. -/
theorem target_implies_goldbach
    (H : ∀ n : ℕ, 1 ≤ n →
      (a n = 0 ↔ n ∈ ({1, 2, 3, 4, 6, 18, 79} : Finset ℕ))) :
    ∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  intro n hn
  by_cases he : n ∈ ({1, 2, 3, 4, 6, 18, 79} : Finset ℕ)
  · exact exceptional_goldbach hn he
  · have hnon : a n ≠ 0 := fun hz => he ((H n (by omega)).mp hz)
    obtain ⟨p, q, hp, hq, _, hsum, _⟩ := witness_of_nonzero hnon
    exact ⟨p, q, hp, hq, hsum⟩

/-- Standard formulation: every even m >= 4 is a sum of two primes. -/
theorem target_implies_strong_goldbach
    (H : ∀ n : ℕ, 1 ≤ n →
      (a n = 0 ↔ n ∈ ({1, 2, 3, 4, 6, 18, 79} : Finset ℕ))) :
    ∀ m : ℕ, 4 ≤ m → Even m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  intro m hm he
  obtain ⟨n, hn⟩ := he
  have hn2 : 2 ≤ n := by omega
  obtain ⟨p, q, hp, hq, hsum⟩ := target_implies_goldbach H n hn2
  exact ⟨p, q, hp, hq, by omega⟩

end OMA.S_oeis_a254687

#print axioms OMA.S_oeis_a254687.witness_of_nonzero
#print axioms OMA.S_oeis_a254687.exceptional_goldbach
#print axioms OMA.S_oeis_a254687.target_implies_goldbach
#print axioms OMA.S_oeis_a254687.target_implies_strong_goldbach

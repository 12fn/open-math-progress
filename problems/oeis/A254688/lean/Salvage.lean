import Mathlib

namespace A254688Barrier

/-- Exactly the proposition requested for A254688. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ) →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧
      p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime

/-- The exceptional indices relevant to Goldbach admit explicit prime sums. -/
theorem exceptional_goldbach (n : ℕ) (hn : 2 ≤ n)
    (he : n ∈ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with h | h | h | h | h | h | h
  · omega
  · subst n
    exact ⟨2, 2, by norm_num⟩
  · subst n
    exact ⟨3, 3, by norm_num⟩
  · subst n
    exact ⟨3, 11, by norm_num⟩
  · subst n
    exact ⟨7, 31, by norm_num⟩
  · subst n
    exact ⟨3, 59, by norm_num⟩
  · subst n
    exact ⟨7, 271, by norm_num⟩

/-- A254688 implies Goldbach for every doubled natural number at least four. -/
theorem claim_implies_goldbach_doubles (h : Claim) :
    ∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  intro n hn
  by_cases he : n ∈ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)
  · exact exceptional_goldbach n hn he
  · obtain ⟨p, q, hp, hq, _, hsum, _⟩ := h n (by omega) he
    exact ⟨p, q, hp, hq, hsum⟩

/-- The full strong Goldbach conjecture follows from A254688. -/
theorem claim_implies_strong_goldbach (h : Claim) :
    ∀ m : ℕ, Even m → 2 < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  intro m hm hgt
  obtain ⟨n, hn⟩ := hm
  obtain ⟨p, q, hp, hq, hsum⟩ := claim_implies_goldbach_doubles h n (by omega)
  exact ⟨p, q, hp, hq, by omega⟩

end A254688Barrier

#print axioms A254688Barrier.exceptional_goldbach
#print axioms A254688Barrier.claim_implies_goldbach_doubles
#print axioms A254688Barrier.claim_implies_strong_goldbach

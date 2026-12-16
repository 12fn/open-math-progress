import Reduction

namespace FourPositiveCubes

open scoped Classical

-- Bounded version of the strong-induction reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a274334.R1.lean#L45-L63 (via LTS Wiki)
theorem all_terms_up_to (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000 < p → p ≤ B → IsTerm p) :
    ∀ k : ℕ, 72 ≤ k → k ≤ B → IsTerm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hB
    by_cases hs : k ≤ 2000
    · apply terms_through_2000 k hs
      simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    by_cases hp : k.Prime
    · exact H k hp (by omega) hB
    let p := k.minFac
    let b := k / k.minFac
    have hpp : p.Prime := Nat.minFac_prime (by omega)
    have he : k = p*b := (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm
    have hpb : p ≤ b := Nat.minFac_le_div (by omega) hp
    have hbk : b < k := Nat.div_lt_self (by omega) hpp.one_lt
    have hp2 := hpp.two_le
    by_cases hb72 : 72 ≤ b
    · rw [he, mul_comm]
      exact isTerm_mul (ih b hbk hb72 (by omega)) hpp.pos
    by_cases hbE : b ∈ exceptions
    · by_cases hpE : p ∈ exceptions
      · rw [he]
        exact exceptional_products p b hpE hbE (by omega)
      · rw [he]
        exact isTerm_mul (terms_through_2000 p (by omega) hpE) (by omega)
    · rw [he, mul_comm]
      exact isTerm_mul (terms_through_2000 b (by omega) hbE) hpp.pos

theorem classification_up_to (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000 < p → p ≤ B → IsTerm p)
    (k : ℕ) (hk : k ≤ B) : IsTerm k ↔ k ∉ exceptions := by
  constructor
  · exact fun ht he => exceptions_not_terms k he ht
  · intro he
    by_cases h : k ≤ 2000
    · exact terms_through_2000 k h he
    · exact all_terms_up_to B H k (by omega) hk

theorem count_up_to (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000 < p → p ≤ B → IsTerm p)
    (k : ℕ) (hk : 72 ≤ k) (hB : k ≤ B+1) : Nat.count IsTerm k = k-22 := by
  have hf : (Finset.range k).filter IsTerm = Finset.range k \ exceptions := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff]
    constructor
    · rintro ⟨hj, ht⟩
      exact ⟨hj, fun he => exceptions_not_terms j he ht⟩
    · rintro ⟨hj, he⟩
      exact ⟨hj, (classification_up_to B H j (by omega)).mpr he⟩
  have he : exceptions ⊆ Finset.range k := by
    intro j hj
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_range]
    omega
  rw [Nat.count_eq_card_filter_range, hf, Finset.card_sdiff_of_subset he,
    Finset.card_range]
  have hec : exceptions.card = 22 := by decide
  rw [hec]

theorem enumeration_up_to (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000 < p → p ≤ B → IsTerm p)
    (n : ℕ) (hn : 50 < n) (hB : n+21 ≤ B) : a n = n+21 := by
  have ht := all_terms_up_to B H (n+21) (by omega) hB
  have h := Nat.nth_count (p := IsTerm) ht
  rw [count_up_to B H (n+21) (by omega) (by omega)] at h
  have hn' : n+21-22=n-1 := by omega
  rw [hn'] at h
  exact h

theorem enumeration_iff_primes_above (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000 < p → p ≤ B → IsTerm p) :
    (∀ n : ℕ, 50 < n → a n = n+21) ↔
      (∀ p : ℕ, p.Prime → 2000 < p → B < p → IsTerm p) := by
  constructor
  · intro h p hp h2000 _
    exact enumeration_implies_all_terms h p (by omega)
  · intro h
    apply enumeration_of_large_primes
    intro p hp h2000
    by_cases hB : p ≤ B
    · exact H p hp h2000 hB
    · exact h p hp h2000 (by omega)


theorem nonterm_has_prime_at_most (k : ℕ) (hk : 72≤k) (hn : ¬IsTerm k) :
    ∃ p : ℕ, p.Prime ∧ 2000<p ∧ p≤k ∧ ¬IsTerm p := by
  classical
  by_contra h
  push Not at h
  exact hn (all_terms_up_to k h k hk le_rfl)

theorem minimal_nonterm_is_prime (k : ℕ) (hk : 72≤k) (hn : ¬IsTerm k)
    (hsmall : ∀ j : ℕ, 72≤j → j<k → IsTerm j) : k.Prime := by
  obtain ⟨p,hp,h2000,hpk,hbad⟩ := nonterm_has_prime_at_most k hk hn
  by_cases he : p=k
  · simpa [he] using hp
  · exact False.elim (hbad (hsmall p (by omega) (by omega)))

theorem nonterm_has_prime_above (B : ℕ)
    (H : ∀ p : ℕ, p.Prime → 2000<p → p≤B → IsTerm p)
    (k : ℕ) (hk : 72≤k) (hn : ¬IsTerm k) :
    ∃ p : ℕ, p.Prime ∧ B<p ∧ p≤k ∧ ¬IsTerm p := by
  obtain ⟨p,hp,h2000,hpk,hbad⟩ := nonterm_has_prime_at_most k hk hn
  refine ⟨p,hp,?_,hpk,hbad⟩
  by_contra h
  exact hbad (H p hp h2000 (by omega))

end FourPositiveCubes

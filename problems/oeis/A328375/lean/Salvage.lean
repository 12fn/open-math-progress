import Mathlib

namespace A328375Barrier

/-- The decimal expansion of `2 ^ k` contains the substring `777`. -/
def Has777 (k : ℕ) : Prop := [7, 7, 7] <:+: (Nat.digits 10 (2 ^ k)).reverse

/-- A nonzero value of `Nat.nth` satisfies the enumerated predicate. -/
theorem property_of_nth_eq_nonzero {p : ℕ → Prop} {i k : ℕ}
    (h : Nat.nth p i = k) (hk : k ≠ 0) : p k := by
  have hr : k ∈ Set.range (Nat.nth p) := ⟨i, h⟩
  have hm := Nat.range_nth_subset hr
  exact (Set.mem_insert_iff.mp hm).resolve_left hk

/-- The exact proposed enumeration formula forces every exponent above the cutoff. -/
theorem tail_of_target
    (h : ∀ n : ℕ, 30536 < n → Nat.nth Has777 (n - 1) = n + 3623) :
    ∀ k : ℕ, 34160 ≤ k → Has777 k := by
  intro k hk
  have hn : 30536 < k - 3623 := by omega
  have he : Nat.nth Has777 ((k - 3623) - 1) = k := by
    have ht := h (k - 3623) hn
    have heq : k - 3623 + 3623 = k := by omega
    exact ht.trans heq
  exact property_of_nth_eq_nonzero he (by omega)

/-- The `p = 2`, `q = 5`, pattern `777` instance of Furstenberg's
Conjecture 2', equivalently the `p = 2`, base `10`, pattern `777`
instance of Lagarias's Conjecture E, follows from the proposed formula. -/
theorem furstenberg_777_of_target
    (h : ∀ n : ℕ, 30536 < n → Nat.nth Has777 (n - 1) = n + 3623) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      [7, 7, 7] <:+: (Nat.digits 10 (2 ^ k)).reverse := by
  exact ⟨34160, tail_of_target h⟩

/-- The exceptional exponents would form a finite set. -/
theorem finite_exceptions_of_target
    (h : ∀ n : ℕ, 30536 < n → Nat.nth Has777 (n - 1) = n + 3623) :
    Set.Finite {k : ℕ | ¬ Has777 k} := by
  apply (Set.finite_Iio 34160).subset
  intro k hk
  have hn : ¬ 34160 ≤ k := fun he => hk (tail_of_target h k he)
  exact Nat.lt_of_not_ge hn

end A328375Barrier

#print axioms A328375Barrier.property_of_nth_eq_nonzero

#print axioms A328375Barrier.tail_of_target

#print axioms A328375Barrier.furstenberg_777_of_target
#print axioms A328375Barrier.finite_exceptions_of_target

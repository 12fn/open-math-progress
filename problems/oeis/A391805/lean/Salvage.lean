import OMAStatements.S_oeis_a391805

namespace OMA.S_oeis_a391805

theorem index_le_primeProduct (n : ℕ) : n ≤ primeProduct n := by
  unfold primeProduct
  calc
    n ≤ Nat.nth Nat.Prime n := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.prime_nth_prime (n + 1)).pos

theorem infinite_gap_starts_of_bracketing {d : ℕ}
    (h : {n : ℕ | hasBracketingGap (primeProduct n) (d : ℤ)}.Infinite) :
    {p : ℕ | p.Prime ∧ (p + d).Prime ∧
      ∀ r : ℕ, p < r → r < p + d → ¬ r.Prime}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨n, hn, hB⟩ := h.exists_gt (B + d)
  obtain ⟨p, q, hp, hq, _, hmq, hbetween, hdiff⟩ := hn
  have heq : q = p + d := by omega
  subst q
  have hnprod := index_le_primeProduct n
  exact ⟨p, ⟨hp, hq, hbetween⟩, by omega⟩

theorem gap_six_of_target (h : type_of% @main) :
    {p : ℕ | p.Prime ∧ (p + 6).Prime ∧
      ∀ r : ℕ, p < r → r < p + 6 → ¬ r.Prime}.Infinite := by
  apply infinite_gap_starts_of_bracketing (d := 6)
  exact h 6 ⟨3, rfl⟩ (by decide)

end OMA.S_oeis_a391805

import OMAStatements.S_oeis_a257474

namespace A257474Barrier

open OMA.S_oeis_a257474

theorem larger_summand {k u v : ℕ} (h : P (4 * k) u v) :
    2 * k + 2 ≤ v ∧ v ≤ 4 * k ∧ Even v := by
  obtain ⟨hlt, hsum, _, _, he, _⟩ := h
  have hv : Even v := by
    rcases he with ⟨j, hj⟩ | hv
    · exact ⟨2 * k - j, by omega⟩
    · exact hv
  obtain ⟨j, hj⟩ := hv
  exact ⟨by omega, by omega, j, hj⟩

#print axioms larger_summand

theorem twin_in_interval {k : ℕ} (ha : 0 < a (4 * k)) :
    ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ 18 * k + 17 ≤ p ∧
      p ≤ 36 * k + 5 ∧ (p % 18 = 5 ∨ p % 18 = 17) := by
  have hex : ∃ u v, P (4 * k) u v := by
    by_contra h
    have empty : {t : ℕ × ℕ | P (4 * k) t.1 t.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => h ⟨t.1, t.2, ht⟩
    simp [a, empty] at ha
  obtain ⟨u, v, h⟩ := hex
  obtain ⟨lo, hi, j, hj⟩ := larger_summand h
  obtain ⟨x, hx, hp, hq⟩ := h.2.2.2.1
  have ho := hp.eq_two_or_odd
  refine ⟨3 * x - 1, hp, ?_, by omega, by omega, ?_⟩
  · convert hq using 1
    omega
  · omega

#print axioms twin_in_interval

theorem twin_primes_of_main (h : type_of% @OMA.S_oeis_a257474.main) :
    {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hn : 0 < 4 * (B + 1) := by omega
  obtain ⟨p, hp, hq, lower, _⟩ :=
    twin_in_interval ((h _ hn).1 hn)
  have upper : p ≤ B := hB (show p ∈ {t : ℕ | Nat.Prime t ∧ Nat.Prime (t + 2)} from ⟨hp, hq⟩)
  omega

#print axioms twin_primes_of_main
end A257474Barrier

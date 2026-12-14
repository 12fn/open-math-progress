import PQGlue
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_range {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q<p) (hr : 100 ≤ q → q<6912 → pqTestRow q) :
    a (p*q^2)≠1 := by
  intro he
  rcases lt_trichotomy p (q^2) with h|h|h
  · obtain ⟨h1,h2,h3,h4,h5,h6,_,h7⟩ := pq_bounds hp hq hq5 hqp (.inl ⟨rfl,rfl⟩) h he
    by_cases hq' : 100 ≤ q
    · exact pq_low_result hp hq hq' h2 he (h7 hq') (hr hq' h6 hq' (hq.coprime_factorial_of_lt (by omega))).2
    exact pq_small_result hp hq h1 (by omega) h2 he h3 (.inl ⟨h4,h5⟩)
  · have h' : q ∣ p := by rw [h];exact dvd_pow_self _ (by decide)
    exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h')
  obtain ⟨h1,h2,h3,h4,h5,h6,hq',h7⟩ := pq_bounds hp hq hq5 hqp (.inr ⟨rfl,rfl⟩) h he
  by_cases hh : 100 ≤ q
  · exact pq_high_result hp hq hh h2 he (h7 hh) (hq' rfl) ((hr hh h6 hh (hq.coprime_factorial_of_lt (by omega))).1 (hq' rfl))
  exact pq_small_result hp hq h1 (by omega) h2 he h3 (.inr ⟨h4,h5⟩)

lemma pq_two {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    a (p*2^2) ≠ 1 := by
  have h3 : ¬3 ∣ 4*p := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      ((Nat.prime_three.dvd_or_dvd h).resolve_left (by decide))).symm
  rw [mul_comm]
  by_cases h : 12<p
  · simpa using large_even_four (k:=0) hp (by decide) (dvd_refl _) h3 (by simpa)
  have hp0 := hp.pos
  have h1 : 1 < 4*p := by omega
  change a (4*p) ≠ 1
  intro he
  obtain ⟨i,hi⟩ := (checked_prefix (by omega) (by omega)).mp he
  cases i with
  | zero => simp at hi
  | succ i => exact h3 (hi.symm ▸ dvd_pow_self _ (Nat.succ_ne_zero _))

import Mathlib

/-! Salvage for OEIS A247834. The definitions are copied verbatim from the statement file so that
this file checks on its own. If the cube `p^3` is the greatest member of its class, then for every
prime `q > p` there is a prime `r` with `p^3 < r^2 ≤ p^2 q`; so the first assertion of the target
forces primes in the intervals `(p^(3/2), p·√q]`. -/

namespace OMA.S_oeis_a247834
def candidates (k : ℕ) : Set ℕ :=
  {m | 1 < m ∧ ¬ m.Prime ∧
    m.minFac ≤ m.sqrt ∧
    ((Nat.primesLE m.sqrt).filter (fun p => m.minFac ≤ p)).card = k ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q}
def occurs (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsGreatest (candidates k) m
end OMA.S_oeis_a247834

namespace CubeClasses
open OMA.S_oeis_a247834

theorem minFac_sq_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p ^ 2 * q).minFac = p := by
  have hle : (p ^ 2 * q).minFac ≤ p :=
    Nat.minFac_le_of_dvd hp.two_le (Dvd.dvd.mul_right (dvd_pow_self p (by decide)) q)
  have hne : p ^ 2 * q ≠ 1 := by
    have := hp.two_le; have := hq.two_le; nlinarith
  have hmp := Nat.minFac_prime hne
  have hd := Nat.minFac_dvd (p ^ 2 * q)
  rcases (Nat.Prime.dvd_mul hmp).mp hd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow h)
  · have := (Nat.prime_dvd_prime_iff_eq hmp hq).mp h
    omega

theorem not_semiprime_sq_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p ^ 2 * q = a * b := by
  rintro ⟨a, b, ha, hb, h⟩
  have key : ∀ a b : ℕ, a.Prime → b.Prime → p ^ 2 * q = a * b → p ∣ a → False := by
    intro a b ha hb h hpa
    have hpa' : p = a := (Nat.prime_dvd_prime_iff_eq hp ha).mp hpa
    subst hpa'
    have h' : p * q = b := by
      have : p * (p * q) = p * b := by rw [← h]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hpb : p = b := (Nat.prime_dvd_prime_iff_eq hp hb).mp ⟨q, h'.symm⟩
    rw [← hpb] at h'
    have : q = 1 := by
      have h2 : p * q = p * 1 := by rw [h', mul_one]
      exact Nat.eq_of_mul_eq_mul_left hp.pos h2
    exact hq.one_lt.ne' this
  have hdvd : p ∣ a * b := ⟨p * q, by rw [← h]; ring⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h1 | h1
  · exact key a b ha hb h h1
  · exact key b a hb ha (by rw [h, mul_comm]) h1

/-- If `p^3` is the greatest member of its class and `q > p` is prime, there is a prime `r` with
`p^3 < r^2 ≤ p^2 q`. -/
theorem prime_between_of_occurs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h : occurs (p ^ 3)) : ∃ r : ℕ, r.Prime ∧ p ^ 3 < r ^ 2 ∧ r ^ 2 ≤ p ^ 2 * q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, -, ⟨-, -, -, hcard, -⟩, hub⟩ := h
  have hp2 := hp.two_le
  have hlt : p ^ 3 < p ^ 2 * q := by
    have : p ^ 3 = p ^ 2 * p := by ring
    rw [this]
    exact Nat.mul_lt_mul_of_pos_left hpq (by positivity)
  have hmf := minFac_sq_mul hp hq hpq
  have hmem : p ^ 2 * q ∈ candidates k := by
    refine ⟨by nlinarith, ?_, ?_, ?_, not_semiprime_sq_mul hp hq⟩
    · rw [show p ^ 2 * q = p * (p * q) by ring]
      exact Nat.not_prime_mul (by omega) (by nlinarith [hq.two_le])
    · rw [hmf]
      exact Nat.le_sqrt'.mpr (Nat.le_mul_of_pos_right _ hq.pos)
    · rw [← hcard, hmf, hp.pow_minFac (by decide)]
      congr 1
      ext r
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨hr1, hr2⟩, hr3⟩
        refine ⟨⟨?_, hr2⟩, hr3⟩
        rw [Nat.le_sqrt'] at hr1 ⊢
        by_contra hnot
        exact absurd hr1 (not_le.mpr (hcon r hr2 (not_le.mp hnot)))
      · rintro ⟨⟨hr1, hr2⟩, hr3⟩
        refine ⟨⟨?_, hr2⟩, hr3⟩
        rw [Nat.le_sqrt'] at hr1 ⊢
        omega
  have := hub hmem
  omega

/-- The first assertion of the target forces a prime in `(p^(3/2), p·√q]` for all primes
`p < q` with `p ≠ 3`; in particular for twin primes `p`, `p + 2`. -/
theorem prime_between_of_main
    (main1 : ∀ p : ℕ, p.Prime → (occurs (p ^ 3) ↔ p ≠ 3))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h3 : p ≠ 3) :
    ∃ r : ℕ, r.Prime ∧ p ^ 3 < r ^ 2 ∧ r ^ 2 ≤ p ^ 2 * q :=
  prime_between_of_occurs hp hq hpq ((main1 p hp).mpr h3)

end CubeClasses

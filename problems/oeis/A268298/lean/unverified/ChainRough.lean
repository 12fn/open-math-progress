import ChainCenter
open Finset OMA.S_oeis_a268298
namespace A268298

lemma prime_pair_nonsquare {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ha : Odd a) (x : ℕ) : x^2 ≠ p^a*q^b := by
  intro hx
  have h := congrArg (fun n : ℕ => n.factorization p) hx
  have hp0 := hp.pos
  have hq0 := hq.pos
  simp only [Nat.factorization_mul (by positivity : p^a ≠ 0) (by positivity : q^b ≠ 0),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    hp.factorization_self,hq.factorization,Finsupp.single_eq_of_ne hne,mul_zero,add_zero,mul_one] at h
  obtain ⟨u,hu⟩ := ha
  omega

theorem rough_prime_times_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3)
    (hbig : 6912 ≤ q) (r : ℕ) : a (p*q^r)≠1 := by
  rcases lt_trichotomy p q with h|h|h
  · exact larger_power hq hp (by omega) hp3 h r
  · subst p
    rw [← pow_succ']
    exact prime_power hq (by omega) (by omega)
  by_cases hr : r=0
  · simpa [hr] using prime_cofactor hp hp3 0
  have h1 : q ≤ q^r := Nat.le_self_pow hr _
  have hl : 10616832 ≤ p*q^r := by nlinarith [Nat.mul_le_mul hbig (hbig.trans h1)]
  have hn : ∀ z : ℕ, z^2 ≠ p*q^r := by
    simpa only [pow_one] using prime_pair_nonsquare (a:=1) (b:=r) hp hq h.ne' (by decide)
  intro he
  have hc := (chain_center hq hp.pos ((hp.odd_of_ne_two (by omega)).mul
    (hq.odd_of_ne_two (by omega)).pow) (pq_free hp hq (by omega) h r) hl hn he).1 hbig
  rw [hp.divisors] at hc
  have := hp.one_lt
  simp [show (1:ℕ) ≠ p by omega] at hc

theorem rough_square_times_odd {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hbig : 7962624 ≤ q) (hr : Odd r) : a (p^2*q^r)≠1 := by
  by_cases h : p=q
  · subst p
    rw [← pow_add];exact prime_power hq (by omega) (by omega)
  have h1 : q ≤ q^r := Nat.le_self_pow hr.pos.ne' _
  have hl : 10616832 ≤ p^2*q^r := by nlinarith [Nat.mul_le_mul (by nlinarith : 25≤p^2) (hbig.trans h1)]
  have hn : ∀ z : ℕ, z^2 ≠ p^2*q^r := by
    rw [mul_comm]
    exact prime_pair_nonsquare hq hp (Ne.symm h) hr
  have h3 : ¬3 ∣ p^2*q^r := by
    intro he
    rcases Nat.prime_three.dvd_or_dvd he with h|h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  intro he
  have hc := (chain_center hq (pow_pos hp.pos _) ((hp.odd_of_ne_two (by omega)).pow.mul
    (hq.odd_of_ne_two (by omega)).pow) h3 hl hn he).2.1 hbig
  rw [Nat.divisors_prime_pow hp,card_map,card_range] at hc
  omega

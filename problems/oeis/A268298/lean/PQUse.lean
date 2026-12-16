import PQJoin
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_small_result {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq7 : 7 ≤ q) (hu : q<100)
    (hqp : 6*q<p) (he : a (p*q^2)=1) (hn : ¬(q=47 ∧ p=643))
    (h : (3*p < q^2 ∧ q^2 < 8*p) ∨ (3*q^2 < p ∧ p < 8*q^2)) : False := by
  have h0 : 0<q := by omega
  have hi : p/q < 800 := (Nat.div_lt_iff_lt_mul h0).mpr (by nlinarith [show p<8*q^2 by omega])
  have hr := pq_remainder hp hq (by omega) (by omega) he
  have h1 := pq_line_member (T:=pqRest q) hr (pq_shorts ⟨q,hu⟩ hq7 hq ⟨p/q,hi⟩)
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p%3≠0 := fun h => (by omega : 3≠p)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h))
  simp only [pqRest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h1
  rcases h with h|h
  · have hd := pq_low_dvd hp hq (by omega) hqp he h.1
    have hd' : (pqLow p q).natAbs%p=0 := Nat.mod_eq_zero_of_dvd (Int.natAbs_dvd_natAbs.mpr hd)
    omega
  have hd := pq_high_dvd hp hq (by omega) hqp he h.1
  have hd' : (pqHigh q).natAbs%p=0 := Nat.mod_eq_zero_of_dvd (Int.natAbs_dvd_natAbs.mpr hd)
  omega

lemma pq_low_result {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq100 : 100 ≤ q)
    (hqp : 6*q<p) (he : a (p*q^2)=1) (h : 107*p ≤ 20*q^2 ∧ 5*q^2 ≤ 28*p)
    (hh : pqLowRow q=true) : False := by
  have hq0 := hq.pos
  have hp0 := hp.pos
  have hd := pq_low_dvd hp hq (by omega) hqp he (by omega)
  have hi : (q^2+1)/p=5 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hj : (3*q^2+1)/p=16 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [pqLow,hi,hj,show fastC 5 3=10 by decide] at hd
  apply pq_exclude hp (by omega) (pq_remainder hp hq (by omega) (by omega) he) hd hh
  · apply (Nat.le_div_iff_mul_le hq0).mpr
    have hx := Nat.mul_le_mul_right q (Nat.div_mul_le_self (5*q) 28)
    nlinarith
  apply (Nat.div_lt_iff_lt_mul hq0).mpr
  have h1 := Nat.mul_le_mul_right q (by omega : 5*q ≤ 28*(5*q/28)+27)
  have h2 := Nat.mul_le_mul_right q (by omega : q ≤ 100*(q/100)+99)
  nlinarith

lemma pq_high_result {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq100 : 100 ≤ q)
    (hqp : 6*q<p) (he : a (p*q^2)=1) (h : 107*q^2 ≤ 20*p ∧ 5*p ≤ 28*q^2)
    (hq' : q<1152) (hh : pqHighRow q=true) : False := by
  have hq0 := hq.pos
  have hd := pq_high_dvd hp hq (by omega) hqp he (by nlinarith)
  apply pq_exclude hp (by omega) (pq_remainder hp hq (by omega) (by omega) he) hd hh
  · apply (Nat.le_div_iff_mul_le hq0).mpr
    have hx := Nat.mul_le_mul_right q (Nat.div_mul_le_self (107*q) 20)
    nlinarith
  apply (Nat.div_lt_iff_lt_mul hq0).mpr
  have h1 := Nat.mul_le_mul_right q (by omega : 107*q ≤ 20*(107*q/20)+19)
  nlinarith

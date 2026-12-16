import PQAlgebra
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_avoid_front {p q : ℕ} (h18 : 18 ≤ q) (hqp : q<p)
    (h1 : q ∣ p-4 ∨ q ∣ p+1) : ¬q ∣ p-1 ∧ ¬q ∣ 3*p-1 := by
  constructor
  · intro h
    rcases h1 with h1|h1
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub h h1)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub h1 h)
  intro h
  rcases h1 with h1|h1
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub h (dvd_mul_of_dvd_right h1 3))
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub (dvd_mul_of_dvd_right h1 3) h)

set_option maxHeartbeats 800000 in
lemma pq_four_front {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h18 : 18 ≤ q) (hqp : q<p)
    (h : 3*p+1<q^2) (he : a (p*q^4)=1) : (q:ℤ)^4 ∣ interior q 2 3 p := by
  have hq5 : 5 ≤ q := by omega
  have hd := pq_seed_lt (b:=0) (i:=1) hp hq hq5 hqp (by decide) (by decide) h he
  obtain ⟨hp1,hp3⟩ := pq_avoid_front h18 hqp (pq_second_mod hp hq hq5 hqp hd)
  have hc := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have hs := split_boundary (k:=0) hq hc hp.pos 2 (pq_free hp hq hq5 hqp 4)
  rw [pow_zero,one_mul,pow_one,show 2+2=4 by decide,he,sub_self] at hs
  have hq4 : 3*p+1<q^4 := h.trans_le (Nat.pow_le_pow_right hq.pos (by decide))
  have hb {u v : ℕ} (hu : 0<u) (hv : 1<v) (hv' : v≤3*p) (hn : ¬q ∣ v-1) :
      (q:ℤ)^4 ∣ G (u*q^4) v := by
    rw [G_F hv (by have := Nat.le_mul_of_pos_left (q^4) hu;omega)]
    exact Int.modEq_zero_iff_dvd.mp (F_mod hq (dvd_mul_left _ _) (by have := hq.pos;positivity) hv hn)
  rw [show interior q 2 3 p = -boundary q 4 3 p by omega,dvd_neg,boundary,
    prime_anti hp (fun f g => G (3*g*q^4) f - G (f*q^4) (3*g)),one_mul,mul_one,
    G_unit (show 2<3*p*q^4 by have := Nat.le_mul_of_pos_left (q^4) (by omega : 0<3*p);omega)]
  have hq0 := hb (by decide : 0<1) (by omega : 1<3*p) le_rfl hp3
  rw [one_mul] at hq0
  exact dvd_add (dvd_sub (dvd_zero _) hq0)
    (dvd_sub (hb (by decide) (by omega) (by omega) hp1) (hb hp.pos (by decide) (by omega)
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))))

import MiddleNarrow
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_three_free {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p) :
    ¬3 ∣ p*q^2 := by
  intro h
  rcases Nat.prime_three.dvd_or_dvd h with h|h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h;omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
    (Nat.prime_three.dvd_of_dvd_pow h)
  omega

lemma pq_equation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^2)=1) :
    G (3*(p*q)) q + G (3*p) (q^2) + G (3*q^2) p + G (3*q) (p*q) + G 3 (p*q^2)=0 := by
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hqp))
  have h := residual (k:=0) (Nat.mul_pos hp.pos (pow_pos hq.pos 2)) (pq_three_free hp hq hq5 hqp)
  rw [pow_zero,one_mul,he,sub_self,pow_one,
    sum_prime_factor hq hc 2 (fun x y => G (3*y) x),
    prime_anti hp (fun f g => ∑ j ∈ range (2+1), G (3*(g*q^(2-j))) (f*q^j))] at h
  simp only [sum_range_succ,sum_range_zero,zero_add,tsub_zero,show 2-1=1 by decide, tsub_self,
    pow_zero,pow_one,mul_one,one_mul,G_unit (by have := Nat.mul_pos hp.pos (pow_pos hq.pos 2);omega : 2<3*(p*q^2))] at h
  omega

def pqLucas (p q l : ℕ) : ℤ :=
  lucasG l (3*(p*q)) q + lucasG l (3*p) (q^2) + lucasG l (3*q^2) p +
    lucasG l (3*q) (p*q) + lucasG l 3 (p*q^2)

lemma pq_lucas {p q l : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^2)=1) (hl : l.Prime) : pqLucas p q l % (l:ℤ)=0 := by
  have h := ((((lucasG_mod hl (3*(p*q)) q).add (lucasG_mod hl (3*p) (q^2))).add
    (lucasG_mod hl (3*q^2) p)).add (lucasG_mod hl (3*q) (p*q))).add (lucasG_mod hl 3 (p*q^2))
  rw [pq_equation hp hq hq5 hqp he] at h
  simpa only [Int.ModEq,Int.zero_emod,pqLucas] using h.symm

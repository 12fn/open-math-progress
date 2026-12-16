import PQOddLead
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_between {q x k : ℕ} (hl : k*q<x) (hu : x<(k+1)*q) : ¬ q ∣ x := by
  rintro ⟨m,rfl⟩
  rw [mul_comm q m] at hl hu
  have := lt_of_mul_lt_mul_right hl (Nat.zero_le _)
  have := lt_of_mul_lt_mul_right hu (Nat.zero_le _)
  omega

lemma pq_odd_big {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (h29 : 29 ≤ q)
    (hl : 107*q ≤ 20*p) (hu : 5*p ≤ 28*q) (he : a (p*q^(2*s+3))=1) : False := by
  have h0 := hq.pos
  have h1 : avoids q 1 p := by
    rw [avoids,pow_one]
    exact .inr ⟨pq_between (k:=5) (by omega) (by omega),pq_between (k:=5) (by omega) (by omega)⟩
  have h2 : avoids q 1 (3*p) := by
    rw [avoids,pow_one]
    exact .inr ⟨pq_between (k:=16) (by omega) (by omega),pq_between (k:=16) (by omega) (by omega)⟩
  rw [show 2*s+3=1+2*s+2 by omega] at he
  have hh := pq_odd_test hp hq (by omega) (by omega)
    (pq_seed hp hq (by omega) (by omega) (by decide) (by omega) h1 h2 he)
  have h5 : p/q=5 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h16 : 3*p/q=16 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [pqOddTest,if_pos (by omega : 3*q<p),h5,h16,show Nat.choose 5 3=10 by decide] at hh
  have hd : q ∣ 2*(p-7) := by
    have : (q:ℤ) ∣ ↑(2*(p-7):ℕ) := by
      convert! hh using 1
      omega
    exact_mod_cast this
  exact pq_between (x:=p-7) (k:=5) (q:=q) (by omega) (by omega)
    ((hq.dvd_or_dvd hd).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))

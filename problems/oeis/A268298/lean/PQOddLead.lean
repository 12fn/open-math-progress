import PQSeed
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_odd_choose {q : ℕ} (hq : q.Prime) (ho : Odd q) (p : ℕ) :
    D (p*q) (3*q^2) ≡ (q:ℤ)^2*(3*↑((p/q).choose 3)) [ZMOD (q:ℤ)^3] := by
  have : Fact q.Prime := ⟨hq⟩
  have h0 := hq.pos
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div (n:=p*q) (k:=3*q*q) (p:=q)
  have h2 := Choose.choose_modEq_choose_mod_mul_choose_div (n:=p) (k:=3*q) (p:=q)
  rw [Nat.mul_mod_left,Nat.mul_mod_left,Nat.mul_div_cancel _ h0,Nat.mul_div_cancel _ h0,Nat.choose_zero_right,Nat.cast_one,one_mul] at h1
  rw [Nat.mul_mod_left,Nat.mul_div_cancel _ h0,Nat.choose_zero_right,Nat.cast_one,one_mul] at h2
  rw [mul_assoc,← sq] at h1
  have he : Even (3*q^2-1) := by
    obtain ⟨v,hv⟩ := (by decide : Odd 3).mul (ho.pow (n:=2))
    exact ⟨v,by omega⟩
  rw [D,he.neg_one_pow,one_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_comm 3,mul_assoc]
  have h := ((h1.trans h2).mul_left 3).mul_left' (c:=(q:ℤ)^2)
  rw [← pow_succ] at h
  exact h

lemma pq_odd_lead {p q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (h : 3*q<p) :
    inner q 1 3 p ≡ -((q:ℤ)^2*(3*↑((p/q).choose 3))) - ↑(p*q^2) [ZMOD (q:ℤ)^3] := by
  have ho := hq.odd_of_ne_two (by omega)
  have h0 := hq.pos
  have hp0 : 0<p := by omega
  have h1 : 3*q^2+1 < p*q := by nlinarith
  have h2 : 3*q+1 < p*q^2 := by nlinarith [Nat.le_mul_of_pos_right p (by positivity : 0<q^2)]
  have h3 := F_first (d:=p*q^2) (b:=2) (e:=3*q) hq (dvd_mul_left _ _) (by positivity)
    (by omega) (dvd_mul_left _ _) (by nlinarith)
  have h4 := F_D_mod (x:=p*q) (y:=3*q^2) (a:=1) (b:=2) hq (by decide) (by decide)
    (by simp) (dvd_mul_left _ _) (by positivity) (by positivity)
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,pow_one]
  rw [G_swap,G_swap (3*q),G_F (by nlinarith : 1<3*q^2) h1,G_F (by omega : 1<3*q) h2,← sub_eq_add_neg]
  exact (h4.trans (pq_odd_choose hq ho p)).neg.sub h3

def pqOddTest (p q : ℕ) : Prop :=
  if 3*q<p then (q:ℤ) ∣ 2*(p:ℤ)+↑(3*p/q)-3*↑((p/q).choose 3)
  else (q:ℤ)^3 ∣ (q:ℤ)^2*(↑(3*p)+↑(3*p/q))+inner q 1 3 p

lemma pq_odd_test {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (h : (q:ℤ)^3 ∣ interior q 1 3 p) : pqOddTest p q := by
  have h0 : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h1 := inner_three hq (hq.odd_of_ne_two (by omega)) (by omega : q < 3*p)
  rw [inner_prime_sum hp] at h
  rw [← Int.modEq_zero_iff_dvd] at h
  rw [pqOddTest]
  split
  next hh =>
    have h2 := (h1.add (pq_odd_lead hq hq5 hh)).symm.trans h
    have h3 : (q:ℤ)^3 ∣ (q:ℤ)^2*(2*(p:ℤ)+↑(3*p/q)-3*↑((p/q).choose 3)) := by
      convert! Int.modEq_zero_iff_dvd.mp h2 using 1
      push_cast
      ring
    rwa [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero 2 h0)] at h3
  exact Int.modEq_zero_iff_dvd.mp ((h1.add_right _).symm.trans h)

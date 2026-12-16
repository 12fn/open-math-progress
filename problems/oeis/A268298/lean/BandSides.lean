import PeriodNull
open Finset OMA.S_oeis_a268298
namespace A268298

lemma odd_step {a b : ℕ} (ha : Odd a) (hb : Odd b) (h : a < b) : a+1 < b := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  omega

lemma band_early {p b m i t : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hto : Odd t)
    (hl : 2*p^b < 3*t) (hi : i < b+m) : p^i+1 < t*p^(b+2*m-i) := by
  have hp0 : 0 < p := by omega
  apply odd_step ho.pow (hto.mul ho.pow)
  have h := Nat.pow_le_pow_right hp0 (by omega : i+1 ≤ b+(b+2*m-i))
  rw [pow_succ,pow_add] at h
  have hh := Nat.mul_lt_mul_of_pos_right hl (by positivity : 0 < p^(b+2*m-i))
  rw [mul_assoc,mul_assoc 3] at hh
  have := Nat.mul_le_mul_left (p^i) hp
  omega

lemma band_late {p b m i t : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hto : Odd t)
    (hu : 2*t < 3*p^b) (hi : b+m ≤ i) (hi' : i ≤ b+2*m)
    (h : b+m < i ∨ t < p^b) : t*p^(b+2*m-i)+1 < p^i := by
  have hp0 : 0 < p := by omega
  apply odd_step (hto.mul ho.pow) ho.pow
  rcases h with h|h
  · have h' := Nat.pow_le_pow_right hp0 (by omega : b+(b+2*m-i)+1 ≤ i)
    rw [pow_succ,pow_add] at h'
    have hh := Nat.mul_lt_mul_of_pos_right hu (by positivity : 0 < p^(b+2*m-i))
    rw [mul_assoc,mul_assoc 3] at hh
    have := Nat.mul_le_mul_left (p^b*p^(b+2*m-i)) hp
    omega
  have hh := Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < p^(b+2*m-i))
  rw [← pow_add] at hh
  exact hh.trans_le (Nat.pow_le_pow_right hp0 (by omega))

lemma null_at_boundary {p b k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hb : 3 ≤ b)
    (ht : p^b < 3^(k+1)) (hu : 2*3^(k+1)<3*p^b)
    (he : a (3^k*p^(b+2))=1) : (3:ℤ) ∣ F (3^(k+1)*p-1) (p^(b+1)-1) := by
  have h1 := odd_step ((hp.odd_of_ne_two (by omega)).pow)
    ((by decide : Odd 3).pow) ht
  have h2 : p^2 ≤ 3^(k+1) := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ b)).trans ht.le
  have hh := size_right (j:=0) (m:=b+1) (k:=k) hp hp'
    (by rw [pow_succ p b,pow_one];nlinarith [Nat.mul_le_mul_right p h1])
    (by rw [pow_succ p b,pow_one];nlinarith [Nat.mul_lt_mul_of_pos_right hu hp.pos])
    (by simpa using h2) (by rw [show 0+1+(b+1)=b+2 by omega];exact he)
  rw [pow_zero,mul_one,pow_one,pow_succ p b] at hh
  exact last_lucas (by omega) (by omega) (by omega) (by omega)
    (fun h => by have := hp.eq_one_or_self_of_dvd 3 h;omega)

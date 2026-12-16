import NullPower
open Finset OMA.S_oeis_a268298
namespace A268298

lemma last_floor {p t b : ℕ} (hp : 5 ≤ p) (hb : 0 < b)
    (hl : p^b*p+2*t ≤ t*p) (hu : 2*(t*p)<2*(p^b*p)+5*t) :
    (p^(b+1)-2)/t = p-3 := by
  have hp0 : 0 < p := by omega
  have hbp := Nat.le_of_dvd (by positivity : 0 < p^b) (dvd_pow_self p hb.ne')
  have ht : 5 ≤ t := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right (by omega : t < p^b) hp0
    omega
  apply Nat.div_eq_of_lt_le
  · rw [pow_succ,mul_comm _ t,Nat.mul_sub]
    have := Nat.mul_le_mul_left t hp
    omega
  · rw [pow_succ,mul_comm _ t,mul_add,Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left t hp
    omega

lemma last_lucas {p k b : ℕ} (hp : 5 ≤ p) (hb : 0 < b)
    (hl : p^b*p+2*3^(k+1) ≤ 3^(k+1)*p)
    (hu : 2*(3^(k+1)*p)<2*(p^b*p)+5*3^(k+1)) (hc : ¬3 ∣ p) :
    (3:ℤ) ∣ F (3^(k+1)*p-1) (p^(b+1)-1) := by
  have hp0 : 0 < p := by omega
  have he := Nat.le_of_dvd (by positivity : 0 < p^(b+1)) (dvd_pow_self p (by omega))
  have hh := lucas_minus_power Nat.prime_three (by decide) hp0 (p^(b+1)-2) (k+1)
  rw [mul_comm p,show p^(b+1)-2+1=p^(b+1)-1 by omega,last_floor hp hb hl hu] at hh
  apply hh.dvd_iff.mpr
  rw [F,Nat.add_sub_cancel,← show p-1-2=p-3 by omega, Nat.choose_symm (by omega : 2 ≤ p-1)]
  apply dvd_mul_of_dvd_right
  suffices 3 ∣ (p-1).choose 2 by exact_mod_cast this
  have hh' : 3 ∣ (p-1).choose 2*2 := by
    rw [show 2=1+1 by rfl,Nat.choose_succ_right_eq,Nat.choose_one_right]
    exact Nat.prime_three.dvd_mul.mpr (by omega)
  exact (Nat.prime_three.dvd_mul.mp hh').resolve_right (by decide)

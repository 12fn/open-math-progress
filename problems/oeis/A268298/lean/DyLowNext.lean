import DyLowDigit
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_low_next {p r : ℕ} (hp : p.Prime) (hp8 : p%8=7)
    (h3 : ¬3 ∣ p*2^r) (he : a (p*2^r)=1) (hd : p+1 ∣ 3*2^r) :
    p*(p-1) ≤ 6*2^r := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hc := (Nat.coprime_two_left.mpr ho).pow_left r
  have hv : p+1 ∣ 2^r ∨ 3 ∣ p+1 := by
    by_cases hh : 3 ∣ p+1
    · exact .inr hh
    exact .inl ((Nat.prime_three.coprime_iff_not_dvd.mpr hh).symm.dvd_of_dvd_mul_left hd)
  have hh := sign_next_prime (k:=0) (r:=1) hp ho hc (by decide)
    (by simpa [mul_comm] using h3) (by simpa [mul_comm] using he)
    (by simpa using hd) (by simpa using hv)
  norm_num at hh
  omega

lemma dy_low_options {p D : ℕ} (hd : 16 ≤ D) (hm : D%3=1)
    (hl : 3*p ≤ 16*D+1) (hp : ¬3 ∣ p) (hw : D ∣ p+1) :
    p+1=2*D ∨ p+1=3*D ∨ p+1=5*D := by
  obtain ⟨d,he⟩ := hw
  have hu : d ≤ 5 := by
    by_contra! h
    have := Nat.mul_le_mul_left D (show 6 ≤ d by omega)
    omega
  interval_cases d <;> omega

lemma dy_low_few : dyFew 31 8 ∧ dyFew 47 8 := by
  unfold dyFew
  decide +kernel


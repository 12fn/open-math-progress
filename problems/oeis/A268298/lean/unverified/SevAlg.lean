import SevSum
open Finset OMA.S_oeis_a268298
namespace A268298


def sevE (p : ℤ) := p^6-p^5+p^4-p^3+p^2-p+1

lemma sev_K {p : ℤ} (hp : p ≡ 2 [ZMOD 3]) : p^4+p^2+1 ≡ 3 [ZMOD 9] := by
  have hd : (3:ℤ) ∣ p^2-1 := Int.modEq_zero_iff_dvd.mp
    (((hp.pow 2).sub_right 1).trans (by decide))
  rw [Int.modEq_iff_dvd,show 3-(p^4+p^2+1)= -((p^2-1)*(p^2-1+3)) by ring,dvd_neg]
  exact mul_dvd_mul hd (dvd_add hd (dvd_refl _))

lemma sev_E {p : ℤ} (hp : p ≡ 2 [ZMOD 3]) : sevE p ≡ 1 [ZMOD 3] := by
  have h := ((((((hp.pow 6).sub (hp.pow 5)).add (hp.pow 4)).sub (hp.pow 3)).add (hp.pow 2)).sub hp).add_right 1
  exact h.trans (by decide)

lemma sev_alg {p w f z j t c : ℤ} (ht : t ≠ 0) (hp : p ≡ 2 [ZMOD 3]) (hc : 3 ∣ c)
    (ha : t*3 ∣ (f-w)*(p^2-1))
    (hb : 2*w*(p^6-1) ≡ -(t*2*c) [ZMOD t*9])
    (hz : z ≡ j [ZMOD 3]) (hf : f*(p^7+1)=t*z) :
    9 ∣ 3*j+c := by
  have hk := sev_K hp
  have hk3 : (3:ℤ) ∣ p^4+p^2+1 := Int.modEq_zero_iff_dvd.mp
    ((hk.of_dvd (by decide : (3:ℤ) ∣ 9)).trans (by decide))
  have h0 : t*9 ∣ (f-w)*(p^2-1)*(p^4+p^2+1) := by
    rw [show t*9=t*3*3 by ring];exact mul_dvd_mul ha hk3
  have h1 : t*9 ∣ 2*f*(p^6-1)+t*2*c := by
    rw [Int.modEq_iff_dvd] at hb
    convert! dvd_sub (dvd_mul_of_dvd_right h0 2) hb using 1
    ring
  have h2 : (9:ℤ) ∣ (z*(p-1)*(p^4+p^2+1)+c*sevE p)*2 := by
    apply (mul_dvd_mul_iff_left ht).mp
    convert! dvd_mul_of_dvd_left h1 (sevE p) using 1
    unfold sevE
    linear_combination -2*(p-1)*(p^4+p^2+1)*hf
  have h3 : (9:ℤ) ∣ z*(p-1)*(p^4+p^2+1)+c*sevE p :=
    (Nat.prime_iff_prime_int.mp Nat.prime_three).pow_dvd_of_dvd_mul_right 2 (by decide : ¬(3:ℤ) ∣ 2) h2
  have h4 : c*sevE p ≡ c [ZMOD 9] := by
    rw [Int.modEq_iff_dvd,show c-c*sevE p=c*(1-sevE p) by ring]
    exact mul_dvd_mul hc (Int.modEq_iff_dvd.mp (sev_E hp))
  have h5 : z*(p-1)*(p^4+p^2+1) ≡ 3*j [ZMOD 9] := by
    apply (hk.mul_left _).trans
    have h := (hz.mul ((hp.sub_right 1).trans (show (2:ℤ)-1 ≡ 1 [ZMOD 3] by decide))).mul_right' (c:=3)
    simpa only [mul_one,mul_comm j 3,show (3:ℤ)*3=9 by decide] using h
  exact (h5.add h4).dvd_iff.mp h3


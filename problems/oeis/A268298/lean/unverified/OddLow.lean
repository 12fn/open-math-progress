import OddRateTest
open Finset OMA.S_oeis_a268298
namespace A268298

lemma dy_odd_low_digit {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 4  ≤  s)
    (hl : 2^((2*s+1))<24*p) (hu : 3*p  ≤  2^((2*s+1))+1)
    (h3 : ¬3 ∣ p*2^((2*s+1))) (he : a (p*2^((2*s+1)))=1) :
    (p+1)*64=3*2^((2*s+1)) ∨ 2^((2*(s-2)+1)) ∣ p+1 := by
  have hk : 256  ≤  2^((2*s+1)) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8 ≤ (2*s+1))
  have hp4 : p%4=3 := by omega
  have hb := dy_edge (by omega : 2 ≤ (2*s+1)) hp hp4 (by omega : p+1 < 3*2^((2*s+1)))
  have hh : 2^(3+((2*s+1)-3)) ∣ 2^((2*s+1)) := by rw [show 3+((2*s+1)-3)=(2*s+1) by omega]
  have hb' := choose_front Nat.prime_two hh (by omega) (by omega : 1 < 3*p)
    (by norm_num;omega)
  rw [show (2*s+1)-3+1=(2*s+1)-2 by omega] at hb'
  have hd : (2:ℤ)^((2*s+1)-2) ∣ boundary 2 ((2*s+1)) 3 p :=
    (dvd_add_left hb').mp ((pow_dvd_pow _ (by omega : (2*s+1)-2  ≤  (2*s+1)-1)).trans hb)
  have hw : 2^((2*s+1)) = 2^((2*(s-3)+1))*64 := by
    rw [show (64:ℕ)=2^6 by decide,← pow_add,show (2*(s-3)+1)+6=(2*s+1) by omega]
  by_cases h : 64*p  ≤  3*2^((2*s+1))
  · left
    have hz : 2^((2*(s-3)+1))=2^(2*(s-3)-1)*4 := by
      rw [show (4:ℕ)=2^2 by decide,← pow_add,show 2*(s-3)-1+2=(2*(s-3)+1) by omega]
    obtain ⟨d,hd'⟩ := dy_digits_odd hp hp8 h3 he (by omega : s-3 ≤ s)
      ((pow_dvd_pow _ (by omega : s+(s-3)+1  ≤  (2*s+1)-2)).trans hd) (by omega)
    have h1 : 3  ≤  d := by
      by_contra! h'
      have := Nat.mul_le_mul_left (2^((2*(s-3)+1))) (show d ≤ 2 by omega)
      omega
    have h2 : d ≤ 3 := by
      by_contra! h'
      have := Nat.mul_le_mul_left (2^((2*(s-3)+1))) (show 4 ≤ d by omega)
      omega
    rw [show d=3 by omega] at hd'
    omega
  right
  have hz : 2*(s-2)-1=(2*(s-3)+1) := by omega
  exact dy_digits_odd hp hp8 h3 he (by omega) (by rw [show s+(s-2)+1=(2*s+1)-2 by omega];exact hd)
    (by rw [hz];omega)


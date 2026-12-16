import SevAlg
open Finset OMA.S_oeis_a268298
namespace A268298


lemma sev_upper {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (ht : p^5 < 3^(k+1)) (hu : 2*3^(k+1)<3*p^5)
    (he : a (3^k*p^7)=1) :
    2*G (3^(k+1)*p) (p^6)*((p:ℤ)^6-1) ≡ -((3:ℤ)^(k+1)*2*(p-2:ℤ)) [ZMOD (3:ℤ)^(k+1)*9] := by
  have h1 := odd_step ((hp.odd_of_ne_two (by omega)).pow)
    ((by decide : Odd 3).pow) ht
  have h2 : p^2 ≤ 3^(k+1) := (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 5)).trans ht.le
  have hh := size_right (j:=0) (m:=5+1) (k:=k) hp hp'
    (by rw [pow_succ p 5,pow_one];nlinarith [Nat.mul_le_mul_right p h1])
    (by rw [pow_succ p 5,pow_one];nlinarith [Nat.mul_lt_mul_of_pos_right hu hp.pos])
    (by simpa using h2) he
  rw [pow_zero,mul_one,pow_one] at hh
  have hpt := (Nat.le_self_pow (by decide : 5 ≠ 0) p).trans_lt ht
  have heq := rel_middle_shift (by omega : 5 ≤ p) (hp.odd_of_ne_two (by omega)) hpt hh.1 hh.2
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_one,
    Nat.cast_ofNat] at heq
  have hc := seventh_class hp (by omega) he
  have hd : (3:ℤ) ∣ (p:ℤ)-2 := by
    have : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
    exact Int.modEq_iff_dvd.mp this.symm
  have hf : 1 < p^6 := one_lt_pow₀ hp.one_lt (by decide)
  have hr := (rel_front Nat.prime_three hp.pos (by simp : 3^0 ∣ p) hf (k+1)).scale 2
  rw [mul_comm p (3^(k+1)),Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    mul_right_comm (F (p-1) _),heq] at hr
  have hm := hr.modEq (b:=k+1+1) Nat.prime_three (by
    rw [pow_succ]
    rw [mul_comm ((_ - _) * (_ - _)),neg_mul]
    exact dvd_neg.mpr (mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)))
  norm_num only [Nat.reduceAdd] at hh
  rw [G_F hf (by omega),mul_assoc]
  have hx : (3:ℤ) ∣ (p:ℤ)+1 := by convert! dvd_add hd (dvd_refl (3:ℤ)) using 1;ring
  norm_num only [Nat.cast_ofNat] at hm
  rw [show 0+1+(k+1+1)=k+1+2 by omega,pow_add _ (k+1) 2,show (3:ℤ)^2=9 by decide] at hm
  rw [mul_comm 2 (F _ _ * _)]
  apply hm.trans
  rw [Int.modEq_iff_dvd]
  convert! mul_dvd_mul (dvd_refl ((3:ℤ)^(k+1))) (mul_dvd_mul hx hd |> fun h => dvd_mul_of_dvd_left h ((p:ℤ)-2)) using 1
  ring


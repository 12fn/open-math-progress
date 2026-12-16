import AnyScale
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pair_lift {u A B x y : ℕ} (h : x ≡ y [MOD 3]) (h1 : u ∣ A)
    (h2 : B=x*A) : B ≡ y*A [MOD 3*u] := by
  rw [h2]
  exact (h.mul_right' A).of_dvd (mul_dvd_mul_left _ h1)

lemma pair_equal_lift {p q z u : ℕ} (hp : 1<p) (hq : 1<q)
    (hp1 : p ≡ 1 [MOD 3]) (hq1 : q ≡ 1 [MOD 3])
    (hp' : u ∣ p-1) (hq' : u ∣ q-1) (hu : 3 ∣ u) (hu2 : u.Coprime 2)
    (hd : 9*u ∣ (p*(p-1)+q*(q-1))*(p*q+1)+(p-1)*(q-1)*z) :
    3*u ∣ p+q-2 := by
  have hc : p*q+1 ≡ 2 [MOD 3] := (hp1.mul hq1).add_right 1
  have ha := pair_lift (hp1.mul hc) hp' (show p*(p-1)*(p*q+1)=p*(p*q+1)*(p-1) by ring)
  have hb := pair_lift (hq1.mul hc) hq' (show q*(q-1)*(p*q+1)=q*(p*q+1)*(q-1) by ring)
  have hz : 3*u ∣ (p-1)*(q-1)*z := dvd_mul_of_dvd_left (mul_dvd_mul (hu.trans hp') hq') _
  rw [add_mul] at hd
  have h := ((ha.add hb).add (Nat.modEq_zero_iff_dvd.mpr hz)).dvd_iff (dvd_refl (3*u))
  have h' := h.mp ((mul_dvd_mul_right (by decide : 3 ∣ 9) u).trans hd)
  rw [add_zero,← mul_add,show p-1+(q-1)=p+q-2 by omega] at h'
  change 3*u ∣ 2*(p+q-2) at h'
  exact ((show Nat.Coprime 3 2 by decide).mul_left hu2).dvd_of_dvd_mul_left h'

lemma pair_mixed_lift {p q z u : ℕ} (hp : 1<p) (hq : 1<q)
    (hq1 : q ≡ 2 [MOD 3]) (hz : z ≡ 1 [MOD 3])
    (hp' : u ∣ p-1) (hq' : u ∣ q+1) (hu : 3 ∣ u)
    (hd : 9*u ∣ (p*(p-1)+q*(q-1))*(p*q+1)+(p-1)*(q-1)*z) :
    3*u ∣ p+q := by
  have hc : u ∣ p*q+1 := by
    rw [show p*q+1=(p-1)*q+(q+1) by rw [Nat.sub_mul,one_mul];have := Nat.le_mul_of_pos_left q (by omega : 0<p);omega]
    exact dvd_add (dvd_mul_of_dvd_left hp' _) hq'
  have hq2 : q-1 ≡ 1 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have ha : 3*u ∣ p*(p-1)*(p*q+1) := mul_dvd_mul (dvd_mul_of_dvd_right (hu.trans hp') _) hc
  have hb := pair_lift (hq1.mul hq2) hc rfl
  have hv := pair_lift (hq2.mul hz) hp' (show (p-1)*(q-1)*z=(q-1)*z*(p-1) by ring)
  rw [add_mul] at hd
  have h := (((Nat.modEq_zero_iff_dvd.mpr ha).add hb).add hv).dvd_iff (dvd_refl (3*u))
  have h' := h.mp ((mul_dvd_mul_right (by decide : 3 ∣ 9) u).trans hd)
  change 3*u ∣ 0+2*(p*q+1)+1*(p-1) at h'
  have hp1 : p ≡ 1 [MOD 3] := (Nat.modEq_iff_dvd' hp.le).mpr (hu.trans hp') |>.symm
  have hh := pair_lift hp1 hq' (show p*(q+1)=p*(q+1) by rfl)
  have he : 3*u ∣ 2*p*(q+1)+(q+1) := by
    rw [mul_assoc]
    apply ((hh.mul_left 2).add_right (q+1)).dvd_iff (dvd_refl _)|>.mpr
    rw [one_mul,show 2*(q+1)+(q+1)=3*(q+1) by ring]
    exact mul_dvd_mul_left _ hq'
  apply (Nat.dvd_add_right h').mp
  rw [show 0+2*(p*q+1)+1*(p-1)+(p+q)=2*p*(q+1)+(q+1) by rw [one_mul,mul_assoc,mul_add p,mul_one,mul_add];omega]
  exact he

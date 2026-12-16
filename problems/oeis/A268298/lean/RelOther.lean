import SevDigit
open Finset OMA.S_oeis_a268298
namespace A268298


lemma rel_middle_other {p q J : ℕ} (hp : p ≡ 2 [MOD 3]) (hq : q ≡ 1 [MOD 3])
    (hJ : ¬3 ∣ J) (h : middleTest p q J) :
    ∀ i : ℕ, 3^(i+1) ∣ J*(q-1) ∨ 3^(i+1) ∣ (p-2)*(p+1) →
      3^(i+2) ∣ J*(q-1)+(p-2)*(p+1) := by
  have ha : p-1 ≡ 1 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have hb : q-1 ≡ 0 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have hc : p*q+1 ≡ 0 [MOD 3] := ((hp.mul hq).add_right 1).trans (by decide)
  have hd : p-2 ≡ 0 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have hq1 : 1 ≤ q := by rw [Nat.ModEq] at hq;omega
  apply pair_lift_induct (dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp hb) _)
    (dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp hd) _)
  intro i hx hy
  have hq' := (Nat.prime_iff.mp Nat.prime_three).pow_dvd_of_dvd_mul_left _ hJ hx
  have h1 : 3^(i+2) ∣ 2*q*(q-1)*(p*q+1) := by
    rw [pow_succ _ (i+1)]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hq' _) (Nat.modEq_zero_iff_dvd.mp hc)
  have h2 : p*(p-1)^2*(p-2)*(p*q+1) ≡ 2*((p-2)*(p+1)) [MOD 3^(i+2)] := by
    have hx' : 3^(i+2) ∣ p*(p-1)^2*p*(q-1)*(p-2) := by
      rw [pow_succ _ (i+1)]
      exact mul_dvd_mul (dvd_mul_of_dvd_right hq' _) (Nat.modEq_zero_iff_dvd.mp hd)
    rw [show p*q+1=p+1+p*(q-1) by rw [Nat.mul_sub,Nat.mul_one];have := Nat.mul_le_mul_left p hq1;omega,
      show p*(p-1)^2*(p-2)*(p+1+p*(q-1))=p*(p-1)^2*((p-2)*(p+1))+p*(p-1)^2*p*(q-1)*(p-2) by ring]
    have hh : p*(p-1)^2 ≡ 2 [MOD 3] := (hp.mul (ha.pow 2)).trans (by decide)
    simpa only [add_zero] using (rel_transfer hh hy).add (Nat.modEq_zero_iff_dvd.mpr hx')
  have h3 : 2*(p-1)*(q-1)*J ≡ 2*(J*(q-1)) [MOD 3^(i+2)] := by
    rw [show 2*(p-1)*(q-1)*J=2*(p-1)*(J*(q-1)) by ring]
    exact rel_transfer ((ha.mul_left 2).trans (by decide)) hx
  have hdv := pow_dvd_pow 3 (Nat.le_succ (i+1))
  have ht := h (i+1) (hdv.trans h1) ((h2.dvd_iff hdv).mpr (dvd_mul_of_dvd_right hy _))
    ((h3.dvd_iff hdv).mpr (dvd_mul_of_dvd_right hx _))
  have hv := ((((Nat.modEq_zero_iff_dvd.mpr h1).add h2).add h3).dvd_iff (dvd_refl _)).mp ht
  rw [zero_add,← mul_add,add_comm ((p-2)*(p+1))] at hv
  exact (Nat.prime_iff.mp Nat.prime_three).pow_dvd_of_dvd_mul_left _ (by decide : ¬3 ∣ 2) hv


import FourthBounds
namespace RieselBatch

theorem second_digit (m F p q C a x : ℕ) (hf : 2 < F^2)
    (hpq : p ≤ q) (he : m = p*q) (hmod : (m+1)%3 = 2)
    (hm : m+1 = F^3*C) (hx : x ≤ p+2) (har : p*x+1 = (F*a)^2) :
    ∃ b, 0 < b ∧ F*C = a^2+b*p := by
  have hd : F^2 ∣ m+1 := by rw [hm]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _
  have hcp : Nat.Coprime (F^2) p :=
    Nat.Coprime.of_dvd_left hd (Nat.Coprime.of_dvd_right
      (show p ∣ m by rw [he]; exact dvd_mul_right _ _)
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m)))
  have eq : p*q+1 ≡ p*x+1 [MOD F^2] := by
    rw [← he, har]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2)).symm
  have hw := Nat.ModEq.cancel_left_of_coprime hcp
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) eq)
  have hlt : x < q := by
    by_contra! h
    have hxq : q = x := by
      by_contra hn
      have := Nat.le_of_dvd (show 0 < x-q by omega) hw.dvd'
      omega
    rw [he, hxq, har] at hmod
    exact nonsq3 _ hmod
  obtain ⟨b, hb⟩ := hw.symm.dvd'
  have hb0 : 0 < b := by
    by_contra! hz
    rw [show b=0 by omega, mul_zero] at hb
    omega
  refine ⟨b, hb0, Nat.mul_left_cancel (show 0 < F^2 by omega) ?_⟩
  calc
    _ = F^3*C := by ring
    _ = p*(x+F^2*b)+1 := by rw [← hm,he,show x+F^2*b = q by omega]
    _ = (p*x+1)+F^2*(b*p) := by ring
    _ = _ := by rw [har]; ring

theorem split_digits (F C p a b : ℕ) (hp : 1 < p)
    (hf : 4*C < F) (h : F*a = p+1 ∨ F*a = p-1)
    (hb : 0 < b) (he : F*C = a^2+b*p) :
    0 < a ∧ ∃ d, C = a*b+d ∧ (F*d = a^2+b ∨ a^2 = F*d+b) := by
  have ha : 0 < a := by
    by_contra! hz
    rw [show a=0 by omega,mul_zero] at h
    omega
  have hh : F ≤ p+1 := by
    have := Nat.mul_le_mul_left F ha
    omega
  have hb' : b ≤ 2*C := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < F by omega)
    calc
      _ ≤ (2*p)*b := Nat.mul_le_mul_right _ (by omega)
      _ = 2*(b*p) := by ring
      _ ≤ 2*(F*C) := by omega
      _ = _ := by ring
  have hab : a*b < C+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := F)
    calc
      _ = b*(F*a) := by ring
      _ ≤ b*(p+1) := Nat.mul_le_mul_left _ (by omega)
      _ < _ := by rw [mul_add, mul_add F C, mul_one, mul_one]; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a*b ≤ C by omega)
  refine ⟨ha,d,hd,?_⟩
  rw [hd, mul_add, ← mul_assoc, mul_comm (F*a)] at he
  rcases h with h|h
  · rw [h, mul_add, mul_one] at he
    exact .inr (by omega)
  · have hp' : p = F*a+1 := by omega
    rw [hp', mul_add, mul_one] at he
    exact .inl (by omega)

end RieselBatch
#print axioms RieselBatch.second_digit
#print axioms RieselBatch.split_digits

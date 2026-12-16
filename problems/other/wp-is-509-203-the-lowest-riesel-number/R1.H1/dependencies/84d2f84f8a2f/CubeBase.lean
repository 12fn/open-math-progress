import Half
namespace RieselBatch

theorem nonsq3 (a : ℕ) : a^2 % 3 ≠ 2 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt a (by decide : 0 < 3)
  generalize a%3 = b at *
  interval_cases b <;> decide

theorem cofactor (m F p q r a : ℕ) (he : m = p*q)
    (hmod : (m+1)%3 = 2) (hd : F^2 ∣ m+1)
    (hq : q < F^2) (hr : r < F^2)
    (ha : F ∣ a) (har : p*r+1 = a^2) : False := by
  have hcp : Nat.Coprime (F^2) p :=
    Nat.Coprime.of_dvd_left hd (Nat.Coprime.of_dvd_right
      (show p ∣ m by rw [he]; exact dvd_mul_right _ _)
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left m)))
  have eq : p*q+1 ≡ p*r+1 [MOD F^2] := by
    rw [← he, har]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd ha 2)).symm
  have hw : q = r := (Nat.ModEq.cancel_left_of_coprime hcp
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) eq)).eq_of_lt_of_lt hq hr
  rw [he, hw, har] at hmod
  exact nonsq3 a hmod

theorem prohibit (m F p q : ℕ) (hp : 1 < p) (hpq : p ≤ q) (he : m = p*q)
    (hmod : (m+1)%3 = 2) (hd : F^2 ∣ m+1) (hs : 4*m < F^3)
    (hc : F ∣ p+1 ∨ F ∣ p-1) : False := by
  have hl : F ≤ p+1 := by
    rcases hc with h|h
    · exact Nat.le_of_dvd (by omega) h
    · exact (Nat.le_of_dvd (by omega : 0 < p-1) h).trans (by omega)
  have hq : 2*q < F^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := F)
    calc
      _ = (F*2)*q := by ring
      _ ≤ (4*p)*q := Nat.mul_le_mul_right _ (by omega)
      _ = 4*m := by rw [he]; ring
      _ < F^3 := hs
      _ = F*F^2 := by ring
  rcases hc with h|h
  · exact cofactor m F p q (p+2) (p+1) he hmod hd (by omega) (by omega) h (by ring)
  · apply cofactor m F p q (p-2) (p-1) he hmod hd (by omega) (by omega) h
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p from hp)
    rw [hx, Nat.add_sub_cancel_left, show 2+x-1=x+1 by omega]
    ring

end RieselBatch
#print axioms RieselBatch.prohibit

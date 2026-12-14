namespace A126326Powers

theorem power_exponent_coprime2310 (n k : ℕ) (x : ℤ)
    (h : A126326Squares.tail n = x^k) : k.Coprime 2310 := by
  have h11 : ¬11 ∣ k := by
    rintro ⟨j,rfl⟩
    exact tail_ne_power_multiple11 n j x h
  have hc11 : k.Coprime 11 :=
    ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr h11).symm
  change k.Coprime (210*11)
  exact Nat.coprime_mul_iff_right.mpr ⟨power_exponent_coprime n k x h,hc11⟩

end A126326Powers

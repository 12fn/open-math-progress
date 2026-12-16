theorem unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hz : 1 < Z) (eqn : x^b * X^c + 1 = Z^c) : b.Coprime c := by
  let d := b.gcd c
  let A := x^(b/d) * X^(c/d)
  let B := Z^(c/d)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left c hb
  have he : A^d + 1 = B^d := by
    dsimp [A,B,d]
    rwa [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left ..),
      Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  have hlt := (Nat.pow_lt_pow_iff_left hd.ne').mp (show A^d < B^d by omega)
  have gap := power_gap hlt hd
  have high := Nat.one_lt_pow (show c/d ≠ 0 by
    have h : c/d*d = c := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
    intro hn
    rw [hn, zero_mul] at h
    omega) hz
  change 1 < B at high
  change d = 1
  by_contra ne
  have := Nat.one_lt_pow (show d-1 ≠ 0 by omega) high
  omega

theorem difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t)
    (es : Z+1 = w^t) (eqn : w^a+1 = Z^c) : Z ≤ 3 := by
  have mod1 : 1 ≡ Z [MOD Z-1] := (Nat.modEq_iff_dvd' hz.le).mpr (dvd_refl _)
  have div : Z-1 ∣ w^a := by
    have h := mod1.pow c
    rw [one_pow, ← eqn] at h
    exact (by simpa using (Nat.modEq_iff_dvd' (by omega : 1 ≤ w^a+1)).mp h)
  have dv : Z-1 ∣ (Z+1)^a := by
    rw [es]
    exact div.trans (pow_dvd_pow_of_dvd (dvd_pow_self w (by omega : t ≠ 0)) a)
  have h2 : Z-1 ∣ 2^a := ((mod1.add_right 1).pow a).dvd_iff (dvd_refl _) |>.mpr dv
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  by_contra! h4
  have k2 : 2 ≤ k := by
    by_contra! hl
    interval_cases k <;> norm_num at hk <;> omega
  have div4 : 4 ∣ Z-1 := by rw [hk]; exact pow_dvd_pow 2 k2
  have ev : 2 ∣ w := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ w^t by rw [← es]; omega)
  have div4' : 4 ∣ Z+1 := by
    rw [es]
    exact (pow_dvd_pow_of_dvd ev 2).trans (pow_dvd_pow w ht)
  omega


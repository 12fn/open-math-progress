import Mathlib

/-- Firoozbakht's inequality `b < a^(1+1/n)` over the reals is equivalent to the
integer inequality `b^n < a^(n+1)`. -/
theorem firoozbakht_iff_nat (a b n : ℕ) (ha : 0 < a) (hn : 1 ≤ n) :
    ((b : ℝ) < (a : ℝ) ^ (1 + 1 / (n : ℝ))) ↔ b ^ n < a ^ (n + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnpos : 0 < n := hn
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (0 : ℝ) ≤ b := by positivity
  have hpos : (0 : ℝ) ≤ (a : ℝ) ^ (1 + 1 / (n : ℝ)) := by positivity
  have key : ((a : ℝ) ^ (1 + 1 / (n : ℝ))) ^ n = (a : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha'.le]
    have : (1 + 1 / (n : ℝ)) * (n : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [this, Real.rpow_natCast]
  rw [← pow_lt_pow_iff_left₀ hb hpos hnpos.ne', key]
  exact_mod_cast Iff.rfl

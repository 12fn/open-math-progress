import Mathlib
namespace OMA.A070931Work

def expected (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 64
  else if n = 3 then 68 else if n = 4 then 120 else (n-2)^6

open PowerSeries

lemma expected_generating_function :
    (mk fun n => (expected n : ℚ)) * (1-X)^7 =
      X*(1+57*X-359*X^2+953*X^3-888*X^4+1352*X^5-895*X^6+
        1001*X^7-771*X^8+325*X^9-56*X^10) := by
  let S : PowerSeries ℚ := mk fun n => (expected n : ℚ)
  change S * (1-X)^7 = _
  have hleft : S*(1-X)^7 = S-C 7*(S*X^1)+C 21*(S*X^2)-C 35*(S*X^3)+
      C 35*(S*X^4)-C 21*(S*X^5)+C 7*(S*X^6)-S*X^7 := by
    simp only [map_ofNat]
    ring
  have hright : (X*(1+57*X-359*X^2+953*X^3-888*X^4+1352*X^5-895*X^6+
        1001*X^7-771*X^8+325*X^9-56*X^10) : PowerSeries ℚ) =
        C 1*X^1+C 57*X^2-C 359*X^3+C 953*X^4-C 888*X^5+C 1352*X^6-
        C 895*X^7+C 1001*X^8-C 771*X^9+C 325*X^10-C 56*X^11 := by
    simp only [map_ofNat, map_one]
    ring
  rw [hleft, hright]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_X_pow, S, coeff_mk]
  by_cases hn : n ≤ 11
  · interval_cases n <;> norm_num [expected]
  · simp (disch := omega) only [expected, if_pos, if_neg, Nat.cast_pow,
      Nat.cast_sub, Nat.cast_ofNat]
    ring
end OMA.A070931Work

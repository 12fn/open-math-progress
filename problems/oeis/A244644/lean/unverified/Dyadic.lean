import Unique
import BinaryLog

namespace ArchimedesCount

theorem alpha_dyadic {k v : ℕ}
    (lo : (v:ℝ)*Real.log 2 ≤ (2:ℝ)^k*Real.log (5/4))
    (hi : (2:ℝ)^k*Real.log (5/4) ≤ ((v:ℝ)+1)*Real.log 2) :
    (3*(2:ℝ)^k+v)/(2*(2:ℝ)^k) ≤ α ∧ α ≤ (3*(2:ℝ)^k+v+1)/(2*(2:ℝ)^k) := by
  have h := Real.log_mul (by norm_num : (2:ℝ)^3 ≠ 0) (by norm_num : (5/4:ℝ) ≠ 0)
  rw [show (2:ℝ)^3*(5/4) = 10 by norm_num, Real.log_pow] at h
  have h4 : Real.log 4 = 2*Real.log 2 := by
    convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : α*(2*Real.log 2) = 3*Real.log 2 + Real.log (5/4) := by
    rw [← h4, show α*Real.log 4 = Real.log 10 by unfold α; field_simp]
    simpa using h
  have hh := congrArg ((2:ℝ)^k * ·) he
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hh,lo]
  · apply (le_div_iff₀ (by positivity)).2
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hh,hi]

theorem intercept_dyadic {k v : ℕ}
    (lo : (v:ℝ)*Real.log 2 ≤ (2:ℝ)^k*Real.log (Real.pi/3))
    (hi : (2:ℝ)^k*Real.log (Real.pi/3) ≤ ((v:ℝ)+1)*Real.log 2) :
    3*(v:ℝ)/(2*(2:ℝ)^k) ≤ c₀ ∧ c₀ ≤ 3*((v:ℝ)+1)/(2*(2:ℝ)^k) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2*Real.log 2 := by convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
  have he : c₀*(2*Real.log 2) = 3*Real.log (Real.pi/3) := by rw [← h4]; unfold c₀; field_simp
  have hh := congrArg ((2:ℝ)^k * ·) he
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hh,lo]
  · apply (le_div_iff₀ (by positivity)).2
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hh,hi]

end ArchimedesCount

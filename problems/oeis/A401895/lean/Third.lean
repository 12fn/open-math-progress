import Mathlib
namespace A401895

/-- Three exact factor pairs cannot share both outer thirds if the first
factor exceeds half the full scale and is coprime to the block radix. -/
theorem no_three_completions {q x₁ x₂ x₃ y₁ y₂ y₃ a b c d : ℤ}
    (qpos : 0 < q) (ap : 0 < a) (bp : 0 < b) (width : a+b < q)
    (xlarge : q^3 ≤ 2*x₂) (ypos : 0 < y₁) (ysmall : y₁ < q^3)
    (cop : IsCoprime q (x₂*x₃))
    (g1 : x₂ = x₁+q*a) (g2 : x₃ = x₂+q*b)
    (g3 : y₁ = y₂+q*c) (g4 : y₂ = y₃+q*d)
    (h12 : x₁*y₁ = x₂*y₂) (h23 : x₂*y₂ = x₃*y₃) : False := by
  have ac : x₂*c = y₁*a := by
    apply mul_left_cancel₀ qpos.ne'
    linear_combination h12 + y₁*g1 - x₂*g3
  have bd : x₃*d = y₂*b := by
    apply mul_left_cancel₀ qpos.ne'
    linear_combination h23 + y₂*g2 - x₃*g4
  have rel : x₂*x₃*(b*c-a*d) = q*y₁*a*b*(a+b) := by
    linear_combination (x₃*b+q*a*b)*ac - x₂*a*bd + y₁*a*b*g2 + x₂*a*b*g3
  have dvd : q ∣ b*c-a*d := by
    apply cop.dvd_of_dvd_mul_left
    exact ⟨y₁*a*b*(a+b),by rw [rel];ring⟩
  have x₂p : 0 < x₂ := by
    have : 0 < q^3 := by positivity
    omega
  have x₃p : 0 < x₃ := by rw [g2]; positivity
  have dp : 0 < b*c-a*d := by
    apply pos_of_mul_pos_right (a:=x₂*x₃) _ (by positivity)
    rw [rel]; positivity
  have bigger := Int.le_of_dvd dp dvd
  have low : x₂*x₃ ≤ y₁*a*b*(a+b) := by
    apply le_of_mul_le_mul_left (a:=q) _ qpos
    calc
      q*(x₂*x₃) ≤ (b*c-a*d)*(x₂*x₃) := mul_le_mul_of_nonneg_right bigger (by positivity)
      _ = q*(y₁*a*b*(a+b)) := by linear_combination rel
  have ab : 4*a*b ≤ (a+b)^2 := by nlinarith only [sq_nonneg (a-b)]
  have bs : 4*a*b*(a+b) ≤ (a+b)^3 := by
    have := mul_le_mul_of_nonneg_right ab (show 0 ≤ a+b by omega)
    linarith only [this]
  have bs2 : 4*a*b*(a+b) < q^3 := bs.trans_lt (pow_lt_pow_left₀ width (by omega) (by decide))
  have ub := (mul_lt_mul_of_pos_right bs2 ypos).trans (mul_lt_mul_of_pos_left ysmall (by positivity : 0 < q^3))
  have x3large : q^3 ≤ 2*x₃ := by
    have : 0 < q*b := by positivity
    omega
  have lb := mul_le_mul xlarge x3large (by positivity) (by positivity)
  nlinarith only [lb,ub,low]

end A401895

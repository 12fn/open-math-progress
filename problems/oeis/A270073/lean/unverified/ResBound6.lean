import ResRay6
namespace FourSquareRefinement.Ratios
open Point Collision
variable {v u w : Point} {p m k j l d b c : ℤ}

lemma size (h : Pair p m k j l d b c v u w) :
    d^2≤ m*k ∧ b^2≤16*m*k ∧ j^2≤4*m^2 ∧ l^2≤4*k^2 := by
  have e := dot_square v u
  have f := polar_square h.tv h.tu
  have a := error_square h.tv
  have z := error_square h.tu
  rw [h.dv,h.nv,h.nu] at e
  rw [h.bv,h.nv,h.nu] at f
  rw [h.qv,h.nv] at a
  rw [h.qu,h.nu] at z
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ (pow_pos h.hp 2)
  · linear_combination e
  · linear_combination f
  · linear_combination a
  · linear_combination z

lemma res_bound (h : Pair p m k j l d b c v u w) : res m k j l d b ≤ 80*m^2*k^2 := by
  obtain ⟨hd,hb,hj,hl⟩ := size h
  have hr : (m*l-k*j)^2 ≤16*m^2*k^2 := by
    nlinarith only [sq_nonneg (m*l+k*j),mul_le_mul_of_nonneg_left hj (sq_nonneg k),
      mul_le_mul_of_nonneg_left hl (sq_nonneg m)]
  have hs : (m*b-2*d*j)^2≤64*m^3*k := by
    nlinarith only [sq_nonneg (m*b+2*d*j),mul_le_mul_of_nonneg_left hb (sq_nonneg m),
      mul_le_mul hd hj (sq_nonneg _) ((sq_nonneg d).trans hd)]
  have ht : (2*d*l-k*b)^2≤64*m*k^3 := by
    nlinarith only [sq_nonneg (k*b+2*d*l),mul_le_mul_of_nonneg_left hb (sq_nonneg k),
      mul_le_mul hd hl (sq_nonneg _) ((sq_nonneg d).trans hd)]
  have e : -((m*b-2*d*j)*(2*d*l-k*b))≤64*m^2*k^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linear_combination mul_le_mul hs ht (sq_nonneg _) ((sq_nonneg _).trans hs)
  unfold res
  linarith only [hr,e]

end FourSquareRefinement.Ratios
